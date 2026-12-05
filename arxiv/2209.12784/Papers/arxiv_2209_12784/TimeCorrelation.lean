module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time Correlation Impact Factor for Type I HARQ

This module formalizes the time correlation factor $\ell(\rho, K)$ governing the high-SNR
asymptotic outage probability of Type I HARQ over time-correlated Rayleigh fading channels
from Section III-B, Section IV, and Appendix C of `arXiv:2209.12784v1`:

1. **Time correlation factor $\ell(\rho, K)$**:
   $$\ell(\rho, K) =
     \left(1 + \sum_{k=1}^K \frac{\rho^{2(k+\delta-1)}}{1 - \rho^{2(k+\delta-1)}}\right)
     \prod_{k=1}^K \left(1 - \rho^{2(k+\delta-1)}\right),$$
   together with its boundary evaluations $\ell(\rho, 0) = 1$, $\ell(0, K) = 1$,
   $\ell(\rho, 1) = 1$, strict positivity $\ell(\rho, K) > 0$ on $\rho \in [0, 1)$, and limit
   $\lim_{\rho \to 1^-} \ell(\rho, K) = 0$ for $K \ge 2$.
2. **Multi-coordinate correlation factorization (`finsetCorrFactor`)**:
   the general coordinate functional
   $$\left(1 + \sum_{k \in s} \frac{u_k}{1 - u_k}\right) \prod_{k \in s} (1 - u_k),$$
   the single-coordinate isolation identities and strict single-coordinate update inequalities
   from Appendix C, and coordinatewise monotonicity and strict antitonicity.
3. **Monotonicity of $\ell(\rho, K)$ in $\rho$ and $K$**:
   antitonicity and strict antitonicity of $\rho \mapsto \ell(\rho, K)$ on $[0, 1)$ for $K \ge 2$,
   the upper bound $\ell(\rho, K) \le \ell(0, K) = 1$, the increment inequality
   $\ell(\rho + \Delta\rho, K) < \ell(\rho, K)$ for $\Delta\rho > 0$, and monotonicity in the
   number of transmissions $\ell(\rho, K + 1) \le \ell(\rho, K)$ (strict for $K \ge 1, \rho > 0$).

## Main declarations

- `Papers.«arxiv-2209.12784».timeCorrFactor`: the time correlation factor $\ell(\rho, K)$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_zero_right`: $\ell(\rho, 0) = 1$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_zero_left`: $\ell(0, K) = 1$ for $\delta > 0$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_one_right`: $\ell(\rho, 1) = 1$ for $\rho \in [0, 1)$
  and $\delta > 0$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_pos`: $0 < \ell(\rho, K)$ for $\rho \in [0, 1)$ and
  $\delta > 0$.
- `Papers.«arxiv-2209.12784».finsetCorrFactor`: the general multi-coordinate correlation factor
  on a finite index set.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_insert`: single-coordinate isolation identity.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_sum`: expanded single-coordinate isolation
  identity.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_eq_sub`: difference identity separating one
  coordinate from `finsetCorrFactor`.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_lt_sum`: strict inequality upon decreasing a
  single coordinate inside the isolated sum.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_lt_update`: strict increase of
  `finsetCorrFactor` under a single-coordinate decrease.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_le`: decreasing property under index-set
  insertion.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_le_one`: upper bound
  `finsetCorrFactor s u ≤ 1`.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_mono_coord`: coordinatewise antitonicity of
  `finsetCorrFactor`.
- `Papers.«arxiv-2209.12784».finsetCorrFactor_strictMono_coord`: strict coordinatewise
  antitonicity of `finsetCorrFactor` when $2 \le |s|$.
- `Papers.«arxiv-2209.12784».antitoneOn_timeCorrFactor`: $\rho \mapsto \ell(\rho, K)$ is antitone
  on $[0, 1)$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_le_timeCorrFactor_zero`:
  $\ell(\rho, K) \le \ell(0, K)$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_le_one`: $\ell(\rho, K) \le 1$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_add_lt`: $\ell(\rho + \Delta\rho, K) < \ell(\rho, K)$
  for $K \ge 2$ and $\Delta\rho > 0$.
- `Papers.«arxiv-2209.12784».strictAntiOn_timeCorrFactor`: $\rho \mapsto \ell(\rho, K)$ is
  strictly antitone on $[0, 1)$ for $K \ge 2$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_succ_le`: $\ell(\rho, K + 1) \le \ell(\rho, K)$.
- `Papers.«arxiv-2209.12784».timeCorrFactor_succ_lt`: $\ell(\rho, K + 1) < \ell(\rho, K)$ for
  $K \ge 1$ and $\rho \in (0, 1)$.
- `Papers.«arxiv-2209.12784».tendsto_timeCorrFactor_one`:
  $\lim_{\rho \to 1^-} \ell(\rho, K) = 0$ for $K \ge 2$.

## Source correspondence

- Equation (21) (inline below `\label{eqn:out_prob_fina_phys}`):
  `Papers.«arxiv-2209.12784».timeCorrFactor`,
  `Papers.«arxiv-2209.12784».timeCorrFactor_pos`.
- Lemma 3 (`\label{lem:lemma_3}`): `Papers.«arxiv-2209.12784».antitoneOn_timeCorrFactor`,
  `Papers.«arxiv-2209.12784».timeCorrFactor_le_timeCorrFactor_zero`,
  `Papers.«arxiv-2209.12784».timeCorrFactor_le_one`,
  `Papers.«arxiv-2209.12784».timeCorrFactor_zero_left`.
- Appendix C, Eqs. (32)–(35) (`\label{app:proof_lemma}`, `\label{eqn:rho_prov1}`,
  `\label{eqn:rho_prov2}`, `\label{eqn:rho_prov}`, `\label{eqn:ell_prov_rel}`):
  `Papers.«arxiv-2209.12784».finsetCorrFactor`,
  `Papers.«arxiv-2209.12784».finsetCorrFactor_insert`,
  `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_sum`,
  `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_eq_sub`,
  `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_lt_sum`,
  `Papers.«arxiv-2209.12784».finsetCorrFactor_insert_lt_update`,
  `Papers.«arxiv-2209.12784».finsetCorrFactor_mono_coord`,
  `Papers.«arxiv-2209.12784».finsetCorrFactor_strictMono_coord`,
  `Papers.«arxiv-2209.12784».timeCorrFactor_add_lt`,
  `Papers.«arxiv-2209.12784».strictAntiOn_timeCorrFactor`.
- Section IV (`\label{fig:diver}`): `Papers.«arxiv-2209.12784».timeCorrFactor_succ_le`,
  `Papers.«arxiv-2209.12784».timeCorrFactor_succ_lt`,
  `Papers.«arxiv-2209.12784».tendsto_timeCorrFactor_one`,
  `Papers.«arxiv-2209.12784».timeCorrFactor_one_right`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2209_12784

/-! ### Section 1: Time Correlation Factor $\ell(\rho, K)$ -/

/-- The time correlation factor
$\ell(\rho, K) = \left(1 + \sum_{k=1}^K \frac{\rho^{2(k+\delta-1)}}{1 - \rho^{2(k+\delta-1)}}\right)
\prod_{k=1}^K \left(1 - \rho^{2(k+\delta-1)}\right)$
appearing in the high-SNR asymptotic outage probability of Type I HARQ. -/
def timeCorrFactor (ρ δ : ℝ) (K : ℕ) : ℝ :=
  (1 + ∑ k : Fin K,
    ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) *
  ∏ k : Fin K, (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))

/-- Definitional expansion of `timeCorrFactor`. -/
theorem timeCorrFactor_def (ρ δ : ℝ) (K : ℕ) :
    timeCorrFactor ρ δ K =
      (1 + ∑ k : Fin K,
        ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) *
      ∏ k : Fin K, (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) := by
  rfl

private lemma delayExp_pos {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    0 < 2 * ((k : ℝ) + 1 + δ - 1) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private lemma rpow_delayExp_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (δ : ℝ) (k : ℕ) :
    0 ≤ ρ ^ (2 * ((k : ℝ) + 1 + δ - 1)) :=
  Real.rpow_nonneg hρ0 _

private lemma rpow_delayExp_lt_one {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (k : ℕ) :
    ρ ^ (2 * ((k : ℝ) + 1 + δ - 1)) < 1 :=
  Real.rpow_lt_one hρ0 hρ1 (delayExp_pos hδ k)

/-- At $K = 0$ transmissions, the time correlation factor equals $1$. -/
@[simp]
theorem timeCorrFactor_zero_right (ρ δ : ℝ) :
    timeCorrFactor ρ δ 0 = 1 := by
  simp [timeCorrFactor]

/-- Under uncorrelated fading ($\rho = 0$) with positive feedback delay $\delta > 0$, the time
correlation factor satisfies $\ell(0, K) = 1$ for every $K$. -/
theorem timeCorrFactor_zero_left {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    timeCorrFactor 0 δ K = 1 := by
  unfold timeCorrFactor
  have hzero : ∀ k : Fin K, (0 : ℝ) ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) = 0 := by
    intro k
    exact Real.zero_rpow (ne_of_gt (delayExp_pos hδ k))
  have hsum : (∑ k : Fin K,
      (0 : ℝ) ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) /
        (1 - (0 : ℝ) ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hzero k, zero_div]
  have hprod : (∏ k : Fin K, (1 - (0 : ℝ) ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) = 1 := by
    apply Finset.prod_eq_one
    intro k _
    rw [hzero k, sub_zero]
  rw [hsum, hprod, add_zero, mul_one]

/-- For a single transmission ($K = 1$), $\ell(\rho, 1) = 1$ whenever $\rho \in [0, 1)$ and
$\delta > 0$. -/
theorem timeCorrFactor_one_right {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    timeCorrFactor ρ δ 1 = 1 := by
  unfold timeCorrFactor
  rw [Fin.sum_univ_one, Fin.prod_univ_one]
  set u := ρ ^ (2 * (((0 : ℕ) : ℝ) + 1 + δ - 1))
  have hu : u < 1 := rpow_delayExp_lt_one hρ0 hρ1 hδ 0
  have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu)
  calc (1 + u / (1 - u)) * (1 - u)
    _ = (1 - u) + u / (1 - u) * (1 - u) := by ring
    _ = (1 - u) + u := by rw [div_mul_cancel₀ _ h1]
    _ = 1 := by ring

/-- The time correlation factor $\ell(\rho, K)$ is strictly positive for $\rho \in [0, 1)$ and
$\delta > 0$. -/
theorem timeCorrFactor_pos {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (K : ℕ) :
    0 < timeCorrFactor ρ δ K := by
  unfold timeCorrFactor
  apply mul_pos
  · have hsum : 0 ≤ ∑ k : Fin K,
        ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) /
          (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) := by
      apply Finset.sum_nonneg
      intro k _
      exact div_nonneg (rpow_delayExp_nonneg hρ0 δ k)
        (sub_nonneg.mpr (le_of_lt (rpow_delayExp_lt_one hρ0 hρ1 hδ k)))
    linarith
  · apply Finset.prod_pos
    intro k _
    exact sub_pos.mpr (rpow_delayExp_lt_one hρ0 hρ1 hδ k)

/-! ### Section 2: General Multi-Coordinate Correlation Factorization and Monotonicity -/

/-- The general multi-coordinate correlation factor
$\left(1 + \sum_{k \in s} \frac{u_k}{1 - u_k}\right) \prod_{k \in s} (1 - u_k)$
over a finite index set $s$. -/
def finsetCorrFactor {ι : Type*} (s : Finset ι) (u : ι → ℝ) : ℝ :=
  (1 + ∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k)

/-- Definitional expansion of `finsetCorrFactor`. -/
theorem finsetCorrFactor_def {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    finsetCorrFactor s u = (1 + ∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by
  rfl

/-- On the empty index set, `finsetCorrFactor` evaluates to $1$. -/
@[simp]
theorem finsetCorrFactor_empty {ι : Type*} (u : ι → ℝ) :
    finsetCorrFactor (∅ : Finset ι) u = 1 := by
  simp [finsetCorrFactor]

/-- `finsetCorrFactor s u` depends only on the values of `u` on `s`. -/
theorem finsetCorrFactor_congr {ι : Type*} {s : Finset ι} {u v : ι → ℝ}
    (h : ∀ k ∈ s, u k = v k) :
    finsetCorrFactor s u = finsetCorrFactor s v := by
  unfold finsetCorrFactor
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun k hk ↦ by rw [h k hk])
  · exact Finset.prod_congr rfl (fun k hk ↦ by rw [h k hk])

/-- The time correlation factor $\ell(\rho, K)$ is `finsetCorrFactor` over `Finset.univ` with
coordinate weights $u_k = \rho^{2(k+\delta-1)}$. -/
theorem timeCorrFactor_eq_finsetCorrFactor (ρ δ : ℝ) (K : ℕ) :
    timeCorrFactor ρ δ K =
      finsetCorrFactor Finset.univ
        (fun k : Fin K ↦ ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) := by
  rfl

/-- If $0 \le u_k < 1$ for all $k \in s$, then `finsetCorrFactor s u` is strictly positive. -/
theorem finsetCorrFactor_pos {ι : Type*} {s : Finset ι} {u : ι → ℝ}
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k < 1) :
    0 < finsetCorrFactor s u := by
  unfold finsetCorrFactor
  apply mul_pos
  · have hsum : 0 ≤ ∑ k ∈ s, u k / (1 - u k) := by
      apply Finset.sum_nonneg
      intro k hk
      exact div_nonneg (hu k hk).1 (sub_nonneg.mpr (le_of_lt (hu k hk).2))
    linarith
  · apply Finset.prod_pos
    intro k hk
    exact sub_pos.mpr (hu k hk).2

/-- Single-coordinate isolation identity: for $m \notin s$ and $u_m \ne 1$, multiplying the
factor $(1 - u_m)$ into the sum cancels the $m$-th rational term and scales the remaining sum by
$(1 - u_m)$. -/
theorem finsetCorrFactor_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {u : ι → ℝ} (hm : m ∉ s) (hum : u m ≠ 1) :
    finsetCorrFactor (insert m s) u =
      (1 + (1 - u m) * ∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by
  have h1 : 1 - u m ≠ 0 := sub_ne_zero.mpr (Ne.symm hum)
  simp only [finsetCorrFactor, Finset.sum_insert hm, Finset.prod_insert hm]
  have h2 : (1 + (u m / (1 - u m) + ∑ k ∈ s, u k / (1 - u k))) * (1 - u m) =
      1 + (1 - u m) * ∑ k ∈ s, u k / (1 - u k) := by
    calc (1 + (u m / (1 - u m) + ∑ k ∈ s, u k / (1 - u k))) * (1 - u m)
      _ = (1 - u m) + u m / (1 - u m) * (1 - u m) +
            (1 - u m) * ∑ k ∈ s, u k / (1 - u k) := by ring
      _ = (1 - u m) + u m + (1 - u m) * ∑ k ∈ s, u k / (1 - u k) := by
            rw [div_mul_cancel₀ _ h1]
      _ = 1 + (1 - u m) * ∑ k ∈ s, u k / (1 - u k) := by ring
  calc (1 + (u m / (1 - u m) + ∑ k ∈ s, u k / (1 - u k))) *
        ((1 - u m) * ∏ k ∈ s, (1 - u k))
    _ = ((1 + (u m / (1 - u m) + ∑ k ∈ s, u k / (1 - u k))) * (1 - u m)) *
          ∏ k ∈ s, (1 - u k) := by ring
    _ = (1 + (1 - u m) * ∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by rw [h2]

/-- Single-coordinate isolation identity with the factor $(1 - u_m)$ distributed inside the sum over
$k \in s$:
$$\mathrm{finsetCorrFactor}(\{m\} \cup s, u)
  = \left(1 + \sum_{k \in s} \frac{u_k (1 - u_m)}{1 - u_k}\right) \prod_{k \in s} (1 - u_k).$$ -/
theorem finsetCorrFactor_insert_sum {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {u : ι → ℝ} (hm : m ∉ s) (hum : u m ≠ 1) :
    finsetCorrFactor (insert m s) u =
      (1 + ∑ k ∈ s, u k * (1 - u m) / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by
  rw [finsetCorrFactor_insert hm hum, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- On a singleton $\{m\}$ with $u_m \ne 1$, `finsetCorrFactor {m} u = 1`. -/
@[simp]
theorem finsetCorrFactor_singleton {ι : Type*} {m : ι} {u : ι → ℝ} (hum : u m ≠ 1) :
    finsetCorrFactor {m} u = 1 := by
  classical
  have h := finsetCorrFactor_insert (s := (∅ : Finset ι)) (m := m) (Finset.notMem_empty m) hum
  simpa using h

/-- Difference identity isolating the contribution of a new coordinate $m \notin s$:
$$\mathrm{finsetCorrFactor}(\{m\} \cup s, u)
  = \mathrm{finsetCorrFactor}(s, u)
    - u_m \left(\sum_{k \in s} \frac{u_k}{1 - u_k}\right) \prod_{k \in s} (1 - u_k).$$ -/
theorem finsetCorrFactor_insert_eq_sub {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {u : ι → ℝ} (hm : m ∉ s) (hum : u m ≠ 1) :
    finsetCorrFactor (insert m s) u =
      finsetCorrFactor s u -
        u m * (∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by
  rw [finsetCorrFactor_insert hm hum, finsetCorrFactor]
  ring

/-- Exact difference between two correlation factors on $\mathrm{insert}\ m\ s$ that agree on $s$
and differ only at coordinate $m \notin s$. -/
theorem finsetCorrFactor_insert_sub_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {u v : ι → ℝ} (hm : m ∉ s) (hum : u m ≠ 1) (hvm : v m ≠ 1)
    (huv : ∀ k ∈ s, u k = v k) :
    finsetCorrFactor (insert m s) u - finsetCorrFactor (insert m s) v =
      (v m - u m) * (∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by
  have hsum : (∑ k ∈ s, v k / (1 - v k)) = ∑ k ∈ s, u k / (1 - u k) :=
    Finset.sum_congr rfl (fun k hk ↦ by rw [huv k hk])
  have hprod : (∏ k ∈ s, (1 - v k)) = ∏ k ∈ s, (1 - u k) :=
    Finset.prod_congr rfl (fun k hk ↦ by rw [huv k hk])
  rw [finsetCorrFactor_insert_eq_sub hm hum, finsetCorrFactor_insert_eq_sub hm hvm,
    ← finsetCorrFactor_congr huv, hsum, hprod]
  ring

/-- Inserting a coordinate $m \notin s$ with $0 \le u_k < 1$ on $\mathrm{insert}\ m\ s$ does not
increase `finsetCorrFactor`. -/
theorem finsetCorrFactor_insert_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {u : ι → ℝ} (hm : m ∉ s) (hu : ∀ k ∈ insert m s, 0 ≤ u k ∧ u k < 1) :
    finsetCorrFactor (insert m s) u ≤ finsetCorrFactor s u := by
  have hum : u m < 1 := (hu m (Finset.mem_insert_self m s)).2
  have hum0 : 0 ≤ u m := (hu m (Finset.mem_insert_self m s)).1
  rw [finsetCorrFactor_insert_eq_sub hm (ne_of_lt hum)]
  have hnonneg : 0 ≤ u m * (∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by
    apply mul_nonneg
    · apply mul_nonneg hum0
      apply Finset.sum_nonneg
      intro k hk
      have hk' := hu k (Finset.mem_insert_of_mem hk)
      exact div_nonneg hk'.1 (sub_nonneg.mpr (le_of_lt hk'.2))
    · apply Finset.prod_nonneg
      intro k hk
      have hk' := hu k (Finset.mem_insert_of_mem hk)
      exact sub_nonneg.mpr (le_of_lt hk'.2)
  linarith

/-- For any finite index set $s$ and coordinate weights $0 \le u_k < 1$,
`finsetCorrFactor s u ≤ 1`. -/
theorem finsetCorrFactor_le_one {ι : Type*} {s : Finset ι} {u : ι → ℝ}
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k < 1) :
    finsetCorrFactor s u ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    calc finsetCorrFactor (insert m s) u
      _ ≤ finsetCorrFactor s u := finsetCorrFactor_insert_le hm hu
      _ ≤ 1 := ih (fun k hk ↦ hu k (Finset.mem_insert_of_mem hk))

/-- Decreasing the single coordinate $m \notin s$ from $v_m$ to $u_m \le v_m$ while keeping all
other coordinates in $s$ fixed does not decrease `finsetCorrFactor`. -/
theorem finsetCorrFactor_insert_le_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {u v : ι → ℝ} (hm : m ∉ s) (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k < 1)
    (huv : ∀ k ∈ s, u k = v k) (hm_le : u m ≤ v m) (hum : u m ≠ 1) (hvm : v m ≠ 1) :
    finsetCorrFactor (insert m s) v ≤ finsetCorrFactor (insert m s) u := by
  have hdiff := finsetCorrFactor_insert_sub_insert hm hum hvm huv
  have hnonneg : 0 ≤ (v m - u m) * (∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by
    apply mul_nonneg
    · apply mul_nonneg (sub_nonneg.mpr hm_le)
      apply Finset.sum_nonneg
      intro k hk
      exact div_nonneg (hu k hk).1 (sub_nonneg.mpr (le_of_lt (hu k hk).2))
    · apply Finset.prod_nonneg
      intro k hk
      exact sub_nonneg.mpr (le_of_lt (hu k hk).2)
  linarith

/-- Strict single-coordinate decrease inequality in the isolated-sum form: if $m \notin s$,
$0 \le v_k < 1$ for $k \in s$, at least one $v_k > 0$ on $s$, and $a < v_m$, then replacing
$1 - v_m$ by $1 - a$ inside the isolated sum strictly increases the expression. -/
theorem finsetCorrFactor_insert_lt_sum {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {v : ι → ℝ} {a : ℝ} (hm : m ∉ s) (hv : ∀ k ∈ s, 0 ≤ v k ∧ v k < 1)
    (hpos : ∃ k ∈ s, 0 < v k) (ha : a < v m) (hvm : v m ≠ 1) :
    finsetCorrFactor (insert m s) v <
      (1 + ∑ k ∈ s, v k * (1 - a) / (1 - v k)) * ∏ k ∈ s, (1 - v k) := by
  rw [finsetCorrFactor_insert_sum hm hvm]
  have hprod : 0 < ∏ k ∈ s, (1 - v k) :=
    Finset.prod_pos (fun k hk ↦ sub_pos.mpr (hv k hk).2)
  apply mul_lt_mul_of_pos_right _ hprod
  rcases hpos with ⟨k₀, hk₀, hvk₀⟩
  have hsum_lt : (∑ k ∈ s, v k * (1 - v m) / (1 - v k)) <
      ∑ k ∈ s, v k * (1 - a) / (1 - v k) := by
    apply Finset.sum_lt_sum
    · intro k hk
      have h1 : 0 < 1 - v k := sub_pos.mpr (hv k hk).2
      apply div_le_div_of_nonneg_right _ (le_of_lt h1)
      exact mul_le_mul_of_nonneg_left (by linarith) (hv k hk).1
    · refine ⟨k₀, hk₀, ?_⟩
      have h1 : 0 < 1 - v k₀ := sub_pos.mpr (hv k₀ hk₀).2
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hvk₀) h1
  linarith

/-- Strict single-coordinate decrease inequality: if $m \notin s$, $u$ and $v$ agree on $s$ with
$0 \le u_k < 1$ and $u_{k_0} > 0$ for some $k_0 \in s$, and $u_m < v_m$, then
$\mathrm{finsetCorrFactor}(\mathrm{insert}\ m\ s, v) <
\mathrm{finsetCorrFactor}(\mathrm{insert}\ m\ s, u)$. -/
theorem finsetCorrFactor_insert_lt_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {u v : ι → ℝ} (hm : m ∉ s) (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k < 1)
    (hpos : ∃ k ∈ s, 0 < u k) (huv : ∀ k ∈ s, u k = v k)
    (hm_lt : u m < v m) (hum : u m ≠ 1) (hvm : v m ≠ 1) :
    finsetCorrFactor (insert m s) v < finsetCorrFactor (insert m s) u := by
  have hdiff := finsetCorrFactor_insert_sub_insert hm hum hvm huv
  rcases hpos with ⟨k₀, hk₀, huk₀⟩
  have hsum_pos : 0 < ∑ k ∈ s, u k / (1 - u k) := by
    apply Finset.sum_pos'
    · intro k hk
      exact div_nonneg (hu k hk).1 (sub_nonneg.mpr (le_of_lt (hu k hk).2))
    · exact ⟨k₀, hk₀, div_pos huk₀ (sub_pos.mpr (hu k₀ hk₀).2)⟩
  have hprod_pos : 0 < ∏ k ∈ s, (1 - u k) :=
    Finset.prod_pos (fun k hk ↦ sub_pos.mpr (hu k hk).2)
  have hpos_rhs : 0 < (v m - u m) * (∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) :=
    mul_pos (mul_pos (sub_pos.mpr hm_lt) hsum_pos) hprod_pos
  linarith

/-- Updating a single coordinate $m \notin s$ of $v$ to a strictly smaller value $a < v_m$ (with
$a \ne 1$ and $v_m \ne 1$) strictly increases `finsetCorrFactor (insert m s)` whenever at least one
coordinate in $s$ is positive. -/
theorem finsetCorrFactor_insert_lt_update {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι}
    {v : ι → ℝ} {a : ℝ} (hm : m ∉ s) (hv : ∀ k ∈ s, 0 ≤ v k ∧ v k < 1)
    (hpos : ∃ k ∈ s, 0 < v k) (ha : a < v m) (ha1 : a ≠ 1) (hvm : v m ≠ 1) :
    finsetCorrFactor (insert m s) v <
      finsetCorrFactor (insert m s) (Function.update v m a) := by
  have huv : ∀ k ∈ s, Function.update v m a k = v k := by
    intro k hk
    exact Function.update_of_ne (ne_of_mem_of_not_mem hk hm) a v
  have hu : ∀ k ∈ s, 0 ≤ Function.update v m a k ∧ Function.update v m a k < 1 := by
    intro k hk
    rw [huv k hk]
    exact hv k hk
  rcases hpos with ⟨k₀, hk₀, hvk₀⟩
  have hpos' : ∃ k ∈ s, 0 < Function.update v m a k := by
    refine ⟨k₀, hk₀, ?_⟩
    rw [huv k₀ hk₀]
    exact hvk₀
  apply finsetCorrFactor_insert_lt_insert hm hu hpos' huv
  · simpa using ha
  · simpa using ha1
  · exact hvm

/-- Multi-coordinate antitonicity of `finsetCorrFactor`: if $0 \le u_k \le v_k < 1$ for all
$k \in s$, then $\mathrm{finsetCorrFactor}(s, v) \le \mathrm{finsetCorrFactor}(s, u)$. -/
theorem finsetCorrFactor_mono_coord {ι : Type*} {s : Finset ι} {u v : ι → ℝ}
    (huv : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ v k ∧ v k < 1) :
    finsetCorrFactor s v ≤ finsetCorrFactor s u := by
  classical
  suffices h : ∀ t : Finset ι, t ⊆ s →
      finsetCorrFactor s (fun k ↦ if k ∈ t then v k else u k) ≤ finsetCorrFactor s u by
    have hs := h s (Finset.Subset.refl s)
    have hcongr : finsetCorrFactor s (fun k ↦ if k ∈ s then v k else u k) =
        finsetCorrFactor s v := by
      apply finsetCorrFactor_congr
      intro k hk
      simp [hk]
    rwa [hcongr] at hs
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert m t hm ih =>
    intro hmt
    have hms : m ∈ s := hmt (Finset.mem_insert_self m t)
    have hts : t ⊆ s := Finset.Subset.trans (Finset.subset_insert m t) hmt
    refine le_trans ?_ (ih hts)
    let w₁ : ι → ℝ := fun k ↦ if k ∈ t then v k else u k
    let w₂ : ι → ℝ := fun k ↦ if k ∈ insert m t then v k else u k
    change finsetCorrFactor s w₂ ≤ finsetCorrFactor s w₁
    rw [← Finset.insert_erase hms]
    have hm_erase : m ∉ s.erase m := Finset.notMem_erase m s
    have hw1 : ∀ k ∈ s.erase m, 0 ≤ w₁ k ∧ w₁ k < 1 := by
      intro k hk
      have hks : k ∈ s := Finset.mem_of_mem_erase hk
      have hk_uv := huv k hks
      dsimp [w₁]
      split_ifs
      · exact ⟨le_trans hk_uv.1 hk_uv.2.1, hk_uv.2.2⟩
      · exact ⟨hk_uv.1, lt_of_le_of_lt hk_uv.2.1 hk_uv.2.2⟩
    have hw12 : ∀ k ∈ s.erase m, w₁ k = w₂ k := by
      intro k hk
      have hkm : k ≠ m := Finset.ne_of_mem_erase hk
      simp [w₁, w₂, hkm]
    have hwm1 : w₁ m = u m := by simp [w₁, hm]
    have hwm2 : w₂ m = v m := by simp [w₂]
    have hm_uv := huv m hms
    apply finsetCorrFactor_insert_le_insert hm_erase hw1 hw12
    · rw [hwm1, hwm2]
      exact hm_uv.2.1
    · rw [hwm1]
      exact ne_of_lt (lt_of_le_of_lt hm_uv.2.1 hm_uv.2.2)
    · rw [hwm2]
      exact ne_of_lt hm_uv.2.2

/-- Strict multi-coordinate antitonicity of `finsetCorrFactor`: if $2 \le |s|$ and
$0 \le u_k < v_k < 1$ for all $k \in s$, then
$\mathrm{finsetCorrFactor}(s, v) < \mathrm{finsetCorrFactor}(s, u)$. -/
theorem finsetCorrFactor_strictMono_coord {ι : Type*} {s : Finset ι} {u v : ι → ℝ}
    (hs : 2 ≤ s.card) (huv : ∀ k ∈ s, 0 ≤ u k ∧ u k < v k ∧ v k < 1) :
    finsetCorrFactor s v < finsetCorrFactor s u := by
  classical
  have hcard : 1 < s.card := by omega
  rcases Finset.one_lt_card.mp hcard with ⟨m₁, hm₁, m₂, hm₂, hne⟩
  let v' : ι → ℝ := Function.update v m₁ (u m₁)
  have hlt : finsetCorrFactor s v < finsetCorrFactor s v' := by
    rw [← Finset.insert_erase hm₁]
    have hm₁_erase : m₁ ∉ s.erase m₁ := Finset.notMem_erase m₁ s
    have hv_erase : ∀ k ∈ s.erase m₁, 0 ≤ v k ∧ v k < 1 := by
      intro k hk
      have hk_uv := huv k (Finset.mem_of_mem_erase hk)
      exact ⟨le_trans hk_uv.1 (le_of_lt hk_uv.2.1), hk_uv.2.2⟩
    have hpos : ∃ k ∈ s.erase m₁, 0 < v k := by
      refine ⟨m₂, Finset.mem_erase.mpr ⟨hne.symm, hm₂⟩, ?_⟩
      have hm₂_uv := huv m₂ hm₂
      exact lt_of_le_of_lt hm₂_uv.1 hm₂_uv.2.1
    have hm₁_uv := huv m₁ hm₁
    exact finsetCorrFactor_insert_lt_update hm₁_erase hv_erase hpos hm₁_uv.2.1
      (ne_of_lt (lt_of_lt_of_le hm₁_uv.2.1 (le_of_lt hm₁_uv.2.2)))
      (ne_of_lt hm₁_uv.2.2)
  have hle : finsetCorrFactor s v' ≤ finsetCorrFactor s u := by
    apply finsetCorrFactor_mono_coord
    intro k hk
    have hk_uv := huv k hk
    dsimp [v']
    by_cases hkm : k = m₁
    · subst hkm
      rw [Function.update_self]
      exact ⟨hk_uv.1, le_rfl, lt_of_lt_of_le hk_uv.2.1 (le_of_lt hk_uv.2.2)⟩
    · rw [Function.update_of_ne hkm]
      exact ⟨hk_uv.1, le_of_lt hk_uv.2.1, hk_uv.2.2⟩
  exact lt_of_lt_of_le hlt hle

/-! ### Section 3: Monotonicity of $\ell(\rho, K)$ in $\rho$ and $K$ -/

/-- For $\delta > 0$ and any number of transmissions $K$, the time correlation factor
$\rho \mapsto \ell(\rho, K)$ is antitone on $[0, 1)$. -/
theorem antitoneOn_timeCorrFactor {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    AntitoneOn (fun ρ ↦ timeCorrFactor ρ δ K) (Set.Ico 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h₁₂
  dsimp only
  rw [timeCorrFactor_eq_finsetCorrFactor, timeCorrFactor_eq_finsetCorrFactor]
  apply finsetCorrFactor_mono_coord
  intro k _
  refine ⟨rpow_delayExp_nonneg hρ₁.1 δ k, ?_, rpow_delayExp_lt_one hρ₂.1 hρ₂.2 hδ k⟩
  exact Real.rpow_le_rpow hρ₁.1 h₁₂ (le_of_lt (delayExp_pos hδ k))

/-- For $\rho \in [0, 1)$ and $\delta > 0$, the time correlation factor satisfies
$\ell(\rho, K) \le \ell(0, K)$. -/
theorem timeCorrFactor_le_timeCorrFactor_zero {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (K : ℕ) :
    timeCorrFactor ρ δ K ≤ timeCorrFactor 0 δ K :=
  antitoneOn_timeCorrFactor hδ K ⟨le_rfl, zero_lt_one⟩ ⟨hρ0, hρ1⟩ hρ0

/-- For $\rho \in [0, 1)$ and $\delta > 0$, the time correlation factor is bounded above by $1$:
$\ell(\rho, K) \le \ell(0, K) = 1$. -/
theorem timeCorrFactor_le_one {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (K : ℕ) :
    timeCorrFactor ρ δ K ≤ 1 := by
  rw [← timeCorrFactor_zero_left hδ K]
  exact timeCorrFactor_le_timeCorrFactor_zero hρ0 hρ1 hδ K

/-- For $K \ge 2$ transmissions, $\rho \ge 0$, $\Delta\rho > 0$ with $\rho + \Delta\rho < 1$, and
$\delta > 0$, increasing the time correlation coefficient by $\Delta\rho$ strictly decreases the
time correlation factor:
$$\ell(\rho + \Delta\rho, K) < \ell(\rho, K).$$ -/
theorem timeCorrFactor_add_lt {ρ Δρ δ : ℝ} {K : ℕ}
    (hK : 2 ≤ K) (hρ0 : 0 ≤ ρ) (hΔ : 0 < Δρ) (hρ1 : ρ + Δρ < 1) (hδ : 0 < δ) :
    timeCorrFactor (ρ + Δρ) δ K < timeCorrFactor ρ δ K := by
  rw [timeCorrFactor_eq_finsetCorrFactor, timeCorrFactor_eq_finsetCorrFactor]
  apply finsetCorrFactor_strictMono_coord
  · simpa using hK
  · intro k _
    refine ⟨rpow_delayExp_nonneg hρ0 δ k, ?_,
      rpow_delayExp_lt_one (by linarith) hρ1 hδ k⟩
    exact Real.rpow_lt_rpow hρ0 (by linarith) (delayExp_pos hδ k)

/-- For $K \ge 2$ transmissions and $\delta > 0$, the time correlation factor
$\rho \mapsto \ell(\rho, K)$ is strictly antitone on $[0, 1)$. -/
theorem strictAntiOn_timeCorrFactor {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 2 ≤ K) :
    StrictAntiOn (fun ρ ↦ timeCorrFactor ρ δ K) (Set.Ico 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have h := timeCorrFactor_add_lt (ρ := ρ₁) (Δρ := ρ₂ - ρ₁) (δ := δ)
    hK hρ₁.1 (sub_pos.mpr hlt) (by linarith [hρ₂.2]) hδ
  simpa using h

/-- Increasing the number of transmissions from $K$ to $K + 1$ decreases (non-strictly) the time
correlation factor: $\ell(\rho, K + 1) \le \ell(\rho, K)$ for $\rho \in [0, 1)$ and $\delta > 0$. -/
theorem timeCorrFactor_succ_le {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (K : ℕ) :
    timeCorrFactor ρ δ (K + 1) ≤ timeCorrFactor ρ δ K := by
  let u : Fin (K + 1) → ℝ := fun k ↦ ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))
  have hK : timeCorrFactor ρ δ K =
      finsetCorrFactor (Finset.univ.erase (Fin.last K)) u := by
    unfold timeCorrFactor finsetCorrFactor
    have hsum : (∑ k : Fin K, u k.castSucc / (1 - u k.castSucc)) =
        ∑ k ∈ Finset.univ.erase (Fin.last K), u k / (1 - u k) := by
      have h1 := Fin.sum_univ_castSucc (fun k : Fin (K + 1) ↦ u k / (1 - u k))
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (K + 1)))
        (fun k : Fin (K + 1) ↦ u k / (1 - u k)) (Finset.mem_univ (Fin.last K))
      linarith
    have hprod : (∏ k : Fin K, (1 - u k.castSucc)) =
        ∏ k ∈ Finset.univ.erase (Fin.last K), (1 - u k) := by
      have h1 := Fin.prod_univ_castSucc (fun k : Fin (K + 1) ↦ 1 - u k)
      have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (K + 1)))
        (fun k : Fin (K + 1) ↦ 1 - u k) (Finset.mem_univ (Fin.last K))
      have hlast : 1 - u (Fin.last K) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (rpow_delayExp_lt_one hρ0 hρ1 hδ (Fin.last K)))
      apply mul_right_cancel₀ hlast
      rw [← h1, mul_comm, h2]
    simpa [u, Fin.val_castSucc] using congr_arg₂ (fun s p ↦ (1 + s) * p) hsum hprod
  have hsucc : timeCorrFactor ρ δ (K + 1) =
      finsetCorrFactor (insert (Fin.last K) (Finset.univ.erase (Fin.last K))) u := by
    rw [Finset.insert_erase (Finset.mem_univ (Fin.last K))]
    rfl
  rw [hsucc, hK]
  apply finsetCorrFactor_insert_le (Finset.notMem_erase (Fin.last K) Finset.univ)
  intro k _
  exact ⟨rpow_delayExp_nonneg hρ0 δ k, rpow_delayExp_lt_one hρ0 hρ1 hδ k⟩

/-- For $K \ge 1$, $\rho \in (0, 1)$, and $\delta > 0$, increasing the number of transmissions from
$K$ to $K + 1$ strictly decreases the time correlation factor:
$\ell(\rho, K + 1) < \ell(\rho, K)$ (Section IV, Fig. 2, `\label{fig:diver}`). -/
theorem timeCorrFactor_succ_lt {ρ δ : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    timeCorrFactor ρ δ (K + 1) < timeCorrFactor ρ δ K := by
  let u : Fin (K + 1) → ℝ := fun k ↦ ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))
  let s : Finset (Fin (K + 1)) := Finset.univ.erase (Fin.last K)
  have hs : timeCorrFactor ρ δ K = finsetCorrFactor s u := by
    unfold timeCorrFactor finsetCorrFactor
    have hsum : (∑ k : Fin K, u k.castSucc / (1 - u k.castSucc)) =
        ∑ k ∈ s, u k / (1 - u k) := by
      have h1 := Fin.sum_univ_castSucc (fun k : Fin (K + 1) ↦ u k / (1 - u k))
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (K + 1)))
        (fun k : Fin (K + 1) ↦ u k / (1 - u k)) (Finset.mem_univ (Fin.last K))
      linarith
    have hprod : (∏ k : Fin K, (1 - u k.castSucc)) = ∏ k ∈ s, (1 - u k) := by
      have h1 := Fin.prod_univ_castSucc (fun k : Fin (K + 1) ↦ 1 - u k)
      have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (K + 1)))
        (fun k : Fin (K + 1) ↦ 1 - u k) (Finset.mem_univ (Fin.last K))
      have hlast : 1 - u (Fin.last K) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (rpow_delayExp_lt_one hρ0.le hρ1 hδ (Fin.last K)))
      apply mul_right_cancel₀ hlast
      rw [← h1, mul_comm, h2]
    simpa [u, Fin.val_castSucc, s] using congr_arg₂ (fun a b ↦ (1 + a) * b) hsum hprod
  have hsucc : timeCorrFactor ρ δ (K + 1) = finsetCorrFactor (insert (Fin.last K) s) u := by
    dsimp [s]; rw [Finset.insert_erase (Finset.mem_univ (Fin.last K))]; rfl
  rw [hsucc, hs, finsetCorrFactor_insert_eq_sub (Finset.notMem_erase (Fin.last K) Finset.univ)
    (ne_of_lt (rpow_delayExp_lt_one hρ0.le hρ1 hδ (Fin.last K)))]
  have hpos_m : 0 < u (Fin.last K) := Real.rpow_pos_of_pos hρ0 _
  have hmem0 : (0 : Fin (K + 1)) ∈ s :=
    Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ k ∈ s, u k / (1 - u k) := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨0, hmem0, ?_⟩
    · exact div_nonneg (rpow_delayExp_nonneg hρ0.le δ k)
        (sub_nonneg.mpr (rpow_delayExp_lt_one hρ0.le hρ1 hδ k).le)
    · exact div_pos (Real.rpow_pos_of_pos hρ0 _)
        (sub_pos.mpr (rpow_delayExp_lt_one hρ0.le hρ1 hδ 0))
  have hprod_pos : 0 < ∏ k ∈ s, (1 - u k) := Finset.prod_pos fun k _ ↦
    sub_pos.mpr (rpow_delayExp_lt_one hρ0.le hρ1 hδ k)
  have hsub_pos : 0 < u (Fin.last K) * (∑ k ∈ s, u k / (1 - u k)) * ∏ k ∈ s, (1 - u k) := by
    positivity
  linarith

private lemma finsetCorrFactor_eq_prod_add_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ) (hu : ∀ k ∈ s, u k ≠ 1) :
    finsetCorrFactor s u =
      (∏ k ∈ s, (1 - u k)) + ∑ k ∈ s, u k * ∏ j ∈ s.erase k, (1 - u j) := by
  rw [finsetCorrFactor_def, add_mul, one_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmul : (1 - u k) * ∏ j ∈ s.erase k, (1 - u j) = ∏ j ∈ s, (1 - u j) :=
    Finset.mul_prod_erase s (fun j ↦ 1 - u j) hk
  have h1 : 1 - u k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hu k hk))
  rw [← hmul, ← mul_assoc, div_mul_cancel₀ _ h1]

/-- For $K \ge 2$ and $\delta > 0$, as $\rho \to 1^-$, the time correlation factor
$\ell(\rho, K)$ converges to $0$ (Section IV, Fig. 2, `\label{fig:diver}`). -/
theorem tendsto_timeCorrFactor_one {δ : ℝ} {K : ℕ} (hK : 2 ≤ K) (hδ : 0 < δ) :
    Tendsto (fun ρ : ℝ ↦ timeCorrFactor ρ δ K) (𝓝[<] 1) (𝓝 0) := by
  let u : ℝ → Fin K → ℝ := fun ρ k ↦ ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))
  have hu_lim : ∀ k : Fin K, Tendsto (fun ρ : ℝ ↦ u ρ k) (𝓝[<] 1) (𝓝 1) := fun k ↦ by
    have hcont : Continuous (fun ρ : ℝ ↦ ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (delayExp_pos hδ k).le
    have hten : Tendsto (fun ρ : ℝ ↦ u ρ k) (𝓝 (1 : ℝ))
        (𝓝 ((1 : ℝ) ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) :=
      hcont.continuousAt.tendsto
    rw [Real.one_rpow] at hten
    exact hten.mono_left inf_le_left
  have hone_sub_lim : ∀ k : Fin K, Tendsto (fun ρ : ℝ ↦ 1 - u ρ k) (𝓝[<] 1) (𝓝 0) := fun k ↦ by
    simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hu_lim k)
  have hprod_lim : Tendsto (fun ρ : ℝ ↦ ∏ k : Fin K, (1 - u ρ k)) (𝓝[<] 1) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∏ _k ∈ (Finset.univ : Finset (Fin K)), (0 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow (by omega)]
    rw [h0]
    exact tendsto_finsetProd Finset.univ fun k _ ↦ hone_sub_lim k
  have hsum_lim :
      Tendsto (fun ρ : ℝ ↦ ∑ k : Fin K, u ρ k * ∏ j ∈ Finset.univ.erase k, (1 - u ρ j))
        (𝓝[<] 1) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ (Finset.univ : Finset (Fin K)), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    have hcard : (Finset.univ.erase k : Finset (Fin K)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin]
      omega
    have hsubprod :
        Tendsto (fun ρ : ℝ ↦ ∏ j ∈ Finset.univ.erase k, (1 - u ρ j)) (𝓝[<] 1) (𝓝 0) := by
      have h0p : (0 : ℝ) = ∏ _j ∈ Finset.univ.erase k, (0 : ℝ) := by
        rw [Finset.prod_const, zero_pow hcard.card_pos.ne']
      rw [h0p]
      exact tendsto_finsetProd _ fun j _ ↦ hone_sub_lim j
    simpa using (hu_lim k).mul hsubprod
  have hcomb :
      Tendsto (fun ρ : ℝ ↦ (∏ k : Fin K, (1 - u ρ k)) +
        ∑ k : Fin K, u ρ k * ∏ j ∈ Finset.univ.erase k, (1 - u ρ j)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hprod_lim.add hsum_lim
  refine hcomb.congr' ?_
  have hmem : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 ≤ ρ ∧ ρ < 1 := by
    have h1 : ∀ᶠ ρ : ℝ in 𝓝[<] (1 : ℝ), ρ < 1 := self_mem_nhdsWithin
    have h0 : ∀ᶠ ρ : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ ρ :=
      ((eventually_gt_nhds zero_lt_one).mono fun _ h ↦ h.le).filter_mono inf_le_left
    exact h0.and h1
  filter_upwards [hmem] with ρ hρ
  rw [timeCorrFactor_eq_finsetCorrFactor, finsetCorrFactor_eq_prod_add_sum]
  intro k _
  exact (rpow_delayExp_lt_one hρ.1 hρ.2 hδ k).ne

end Papers.arxiv_2209_12784
