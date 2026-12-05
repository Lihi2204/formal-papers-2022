module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Beta-Expansion of One, Periodicity, and Shifted-Addition Criteria

This module formalizes the foundational definitions and Section 3 criteria from Akiyama and Hichri,
*Periodic expansion of one by Salem numbers* (`arXiv:2206.06675`):
1. The greedy $\beta$-expansion of $1$, $d_\beta(1) = c_1 c_2 \dots$, via Parry's upper
   $\beta$-orbit `Dynamics.upperBetaOrbit`.
2. Minimal $(m, p)$-periodicity of infinite words, Parry and simple Parry numbers (bridged to
   `Dynamics.IsBetaNumber`), and asymptotic natural density helpers reusing
   `ProbabilityTheory.HasAsymptoticDensity` and `ProbabilityTheory.lowerAsymptoticDensity`.
3. Non-pure-periodicity of $d_\beta(1)$ for Salem numbers (Section 2) and Parry's
   self-lexicographic uniqueness theorem (`\ref{Selflex}`).

## Main declarations

* `Papers.«arxiv-2206.06675».betaExpansionOneDigit`: $n$-th digit ($0$-indexed) of $d_\beta(1)$.
* `Papers.«arxiv-2206.06675».IsEventuallyPeriodicWith`,
  `Papers.«arxiv-2206.06675».IsMinimalPeriodic`: eventual and minimal $(m, p)$-periodicity.
* `Papers.«arxiv-2206.06675».IsParryNumber`, `Papers.«arxiv-2206.06675».IsSimpleParryNumber`,
  `Papers.«arxiv-2206.06675».isParryNumber_iff_isBetaNumber`: Parry and simple Parry numbers.
* `Papers.«arxiv-2206.06675».lowerAsymptoticDensity_le_of_eventually_mem`,
  `Papers.«arxiv-2206.06675».infinite_of_lowerAsymptoticDensity_pos`: monotonicity up to finite
  prefixes and infinitude helpers for `ProbabilityTheory.lowerAsymptoticDensity`.
* `Papers.«arxiv-2206.06675».not_isSimpleParryNumber_of_isSalem`: non-pure-periodicity for Salem
  numbers.
* `Papers.«arxiv-2206.06675».betaExpansionOneDigit_eq_of_selfLex`: Parry's uniqueness theorem
  (`Selflex`).

## Source correspondence

* `SalemParryFRev.tex`:
  * Introduction (lines 66–125): `betaExpansionOneDigit`, `IsEventuallyPeriodicWith`,
    `IsMinimalPeriodic`, `IsParryNumber`, `IsSimpleParryNumber`, `LexLt`,
    `betaExpansionOneDigit_eq_of_selfLex` (`\ref{Selflex}`).
  * Section 2 (line 177): `not_isSimpleParryNumber_of_isSalem`.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

section BetaExpansionOne

/-- The $n$-th digit ($0$-indexed) of the greedy $\beta$-expansion of $1$,
$d_\beta(1) = \lim_{\epsilon \downarrow 0} d_\beta(1 - \epsilon) = c_1 c_2 \dots$, defined via
Parry's upper $\beta$-orbit `Dynamics.upperBetaOrbit`. -/
noncomputable def betaExpansionOneDigit (β : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (β * Dynamics.upperBetaOrbit β n) - 1

/-- Definitional unfolding of `betaExpansionOneDigit`. -/
theorem betaExpansionOneDigit_def (β : ℝ) (n : ℕ) :
    betaExpansionOneDigit β n = Nat.ceil (β * Dynamics.upperBetaOrbit β n) - 1 := rfl

/-- The initial digit $c_1 = \lceil \beta \rceil - 1$ of $d_\beta(1)$. -/
@[simp]
theorem betaExpansionOneDigit_zero (β : ℝ) :
    betaExpansionOneDigit β 0 = Nat.ceil β - 1 := by
  simp [betaExpansionOneDigit_def]

/-- For $\beta > 1$, the first digit of $d_\beta(1)$ is at least $1$. -/
theorem one_le_betaExpansionOneDigit_zero {β : ℝ} (hβ : 1 < β) :
    1 ≤ betaExpansionOneDigit β 0 := by
  rw [betaExpansionOneDigit_zero]
  have h2 : 2 ≤ Nat.ceil β := Nat.lt_ceil.mpr (by simpa using hβ)
  omega

/-- For $\beta > 0$, every digit of $d_\beta(1)$ is strictly less than $\beta$. -/
theorem betaExpansionOneDigit_lt {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (betaExpansionOneDigit β n : ℝ) < β := by
  have hy := Dynamics.upperBetaOrbit_mem_Ioc hβ n
  have hpos : 0 < β * Dynamics.upperBetaOrbit β n := mul_pos hβ hy.1
  have hlt : ((Nat.ceil (β * Dynamics.upperBetaOrbit β n) - 1 : ℕ) : ℝ) <
      β * Dynamics.upperBetaOrbit β n :=
    Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hpos) zero_lt_one)
  have hle : β * Dynamics.upperBetaOrbit β n ≤ β := mul_le_of_le_one_right hβ.le hy.2
  exact hlt.trans_le hle

/-- Recurrence relating `Dynamics.upperBetaOrbit` and `betaExpansionOneDigit`. -/
theorem upperBetaOrbit_succ_eq_sub (β : ℝ) (n : ℕ) :
    Dynamics.upperBetaOrbit β (n + 1) =
      β * Dynamics.upperBetaOrbit β n - (betaExpansionOneDigit β n : ℝ) := by
  rw [Dynamics.upperBetaOrbit_succ, Dynamics.upperBetaMap_apply, betaExpansionOneDigit_def]

/-- Telescoping partial sum of $\sum_{k=0}^{N-1} c_{m+k} \beta^{-(k+1)}$. -/
theorem sum_betaExpansionOneDigit_div_pow {β : ℝ} (hβ : 0 < β) (m N : ℕ) :
    (∑ k ∈ Finset.range N, (betaExpansionOneDigit β (m + k) : ℝ) / β ^ (k + 1)) =
      Dynamics.upperBetaOrbit β m - Dynamics.upperBetaOrbit β (m + N) / β ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, upperBetaOrbit_succ_eq_sub]
    have hpow : β ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hβ.ne'
    have hpow' : β ^ N ≠ 0 := pow_ne_zero N hβ.ne'
    field_simp [hβ.ne', hpow, hpow']
    ring

/-- For $\beta > 1$, the tail series $\sum_{k=0}^\infty c_{m+k} \beta^{-(k+1)}$ converges to
`Dynamics.upperBetaOrbit β m`. -/
theorem hasSum_betaExpansionOneDigit {β : ℝ} (hβ : 1 < β) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (betaExpansionOneDigit β (m + k) : ℝ) / β ^ (k + 1))
      (Dynamics.upperBetaOrbit β m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  simp_rw [sum_betaExpansionOneDigit_div_pow (zero_lt_one.trans hβ) m]
  have hlim : Tendsto (fun N : ℕ ↦ Dynamics.upperBetaOrbit β (m + N) / β ^ N) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one (zero_lt_one.trans hβ)).mpr hβ))
    have hy := Dynamics.upperBetaOrbit_mem_Ioc (zero_lt_one.trans hβ) (m + N)
    rw [Real.norm_of_nonneg (div_nonneg hy.1.le (by positivity)), one_div_pow]
    exact div_le_div_of_nonneg_right hy.2 (by positivity)
  simpa using tendsto_const_nhds.sub hlim

/-- For $\beta > 1$, the greedy expansion of $1$ satisfies
$\sum_{k=0}^\infty c_k \beta^{-(k+1)} = 1$. -/
theorem tsum_betaExpansionOneDigit_eq_one {β : ℝ} (hβ : 1 < β) :
    ∑' k : ℕ, (betaExpansionOneDigit β k : ℝ) / β ^ (k + 1) = 1 := by
  simpa using (hasSum_betaExpansionOneDigit hβ 0).tsum_eq

end BetaExpansionOne

section PeriodicityAndParry

/-- An infinite sequence $w : \mathbb{N} \to \alpha$ is eventually periodic with preperiod $m$ and
period $p \ge 1$ if $w(m + k + p) = w(m + k)$ for all $k \in \mathbb{N}$. -/
def IsEventuallyPeriodicWith {α : Type*} (w : ℕ → α) (m p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ k : ℕ, w (m + k + p) = w (m + k)

/-- Unfolding characterization of `IsEventuallyPeriodicWith`. -/
@[simp, grind =]
theorem isEventuallyPeriodicWith_iff {α : Type*} {w : ℕ → α} {m p : ℕ} :
    IsEventuallyPeriodicWith w m p ↔ 1 ≤ p ∧ ∀ k : ℕ, w (m + k + p) = w (m + k) := Iff.rfl

/-- Shifting by multiples of $p$ in an eventually periodic sequence. -/
theorem IsEventuallyPeriodicWith.add_mul {α : Type*} {w : ℕ → α} {m p : ℕ}
    (h : IsEventuallyPeriodicWith w m p) (k q : ℕ) :
    w (m + k + q * p) = w (m + k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : m + k + (q + 1) * p = m + (k + q * p) + p := by rw [Nat.succ_mul]; omega
    have h2 : m + (k + q * p) = m + k + q * p := by omega
    rw [h1, h.2 (k + q * p), h2, ih]

/-- Any period $p'$ at a later preperiod $m' \ge m$ is already a period at $m$. -/
theorem IsEventuallyPeriodicWith.of_le_preperiod {α : Type*} {w : ℕ → α} {m m' p p' : ℕ}
    (h : IsEventuallyPeriodicWith w m p) (h' : IsEventuallyPeriodicWith w m' p')
    (hmm : m ≤ m') : IsEventuallyPeriodicWith w m p' := by
  refine ⟨h'.1, fun k ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_nat_gt (m' - m)
  have hge : m' ≤ m + k + q * p := by
    have : m' - m ≤ q * p := le_trans hq.le (Nat.le_mul_of_pos_right q h.1)
    omega
  have h1 : w (m + (k + p') + q * p) = w (m + (k + p')) := h.add_mul (k + p') q
  have h2 : w (m + k + q * p) = w (m + k) := h.add_mul k q
  have h3 : w (m' + (m + k + q * p - m') + p') = w (m' + (m + k + q * p - m')) :=
    h'.2 (m + k + q * p - m')
  have heq1 : m' + (m + k + q * p - m') + p' = m + (k + p') + q * p := by omega
  have heq2 : m' + (m + k + q * p - m') = m + k + q * p := by omega
  rw [heq1, heq2, h1, h2] at h3
  simpa [Nat.add_assoc] using h3

/-- Minimal $(m, p)$-periodicity of an infinite word $w$: $(m, p)$ realizes eventual periodicity
with minimal preperiod $m$ and minimal period $p \ge 1$. -/
def IsMinimalPeriodic {α : Type*} (w : ℕ → α) (m p : ℕ) : Prop :=
  IsEventuallyPeriodicWith w m p ∧
    (∀ m' p', IsEventuallyPeriodicWith w m' p' → m ≤ m') ∧
    (∀ m' p', IsEventuallyPeriodicWith w m' p' → p ≤ p')

/-- Unfolding characterization of `IsMinimalPeriodic`. -/
@[simp, grind =]
theorem isMinimalPeriodic_iff {α : Type*} {w : ℕ → α} {m p : ℕ} :
    IsMinimalPeriodic w m p ↔
      IsEventuallyPeriodicWith w m p ∧
        (∀ m' p', IsEventuallyPeriodicWith w m' p' → m ≤ m') ∧
        (∀ m' p', IsEventuallyPeriodicWith w m' p' → p ≤ p') := Iff.rfl

/-- Every eventually periodic sequence has a unique minimal $(m, p)$-periodicity pair. -/
theorem existsUnique_isMinimalPeriodic {α : Type*} {w : ℕ → α}
    (hex : ∃ m p, IsEventuallyPeriodicWith w m p) :
    ∃! mp : ℕ × ℕ, IsMinimalPeriodic w mp.1 mp.2 := by
  classical
  have hm_ex : ∃ m, ∃ p, IsEventuallyPeriodicWith w m p := hex
  let m₀ := Nat.find hm_ex
  have hm₀ : ∃ p, IsEventuallyPeriodicWith w m₀ p := Nat.find_spec hm_ex
  let p₀ := Nat.find hm₀
  have hp₀ : IsEventuallyPeriodicWith w m₀ p₀ := Nat.find_spec hm₀
  have hmin : IsMinimalPeriodic w m₀ p₀ := by
    refine ⟨hp₀, fun m' p' h' ↦ Nat.find_min' hm_ex ⟨p', h'⟩, fun m' p' h' ↦ ?_⟩
    have hm_le : m₀ ≤ m' := Nat.find_min' hm_ex ⟨p', h'⟩
    exact Nat.find_min' hm₀ (hp₀.of_le_preperiod h' hm_le)
  refine ⟨(m₀, p₀), hmin, ?_⟩
  rintro ⟨m₁, p₁⟩ h₁
  ext
  · exact le_antisymm (h₁.2.1 m₀ p₀ hmin.1) (hmin.2.1 m₁ p₁ h₁.1)
  · exact le_antisymm (h₁.2.2 m₀ p₀ hmin.1) (hmin.2.2 m₁ p₁ h₁.1)

/-- If $w$ has preperiod $1$ and period $P \ge 1$, and $w$ is not purely periodic, then $w$ is
$(1, p)$-periodic for some divisor $p \mid P$ with $1 \le p \le P$. -/
theorem isMinimalPeriodic_one_of_not_purely_periodic {α : Type*} {w : ℕ → α} {P : ℕ}
    (h1P : IsEventuallyPeriodicWith w 1 P)
    (hnot0 : ∀ q, ¬ IsEventuallyPeriodicWith w 0 q) :
    ∃ p, p ∣ P ∧ 1 ≤ p ∧ IsMinimalPeriodic w 1 p := by
  obtain ⟨⟨m, p⟩, hmp, _⟩ := existsUnique_isMinimalPeriodic ⟨1, P, h1P⟩
  have hm_le : m ≤ 1 := hmp.2.1 1 P h1P
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ hnot0 p (hm0 ▸ hmp.1)
  have hm1 : m = 1 := by omega
  rw [hm1] at hmp
  refine ⟨p, ?_, hmp.1.1, hmp⟩
  by_contra hdvd
  let r := P % p
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h))
  have hr_lt : r < p := Nat.mod_lt P hmp.1.1
  have hr_per : IsEventuallyPeriodicWith w 1 r := by
    refine ⟨hr_pos, fun k ↦ ?_⟩
    have hdiv : P = p * (P / p) + r := (Nat.div_add_mod P p).symm
    have hmul := hmp.1.add_mul (k + r) (P / p)
    have heq : 1 + (k + r) + P / p * p = 1 + k + P := by
      rw [Nat.mul_comm (P / p) p]
      omega
    rw [heq, h1P.2 k] at hmul
    rw [← Nat.add_assoc] at hmul
    exact hmul.symm
  have hp_le : p ≤ r := hmp.2.2 1 r hr_per
  omega

/-- A real number $\beta > 1$ is a *Parry number* if $d_\beta(1)$ is eventually periodic. -/
def IsParryNumber (β : ℝ) : Prop :=
  1 < β ∧ ∃ m p, IsMinimalPeriodic (betaExpansionOneDigit β) m p

/-- A real number $\beta > 1$ is a *simple Parry number* if $d_\beta(1)$ is purely periodic
(i.e. $(0, p)$-periodic for some $p \ge 1$). -/
def IsSimpleParryNumber (β : ℝ) : Prop :=
  1 < β ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit β) 0 p

/-- Every simple Parry number is a Parry number. -/
theorem IsSimpleParryNumber.isParryNumber {β : ℝ} (h : IsSimpleParryNumber β) :
    IsParryNumber β :=
  ⟨h.1, 0, h.2⟩

/-- Equivalence between `IsParryNumber β` and `Dynamics.IsBetaNumber β`. -/
theorem isParryNumber_iff_isBetaNumber {β : ℝ} :
    IsParryNumber β ↔ Dynamics.IsBetaNumber β := by
  rw [IsParryNumber, Dynamics.isBetaNumber_iff]
  refine and_congr_right fun hβ ↦ ⟨?_, ?_⟩
  · rintro ⟨m, p, hmp⟩
    have horb_eq : Dynamics.upperBetaOrbit β m = Dynamics.upperBetaOrbit β (m + p) := by
      have hs1 := (hasSum_betaExpansionOneDigit hβ m).tsum_eq
      have hs2 := (hasSum_betaExpansionOneDigit hβ (m + p)).tsum_eq
      rw [← hs1, ← hs2]
      congr 1 with k
      rw [Nat.add_right_comm m p k, hmp.1.2 k]
    have hper_orb :
        ∀ k, Dynamics.upperBetaOrbit β (m + k + p) = Dynamics.upperBetaOrbit β (m + k) := by
      intro k
      induction k with
      | zero => simpa using horb_eq.symm
      | succ k ih =>
        have h1 : m + (k + 1) + p = (m + k + p) + 1 := by omega
        have h2 : m + (k + 1) = (m + k) + 1 := by omega
        rw [h1, h2, Dynamics.upperBetaOrbit_succ, ih, ← Dynamics.upperBetaOrbit_succ]
    have hsub : range (Dynamics.upperBetaOrbit β) ⊆
        ((Finset.range (m + p)).image (Dynamics.upperBetaOrbit β) : Set ℝ) := by
      rintro _ ⟨n, rfl⟩
      simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
      by_cases hn : n < m + p
      · exact ⟨n, hn, rfl⟩
      · have hge : m + p ≤ n := by omega
        obtain ⟨q, r, hr, hdecomp⟩ : ∃ q r, r < p ∧ n = m + r + q * p := by
          refine ⟨(n - m) / p, (n - m) % p, Nat.mod_lt _ hmp.1.1, ?_⟩
          have := Nat.div_add_mod (n - m) p
          rw [Nat.mul_comm] at this
          omega
        refine ⟨m + r, by omega, ?_⟩
        have hq : ∀ q, Dynamics.upperBetaOrbit β (m + r + q * p) =
            Dynamics.upperBetaOrbit β (m + r) := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            have h1 : m + r + (q + 1) * p = m + (r + q * p) + p := by
              rw [Nat.succ_mul]; omega
            have h2 : m + (r + q * p) = m + r + q * p := by omega
            rw [h1, hper_orb (r + q * p), h2, ih]
        rw [hdecomp, hq q]
    exact ((Finset.range (m + p)).image (Dynamics.upperBetaOrbit β)).finite_toSet.subset hsub
  · intro hfin
    have hnotinj : ¬ Function.Injective (Dynamics.upperBetaOrbit β) := fun hinj ↦
      (infinite_range_of_injective hinj) hfin
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    wlog hlt : i < j generalizing i j
    · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (not_lt.mp hlt) hij_ne.symm)
    let p := j - i
    have hp : 1 ≤ p := by omega
    have hper : IsEventuallyPeriodicWith (betaExpansionOneDigit β) i p := by
      refine ⟨hp, fun k ↦ ?_⟩
      have horb :
          ∀ r, Dynamics.upperBetaOrbit β (i + r + p) = Dynamics.upperBetaOrbit β (i + r) := by
        intro r
        induction r with
        | zero =>
          have : i + 0 + p = j := by omega
          rw [this, Nat.add_zero]
          exact hij_eq.symm
        | succ r ih =>
          have h1 : i + (r + 1) + p = (i + r + p) + 1 := by omega
          have h2 : i + (r + 1) = (i + r) + 1 := by omega
          rw [h1, h2, Dynamics.upperBetaOrbit_succ, ih, ← Dynamics.upperBetaOrbit_succ]
      rw [betaExpansionOneDigit_def, betaExpansionOneDigit_def, horb k]
    obtain ⟨⟨m₀, p₀⟩, hmp, _⟩ := existsUnique_isMinimalPeriodic ⟨i, p, hper⟩
    exact ⟨m₀, p₀, hmp⟩

end PeriodicityAndParry

section AsymptoticDensityHelpers

/-- If $A$ contains all sufficiently large elements of $B$, then
`ProbabilityTheory.lowerAsymptoticDensity B ≤ ProbabilityTheory.lowerAsymptoticDensity A`. -/
theorem lowerAsymptoticDensity_le_of_eventually_mem {A B : Set ℕ} {m₀ : ℕ}
    (h : ∀ m ≥ m₀, m ∈ B → m ∈ A) :
    ProbabilityTheory.lowerAsymptoticDensity B ≤ ProbabilityTheory.lowerAsymptoticDensity A := by
  have hsub : B \ Set.Iio m₀ ⊆ A := fun m ⟨hmB, hm_ge⟩ ↦ h m (not_lt.mp hm_ge) hmB
  have hfin : (symmDiff B (B \ Set.Iio m₀)).Finite := by
    refine (Set.finite_Iio m₀).subset fun x hx ↦ ?_
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_Iio] at hx
    rcases hx with ⟨hxB, hnot⟩ | ⟨⟨hxB, _⟩, hnB⟩
    · by_contra hge
      exact hnot ⟨hxB, hge⟩
    · exact absurd hxB hnB
  rw [ProbabilityTheory.lowerAsymptoticDensity_congr_symmDiff hfin]
  exact ProbabilityTheory.lowerAsymptoticDensity_mono hsub

/-- Any subset $A \subseteq \mathbb{N}$ with positive lower asymptotic density is infinite. -/
theorem infinite_of_lowerAsymptoticDensity_pos {A : Set ℕ}
    (hpos : 0 < ProbabilityTheory.lowerAsymptoticDensity A) : A.Infinite :=
  Dynamics.infinite_of_upperNaturalDensity_pos
    (hpos.trans_le (ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity A))

end AsymptoticDensityHelpers

section SalemNotPurelyPeriodic

/-- For any Salem number $\beta$, $d_\beta(1)$ cannot be purely periodic (Section 2, line 177). -/
theorem not_isSimpleParryNumber_of_isSalem {β : ℝ} (hβ : β.IsSalem) :
    ¬ IsSimpleParryNumber β := by
  rintro ⟨_, p, h0p⟩
  have horb_eq : Dynamics.upperBetaOrbit β p = 1 := by
    have hs1 := (hasSum_betaExpansionOneDigit hβ.one_lt p).tsum_eq
    have hs0 := (hasSum_betaExpansionOneDigit hβ.one_lt 0).tsum_eq
    rw [Dynamics.upperBetaOrbit_zero] at hs0
    rw [← hs1, ← hs0]
    congr 1 with k
    have hk : betaExpansionOneDigit β (p + k) = betaExpansionOneDigit β k := by
      simpa [Nat.add_comm] using h0p.1.2 k
    rw [zero_add, hk]
  have hsum : (∑ k ∈ Finset.range p, (betaExpansionOneDigit β k : ℝ) / β ^ (k + 1)) =
      1 - 1 / β ^ p := by
    simpa [horb_eq] using sum_betaExpansionOneDigit_div_pow hβ.pos 0 p
  let Q : ℤ[X] := X ^ p - C 1 -
    ∑ k ∈ Finset.range p, C (betaExpansionOneDigit β k : ℤ) * X ^ (p - 1 - k)
  have hroot : aeval β Q = 0 := by
    have hmul := congrArg (· * β ^ p) hsum
    have hbp : β ^ p ≠ 0 := pow_ne_zero p hβ.pos.ne'
    simp only [Finset.sum_mul, sub_mul, one_mul, one_div_mul_cancel hbp] at hmul
    have hterm : ∀ k ∈ Finset.range p,
        (betaExpansionOneDigit β k : ℝ) / β ^ (k + 1) * β ^ p =
          (betaExpansionOneDigit β k : ℝ) * β ^ (p - 1 - k) := by
      intro k hk
      have hk_lt : k < p := Finset.mem_range.mp hk
      field_simp [hβ.pos.ne']
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    have hsum_eq : (∑ k ∈ Finset.range p, (betaExpansionOneDigit β k : ℝ) * β ^ (p - 1 - k)) =
        β ^ p - 1 := by
      simpa only [Finset.sum_congr rfl hterm] using hmul
    dsimp only [Q]
    rw [aeval_def, eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_one, ← aeval_def,
      map_sum]
    simp only [map_mul, map_pow, aeval_X, map_natCast]
    rw [hsum_eq, sub_self]
  have hdvd : minpoly ℚ β ∣ Q.map (algebraMap ℤ ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral]
    exact Polynomial.map_dvd (algebraMap ℤ ℚ)
      (minpoly.isIntegrallyClosed_dvd hβ.isIntegral hroot)
  have hinv_mem : ((β : ℂ)⁻¹) ∈ (minpoly ℚ β).rootSet ℂ :=
    hβ.inv_mem_rootSet_minpoly
      (ofReal_mem_rootSet_minpoly hβ.isIntegral.tower_top.isAlgebraic)
  have hinv_root_C : aeval ((β : ℂ)⁻¹) Q = 0 := by
    have hq : aeval ((β : ℂ)⁻¹) (Q.map (algebraMap ℤ ℚ)) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (aeval_eq_zero_of_mem_rootSet hinv_mem)
    rwa [aeval_map_algebraMap] at hq
  have hinv_root : aeval (β⁻¹) Q = 0 := by
    apply (algebraMap ℝ ℂ).injective
    rw [map_zero, ← hinv_root_C]
    simpa using (aeval_algebraMap_apply ℂ (β⁻¹) Q).symm
  dsimp only [Q] at hinv_root
  rw [aeval_def, eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_one, ← aeval_def,
    map_sum] at hinv_root
  simp only [map_mul, map_pow, aeval_X, map_natCast] at hinv_root
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.range p, (betaExpansionOneDigit β k : ℝ) * (β⁻¹) ^ (p - 1 - k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (inv_nonneg.mpr hβ.pos.le) _)
  have hp_pos : 1 ≤ p := h0p.1.1
  have hpow_lt : (β⁻¹) ^ p < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr hβ.pos.le) (inv_lt_one_of_one_lt₀ hβ.one_lt) (by omega : p ≠ 0)
  linarith

end SalemNotPurelyPeriodic

section SelfLexicographicUniqueness

/-- Strict lexicographic order `<_lex` on infinite sequences `ℕ → ℕ`. -/
def LexLt (u v : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, (∀ j < k, u j = v j) ∧ u k < v k

/-- **Parry's self-lexicographic uniqueness theorem (`\ref{Selflex}`)**: if $\beta > 1$ and a
bounded, non-eventually-zero sequence $c : \mathbb{N} \to \mathbb{N}$ satisfies
$\sum_{k=0}^\infty c_k \beta^{-(k+1)} = 1$ and $\sigma^m(c) <_{\mathrm{lex}} c$ for all $m \ge 1$,
then $c$ coincides with `betaExpansionOneDigit β`. -/
theorem betaExpansionOneDigit_eq_of_selfLex {β : ℝ} (hβ : 1 < β) {c : ℕ → ℕ}
    (hbound : ∃ B : ℕ, ∀ k : ℕ, c k ≤ B)
    (hnz : ∀ m : ℕ, ∃ k : ℕ, c (m + k) ≠ 0)
    (hsum : ∑' k : ℕ, (c k : ℝ) / β ^ (k + 1) = 1)
    (hlex : ∀ m : ℕ, 1 ≤ m → LexLt (fun k ↦ c (m + k)) c) :
    betaExpansionOneDigit β = c := by
  obtain ⟨B, hB⟩ := hbound
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hgeom : Summable (fun k : ℕ ↦ (B : ℝ) * (1 / β) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)).comp_injective
      (add_left_injective 1)).mul_left (B : ℝ)
  have hsummable : ∀ m : ℕ, Summable (fun k : ℕ ↦ (c (m + k) : ℝ) / β ^ (k + 1)) := by
    intro m
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
    rw [one_div_pow, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hB (m + k))) (by positivity)
  let y : ℕ → ℝ := fun m ↦ ∑' k : ℕ, (c (m + k) : ℝ) / β ^ (k + 1)
  have hy0 : y 0 = 1 := by simpa [y] using hsum
  have hy_rec : ∀ m : ℕ, β * y m = (c m : ℝ) + y (m + 1) := by
    intro m
    have hs := (hsummable m).tsum_eq_zero_add
    dsimp only [y]
    rw [hs, Nat.add_zero, pow_one, mul_add, mul_div_cancel₀ _ hβ0.ne']
    congr 1
    rw [← tsum_mul_left]
    congr 1 with k
    have hidx : m + (k + 1) = (m + 1) + k := by omega
    rw [hidx, pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ hβ0.ne']
  have hy_pos : ∀ m : ℕ, 0 < y m := by
    intro m
    obtain ⟨k, hk⟩ := hnz m
    calc (0 : ℝ) < (c (m + k) : ℝ) / β ^ (k + 1) :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) (pow_pos hβ0 (k + 1))
      _ ≤ y m := (hsummable m).le_tsum k (fun _ _ ↦ by positivity)
  have hy_le_bound : ∀ m : ℕ, y m ≤ (B : ℝ) / (β - 1) := by
    intro m
    calc y m ≤ ∑' k : ℕ, (B : ℝ) * (1 / β) ^ (k + 1) :=
          (hsummable m).tsum_le_tsum (fun k ↦ by
            rw [one_div_pow, ← mul_div_assoc, mul_one]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hB (m + k))) (by positivity)) hgeom
      _ = (B : ℝ) * ((1 / β) * ∑' k : ℕ, (1 / β) ^ k) := by
          rw [tsum_mul_left]
          congr 1
          simp_rw [pow_succ', tsum_mul_left]
      _ = (B : ℝ) / (β - 1) := by
          rw [tsum_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)]
          field_simp [hβ0.ne', hβ1.ne']
  have hy_le_one : ∀ m : ℕ, y m ≤ 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨m₀, hm₀⟩ := hnot
    let S : Set ℝ := range y
    have hSbdd : BddAbove S := ⟨(B : ℝ) / (β - 1), by rintro _ ⟨m, rfl⟩; exact hy_le_bound m⟩
    let M : ℝ := sSup S
    have hM_gt : 1 < M := hm₀.trans_le (le_csSup hSbdd ⟨m₀, rfl⟩)
    have hM_lt : 1 + (M - 1) / β < M := by
      have : (M - 1) / β < M - 1 := div_lt_self (sub_pos.mpr hM_gt) hβ
      linarith
    obtain ⟨_, ⟨m, rfl⟩, hm_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty y) hM_lt
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq0 : m = 0 := by omega
      subst hm_eq0
      have : (M - 1) / β > 0 := div_pos (sub_pos.mpr hM_gt) hβ0
      linarith [hy0]
    obtain ⟨j, hj_eq, hj_lt⟩ := hlex m hm_pos
    have hexpand : ∀ r : ℕ,
        y r = (∑ i ∈ Finset.range (j + 1), (c (r + i) : ℝ) / β ^ (i + 1)) +
          y (r + j + 1) / β ^ (j + 1) := by
      intro r
      have hpart := (hsummable r).sum_add_tsum_nat_add (j + 1)
      dsimp only [y]
      rw [← hpart]
      congr 1
      rw [← tsum_div_const]
      congr 1 with k
      have hidx : r + (k + (j + 1)) = (r + j + 1) + k := by omega
      have hexp : k + (j + 1) + 1 = (k + 1) + (j + 1) := by omega
      rw [hidx, hexp, pow_add, div_div]
    have hym := hexpand m
    have hy0_exp := hexpand 0
    rw [hy0, zero_add] at hy0_exp
    have hsum_diff :
        (∑ i ∈ Finset.range (j + 1), (c (m + i) : ℝ) / β ^ (i + 1)) -
          (∑ i ∈ Finset.range (j + 1), (c (0 + i) : ℝ) / β ^ (i + 1)) =
        ((c (m + j) : ℝ) - (c j : ℝ)) / β ^ (j + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, zero_add]
      have hprev :
          (∑ i ∈ Finset.range j, (c (m + i) : ℝ) / β ^ (i + 1)) =
            (∑ i ∈ Finset.range j, (c (0 + i) : ℝ) / β ^ (i + 1)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [zero_add]
        exact congrArg (fun d : ℕ ↦ (d : ℝ) / β ^ (i + 1)) (hj_eq i (Finset.mem_range.mp hi))
      rw [hprev, sub_div]
      ring
    have hdiff : y m - 1 =
        (((c (m + j) : ℝ) - (c j : ℝ)) + (y (m + j + 1) - y (j + 1))) / β ^ (j + 1) := by
      rw [add_div, ← hsum_diff, sub_div]
      linarith [hym, hy0_exp]
    have hcj : (c (m + j) : ℝ) - (c j : ℝ) ≤ -1 := by
      have : (c (m + j) : ℝ) + 1 ≤ (c j : ℝ) := by exact_mod_cast hj_lt
      linarith
    have hymj : y (m + j + 1) ≤ M := le_csSup hSbdd ⟨m + j + 1, rfl⟩
    have hyj1 : 0 ≤ y (j + 1) := (hy_pos (j + 1)).le
    have hpow_ge : β ≤ β ^ (j + 1) := by
      simpa using pow_le_pow_right₀ hβ.le (Nat.le_add_left 1 j)
    have hle_div : (((c (m + j) : ℝ) - (c j : ℝ)) + (y (m + j + 1) - y (j + 1))) / β ^ (j + 1) ≤
        (M - 1) / β := by
      calc (((c (m + j) : ℝ) - (c j : ℝ)) + (y (m + j + 1) - y (j + 1))) / β ^ (j + 1)
          ≤ (M - 1) / β ^ (j + 1) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (M - 1) / β :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hM_gt.le) hβ0 hpow_ge
    linarith [hdiff, hle_div, hm_gt]
  have horb_eq : ∀ m : ℕ, Dynamics.upperBetaOrbit β m = y m := by
    intro m
    induction m with
    | zero => exact hy0.symm
    | succ m ih =>
      rw [Dynamics.upperBetaOrbit_succ, ih, Dynamics.upperBetaMap_apply]
      have hceil : Nat.ceil (β * y m) = c m + 1 := by
        refine le_antisymm ?_ ?_
        · exact Nat.ceil_le.mpr (by push_cast; linarith [hy_rec m, hy_le_one (m + 1)])
        · exact Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by linarith [hy_rec m, hy_pos (m + 1)]))
      rw [hceil, Nat.add_sub_cancel]
      linarith [hy_rec m]
  ext m
  rw [betaExpansionOneDigit_def, horb_eq m]
  have hceil : Nat.ceil (β * y m) = c m + 1 := by
    refine le_antisymm ?_ ?_
    · exact Nat.ceil_le.mpr (by push_cast; linarith [hy_rec m, hy_le_one (m + 1)])
    · exact Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by linarith [hy_rec m, hy_pos (m + 1)]))
  rw [hceil, Nat.add_sub_cancel]

end SelfLexicographicUniqueness

end Papers.arxiv_2206_06675
