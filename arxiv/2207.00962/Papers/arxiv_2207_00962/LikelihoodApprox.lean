module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Ahmed Roman, Ilya
   Nemenman, "Low probability states, data statistics, and entropy estimation", arXiv:2207.00962
   (v1), https://arxiv.org/abs/2207.00962, DOI: https://doi.org/10.1103/PhysRevE.108.014101.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00962.OccupancyStats
public import PaperLib.Probability.Exchangeability.ChineseRestaurant
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pitman–Yor Marginal Log-Likelihood and Coincidence Expansion

This module formalizes the marginal log-likelihood $\mathcal{L}(\mathbf{n} \mid \alpha, d)$ of a
sample under a Pitman–Yor process prior, its exact exponential equivalence with the Pitman–Yor
exchangeable partition probability function (EPPF), its decomposition in terms of occupancy
thresholds $K_m$ and coincidence dispersion statistics $Q_j$, the power-series expansion and
non-asymptotic remainder bound for $Q(d)$ around $d = 0$, and the Dirichlet Process limit
$d \to 0^+$, following Hernández, Roman, and Nemenman (`arXiv:2207.00962v1`, `PRE.tex` §3 and
Appendix A.1).

## Main declarations

- `Papers.«arxiv-2207.00962».occupiedStates`: finite set of states with positive sample count.
- `Papers.«arxiv-2207.00962».occupiedCounts`: multiset of positive state sample counts.
- `Papers.«arxiv-2207.00962».pitmanYorEPPF`: Pitman–Yor exchangeable partition probability
  function (EPPF) $p_{d, \alpha}(\mathbf{n}_+)$.
- `Papers.«arxiv-2207.00962».pypLogLikelihood`: Pitman–Yor marginal log-likelihood
  $\mathcal{L}(\mathbf{n} \mid \alpha, d)$ (Eq. (27)).
- `Papers.«arxiv-2207.00962».exp_pypLogLikelihood_eq_pitmanYorEPPF`: exact identity
  $\exp(\mathcal{L}(\mathbf{n} \mid \alpha, d)) = p_{d, \alpha}(\mathbf{n}_+)$.
- `Papers.«arxiv-2207.00962».sum_log_alpha_add_mul_eq`: Gamma-ratio representation of
  $\sum_{l=1}^{K_1 - 1} \log(\alpha + l d)$ (Eq. (28)).
- `Papers.«arxiv-2207.00962».pypLogRemainder`: coincidence remainder function
  $Q(d) = \sum_{m=3}^{m_f} K_m \log(m - 1 - d)$ (Eq. (30)).
- `Papers.«arxiv-2207.00962».sum_log_gamma_sub_eq`: coincidence decomposition
  $\sum_{x \in \mathbb{K}} \log \Gamma(n_x - d) - K_1 \log \Gamma(1 - d) = K_2 \log(1 - d) + Q(d)$
  (Eq. (29)).
- `Papers.«arxiv-2207.00962».approxPypLogLikelihood`: linear-in-$d$ coincidence approximation
  $\mathcal{L}_a(\mathcal{K} \mid \alpha, d)$ (Eqs. (20), (33)).
- `Papers.«arxiv-2207.00962».pypLogLikelihood_eq_approx_add`: exact identity decomposing
  $\mathcal{L}(\mathbf{n} \mid \alpha, d)$ into $\mathcal{L}_a$, $Q_1 d$, and $Q(d)$.
- `Papers.«arxiv-2207.00962».hasSum_pypLogRemainder`: power-series identity
  $Q(0) - Q(d) = \sum_{j=1}^{\infty} Q_j d^j / j$ (Eq. (31)).
- `Papers.«arxiv-2207.00962».pypLogRemainder_taylor_bound`: non-asymptotic remainder bound
  $0 \le Q(0) - Q_1 d - Q(d) \le \frac{d^2}{2 - d} Q_2$.
- `Papers.«arxiv-2207.00962».tendsto_pypLogLikelihood_zero`: Dirichlet Process limit
  $\lim_{d \to 0^+} \mathcal{L}(\mathbf{n} \mid \alpha, d)$.

## Source correspondence

- `PRE.tex`, Section 2.2–2.3 (Eq. (17)): Pitman–Yor process, marginal
  evidence, and $d \to 0^+$ Dirichlet Process limit.
- `PRE.tex`, Section 3 (Eq. (20)): coincidence-based log-likelihood approximation
  $\mathcal{L}_a(\mathcal{K} \mid \alpha, d)$.
- `PRE.tex`, Appendix A.1 (Eqs. (27)–(33)): step-by-step
  derivation of the log-likelihood coincidence expansion and Taylor series of $Q(d)$.
-/

@[expose] public section

namespace Papers.arxiv_2207_00962

open scoped BigOperators Topology

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Finite set $\mathbb{K} = \{x \in \iota \mid n_x \ge 1\}$ of occupied states in the sample
$n : \iota \to \mathbb{N}$. -/
def occupiedStates (n : ι → ℕ) : Finset ι :=
  Finset.univ.filter fun x => 1 ≤ n x

/-- Definitional unfolding of `occupiedStates`. -/
lemma occupiedStates_def (n : ι → ℕ) :
    occupiedStates n = Finset.univ.filter fun x => 1 ≤ n x :=
  rfl

/-- Membership characterization for `occupiedStates`. -/
@[simp]
lemma mem_occupiedStates {n : ι → ℕ} {x : ι} :
    x ∈ occupiedStates n ↔ 1 ≤ n x := by
  simp [occupiedStates_def]

/-- The cardinality of `occupiedStates n` equals `occupancyThreshold n 1` ($K_1$). -/
theorem occupiedStates_card (n : ι → ℕ) :
    (occupiedStates n).card = occupancyThreshold n 1 := by
  rw [occupiedStates_def, occupancyThreshold_def]

/-- Multiset of positive state counts $\{n_x \mid x \in \mathbb{K}\}$ associated with a sample
$n : \iota \to \mathbb{N}$. -/
def occupiedCounts (n : ι → ℕ) : Multiset ℕ :=
  (occupiedStates n).val.map n

/-- Definitional unfolding of `occupiedCounts`. -/
lemma occupiedCounts_def (n : ι → ℕ) :
    occupiedCounts n = (occupiedStates n).val.map n :=
  rfl

/-- The cardinality of `occupiedCounts n` equals $K_1 = \mathrm{occupancyThreshold}\ n\ 1$. -/
theorem occupiedCounts_card (n : ι → ℕ) :
    (occupiedCounts n).card = occupancyThreshold n 1 := by
  rw [occupiedCounts_def, Multiset.card_map, Finset.card_val, occupiedStates_card]

/-- The sum of `occupiedCounts n` equals the total sample size $N = \sum_{x \in \iota} n_x$. -/
theorem occupiedCounts_sum (n : ι → ℕ) :
    (occupiedCounts n).sum = ∑ x, n x := by
  classical
  rw [occupiedCounts_def, Finset.sum_map_val]
  have hpart :=
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (fun x => 1 ≤ n x) n
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : ι => ¬ 1 ≤ n x), n x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hlt := (Finset.mem_filter.mp hx).2
    omega
  rw [hzero, add_zero] at hpart
  simpa [occupiedStates_def] using hpart

/-- Every element in `occupiedCounts n` is at least $1$. -/
theorem pos_of_mem_occupiedCounts {n : ι → ℕ} {s : ℕ} (hs : s ∈ occupiedCounts n) :
    1 ≤ s := by
  rw [occupiedCounts_def, Multiset.mem_map] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  exact mem_occupiedStates.mp (Finset.mem_def.mpr hx)

/-- Pitman–Yor exchangeable partition probability function (EPPF) $p_{d, \alpha}(\mathbf{n}_+)$
for discount $d$, concentration $\alpha$, and multiset of positive block counts `counts`. -/
noncomputable def pitmanYorEPPF (d α : ℝ) (counts : Multiset ℕ) : ℝ :=
  ((∏ i ∈ Finset.Ico 1 counts.card, (α + (i : ℝ) * d)) *
    (counts.map fun s => ∏ r ∈ Finset.range (s - 1), (1 - d + (r : ℝ))).prod) /
    (∏ t ∈ Finset.Ico 1 counts.sum, (α + (t : ℝ)))

/-- Definitional unfolding of `pitmanYorEPPF`. -/
lemma pitmanYorEPPF_def (d α : ℝ) (counts : Multiset ℕ) :
    pitmanYorEPPF d α counts =
      ((∏ i ∈ Finset.Ico 1 counts.card, (α + (i : ℝ) * d)) *
        (counts.map fun s => ∏ r ∈ Finset.range (s - 1), (1 - d + (r : ℝ))).prod) /
        (∏ t ∈ Finset.Ico 1 counts.sum, (α + (t : ℝ))) :=
  rfl

/-- Normalization of `pitmanYorEPPF` on a single observation `{1}`. -/
lemma pitmanYorEPPF_singleton_one (d α : ℝ) :
    pitmanYorEPPF d α {1} = 1 := by
  simp [pitmanYorEPPF_def]

/-- Pitman–Yor marginal log-likelihood $\mathcal{L}(\mathbf{n} \mid \alpha, d)$ (Eq. (27)):
$\sum_{l=1}^{K_1 - 1} \log(\alpha + l d) + \sum_{x \in \mathbb{K}} \log \Gamma(n_x - d) -
K_1 \log \Gamma(1 - d) + \log \Gamma(1 + \alpha) - \log \Gamma(N + \alpha)$. -/
noncomputable def pypLogLikelihood (n : ι → ℕ) (α d : ℝ) : ℝ :=
  (∑ l ∈ Finset.Ico 1 (occupancyThreshold n 1), Real.log (α + (l : ℝ) * d)) +
    (∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d))) -
    (occupancyThreshold n 1 : ℝ) * Real.log (Real.Gamma (1 - d)) +
    Real.log (Real.Gamma (1 + α)) -
    Real.log (Real.Gamma ((∑ x, n x : ℝ) + α))

/-- Definitional unfolding of `pypLogLikelihood`. -/
lemma pypLogLikelihood_def (n : ι → ℕ) (α d : ℝ) :
    pypLogLikelihood n α d =
      (∑ l ∈ Finset.Ico 1 (occupancyThreshold n 1), Real.log (α + (l : ℝ) * d)) +
        (∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d))) -
        (occupancyThreshold n 1 : ℝ) * Real.log (Real.Gamma (1 - d)) +
        Real.log (Real.Gamma (1 + α)) -
        Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)) :=
  rfl

/-- Coincidence remainder function $Q(d) = \sum_{m=3}^{m_f} K_m \log(m - 1 - d)$ (Eq. (30))
appearing in the exact decomposition of the Pitman–Yor marginal log-likelihood. -/
noncomputable def pypLogRemainder (n : ι → ℕ) (d : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
    (occupancyThreshold n m : ℝ) * Real.log ((m : ℝ) - 1 - d)

/-- Definitional unfolding of `pypLogRemainder`. -/
lemma pypLogRemainder_def (n : ι → ℕ) (d : ℝ) :
    pypLogRemainder n d =
      ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
        (occupancyThreshold n m : ℝ) * Real.log ((m : ℝ) - 1 - d) :=
  rfl

/-- Linear-in-$d$ coincidence approximation $\mathcal{L}_a(\mathcal{K} \mid \alpha, d)$
(Eqs. (20), (33)) to the Pitman–Yor marginal log-likelihood around $d = 0$,
obtained by replacing $Q(d)$ with $-Q_1 d$ (dropping the $d$-independent constant $Q(0)$). -/
noncomputable def approxPypLogLikelihood (n : ι → ℕ) (α d : ℝ) : ℝ :=
  ((occupancyThreshold n 1 : ℝ) - 1) * Real.log d +
    Real.log (Real.Gamma (α / d + (occupancyThreshold n 1 : ℝ))) -
    Real.log (Real.Gamma (α / d + 1)) +
    Real.log (Real.Gamma (1 + α)) -
    Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)) +
    (occupancyThreshold n 2 : ℝ) * Real.log (1 - d) -
    dispersionStat n 1 * d

/-- Definitional unfolding of `approxPypLogLikelihood`. -/
lemma approxPypLogLikelihood_def (n : ι → ℕ) (α d : ℝ) :
    approxPypLogLikelihood n α d =
      ((occupancyThreshold n 1 : ℝ) - 1) * Real.log d +
        Real.log (Real.Gamma (α / d + (occupancyThreshold n 1 : ℝ))) -
        Real.log (Real.Gamma (α / d + 1)) +
        Real.log (Real.Gamma (1 + α)) -
        Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)) +
        (occupancyThreshold n 2 : ℝ) * Real.log (1 - d) -
        dispersionStat n 1 * d :=
  rfl

end Definitions

section GammaIdentities

private lemma gamma_add_natCast (z : ℝ) (k : ℕ) (hz : ∀ r < k, z + (r : ℝ) ≠ 0) :
    Real.Gamma (z + (k : ℝ)) = Real.Gamma z * ∏ r ∈ Finset.range k, (z + (r : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hzk : z + (k : ℝ) ≠ 0 := hz k (Nat.lt_succ_self k)
    have hrec : Real.Gamma (z + ((k + 1 : ℕ) : ℝ)) = (z + (k : ℝ)) * Real.Gamma (z + (k : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hzk]
    rw [hrec, ih (fun r hr => hz r (Nat.lt_succ_of_lt hr)), Finset.prod_range_succ]
    ring

private lemma gamma_sub_one_add_nat (d : ℝ) (hd1 : d < 1) {s : ℕ} (hs : 1 ≤ s) :
    Real.Gamma ((s : ℝ) - d) =
      Real.Gamma (1 - d) * ∏ r ∈ Finset.range (s - 1), (1 - d + (r : ℝ)) := by
  have harg : (1 - d) + ((s - 1 : ℕ) : ℝ) = (s : ℝ) - d := by
    rw [Nat.cast_sub hs, Nat.cast_one]
    ring
  rw [← harg]
  refine gamma_add_natCast (1 - d) (s - 1) fun r _ => ?_
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith

private lemma gamma_add_counts_eq (α : ℝ) (hα : -1 < α) {N : ℕ} (hN : 1 ≤ N) :
    Real.Gamma ((N : ℝ) + α) =
      Real.Gamma (1 + α) * ∏ t ∈ Finset.Ico 1 N, (α + (t : ℝ)) := by
  have harg : (1 + α) + ((N - 1 : ℕ) : ℝ) = (N : ℝ) + α := by
    rw [Nat.cast_sub hN, Nat.cast_one]
    ring
  rw [← harg, gamma_add_natCast (1 + α) (N - 1) (fun r _ => by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith)]
  congr 1
  refine Finset.prod_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Ico]
    omega
  · intro r₁ _ r₂ _ h
    exact Nat.succ.inj h
  · intro t ht
    rw [Finset.mem_Ico] at ht
    refine ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    rw [Nat.cast_add, Nat.cast_one]
    ring

/-- Exponential identity connecting `pypLogLikelihood` to `pitmanYorEPPF`:
for $0 \le d < 1$, $\alpha > -d$, and $K_1 \ge 1$,
$\exp(\mathcal{L}(\mathbf{n} \mid \alpha, d)) = p_{d, \alpha}(\mathbf{n}_+)$. -/
theorem exp_pypLogLikelihood_eq_pitmanYorEPPF {ι : Type*} [Fintype ι] (n : ι → ℕ)
    {α d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hα : -d < α)
    (hK1 : 1 ≤ occupancyThreshold n 1) :
    Real.exp (pypLogLikelihood n α d) =
      pitmanYorEPPF d α (occupiedCounts n) := by
  let K₁ : ℕ := occupancyThreshold n 1
  let N : ℕ := ∑ x, n x
  have hN1 : 1 ≤ N := le_trans hK1 (occupancyThreshold_one_le_sum_counts n)
  have h1d_pos : 0 < 1 - d := sub_pos.mpr hd1
  have h1α_pos : 0 < 1 + α := by linarith
  have hNα_pos : 0 < (N : ℝ) + α := by
    have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hG1d : Real.Gamma (1 - d) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos h1d_pos)
  have hG1α : Real.Gamma (1 + α) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos h1α_pos)
  have hGNα : Real.Gamma ((N : ℝ) + α) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hNα_pos)
  have hA :
      Real.exp (∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d)) =
        ∏ l ∈ Finset.Ico 1 K₁, (α + (l : ℝ) * d) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun l hl => Real.exp_log ?_
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hl).1
    nlinarith
  have hB :
      Real.exp (∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d))) =
        ∏ x ∈ occupiedStates n, Real.Gamma ((n x : ℝ) - d) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun x hx => Real.exp_log (Real.Gamma_pos_of_pos ?_)
    have hnx1 : (1 : ℝ) ≤ (n x : ℝ) := by exact_mod_cast mem_occupiedStates.mp hx
    linarith
  have hC :
      Real.exp ((K₁ : ℝ) * Real.log (Real.Gamma (1 - d))) =
        Real.Gamma (1 - d) ^ K₁ := by
    rw [Real.exp_nat_mul, Real.exp_log (Real.Gamma_pos_of_pos h1d_pos)]
  have hD : Real.exp (Real.log (Real.Gamma (1 + α))) = Real.Gamma (1 + α) :=
    Real.exp_log (Real.Gamma_pos_of_pos h1α_pos)
  have hE : Real.exp (Real.log (Real.Gamma ((N : ℝ) + α))) = Real.Gamma ((N : ℝ) + α) :=
    Real.exp_log (Real.Gamma_pos_of_pos hNα_pos)
  have hB_prod :
      (∏ x ∈ occupiedStates n, Real.Gamma ((n x : ℝ) - d)) =
        Real.Gamma (1 - d) ^ K₁ *
          ((occupiedCounts n).map fun s => ∏ r ∈ Finset.range (s - 1), (1 - d + (r : ℝ))).prod := by
    have hterm :
        (∏ x ∈ occupiedStates n, Real.Gamma ((n x : ℝ) - d)) =
          ∏ x ∈ occupiedStates n,
            (Real.Gamma (1 - d) * ∏ r ∈ Finset.range (n x - 1), (1 - d + (r : ℝ))) :=
      Finset.prod_congr rfl fun x hx => gamma_sub_one_add_nat d hd1 (mem_occupiedStates.mp hx)
    rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, occupiedStates_card, occupiedCounts_def,
      Multiset.map_map, Finset.prod_map_val]
    rfl
  have hE_prod :
      Real.Gamma ((N : ℝ) + α) =
        Real.Gamma (1 + α) * ∏ t ∈ Finset.Ico 1 N, (α + (t : ℝ)) :=
    gamma_add_counts_eq α (by linarith) hN1
  have hprodN_ne : (∏ t ∈ Finset.Ico 1 N, (α + (t : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t ht => ne_of_gt ?_
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ht).1
    linarith
  rw [pypLogLikelihood_def, ← Nat.cast_sum, Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_add]
  change (Real.exp (∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d)) *
      Real.exp (∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d))) /
      Real.exp ((K₁ : ℝ) * Real.log (Real.Gamma (1 - d)))) *
      Real.exp (Real.log (Real.Gamma (1 + α))) /
      Real.exp (Real.log (Real.Gamma ((N : ℝ) + α))) =
    pitmanYorEPPF d α (occupiedCounts n)
  rw [hA, hB, hC, hD, hE, hB_prod, hE_prod, pitmanYorEPPF_def,
    occupiedCounts_card, occupiedCounts_sum]
  change ((∏ l ∈ Finset.Ico 1 K₁, (α + (l : ℝ) * d)) *
      (Real.Gamma (1 - d) ^ K₁ *
        ((occupiedCounts n).map fun s =>
          ∏ r ∈ Finset.range (s - 1), (1 - d + (r : ℝ))).prod) /
      Real.Gamma (1 - d) ^ K₁) *
      Real.Gamma (1 + α) /
      (Real.Gamma (1 + α) * ∏ t ∈ Finset.Ico 1 N, (α + (t : ℝ))) =
    ((∏ i ∈ Finset.Ico 1 K₁, (α + (i : ℝ) * d)) *
      ((occupiedCounts n).map fun s =>
        ∏ r ∈ Finset.range (s - 1), (1 - d + (r : ℝ))).prod) /
      (∏ t ∈ Finset.Ico 1 N, (α + (t : ℝ)))
  have hG1d_pow : Real.Gamma (1 - d) ^ K₁ ≠ 0 := pow_ne_zero K₁ hG1d
  field_simp [hG1d_pow, hG1α, hprodN_ne]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by ring

/-- First-term Gamma-ratio identity (Eq. (28)): for $\alpha > 0$, $d > 0$, and $K_1 \ge 1$,
$\sum_{l=1}^{K_1 - 1} \log(\alpha + l d) =
(K_1 - 1) \log d + \log \Gamma(\alpha / d + K_1) - \log \Gamma(\alpha / d + 1)$. -/
theorem sum_log_alpha_add_mul_eq {ι : Type*} [Fintype ι] (n : ι → ℕ)
    {α d : ℝ} (hα : 0 < α) (hd : 0 < d) (hK1 : 1 ≤ occupancyThreshold n 1) :
    ∑ l ∈ Finset.Ico 1 (occupancyThreshold n 1), Real.log (α + (l : ℝ) * d) =
      ((occupancyThreshold n 1 : ℝ) - 1) * Real.log d +
        Real.log (Real.Gamma (α / d + (occupancyThreshold n 1 : ℝ))) -
        Real.log (Real.Gamma (α / d + 1)) := by
  let K₁ : ℕ := occupancyThreshold n 1
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hsplit :
      ∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d) =
        (∑ _ ∈ Finset.Ico 1 K₁, Real.log d) +
          ∑ l ∈ Finset.Ico 1 K₁,
            (Real.log (Real.Gamma (α / d + ((l + 1 : ℕ) : ℝ))) -
              Real.log (Real.Gamma (α / d + (l : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hl).1
    have hpos_arg : 0 < α / d + (l : ℝ) := add_pos (div_pos hα hd) (by linarith)
    have hmul : α + (l : ℝ) * d = d * (α / d + (l : ℝ)) := by
      field_simp [hd_ne]
    have hgamma :
        Real.Gamma (α / d + ((l + 1 : ℕ) : ℝ)) =
          (α / d + (l : ℝ)) * Real.Gamma (α / d + (l : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (ne_of_gt hpos_arg)]
    rw [hmul, Real.log_mul hd_ne (ne_of_gt hpos_arg), hgamma,
      Real.log_mul (ne_of_gt hpos_arg) (ne_of_gt (Real.Gamma_pos_of_pos hpos_arg))]
    ring
  have hconst :
      (∑ _ ∈ Finset.Ico 1 K₁, Real.log d) = ((K₁ : ℝ) - 1) * Real.log d := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hK1, Nat.cast_one]
  have htel :
      ∑ l ∈ Finset.Ico 1 K₁,
        (Real.log (Real.Gamma (α / d + ((l + 1 : ℕ) : ℝ))) -
          Real.log (Real.Gamma (α / d + (l : ℝ)))) =
        Real.log (Real.Gamma (α / d + (K₁ : ℝ))) - Real.log (Real.Gamma (α / d + 1)) := by
    have hsum := Finset.sum_Ico_sub (fun l : ℕ => Real.log (Real.Gamma (α / d + (l : ℝ)))) hK1
    simpa [Nat.cast_one] using hsum
  change ∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d) =
    ((K₁ : ℝ) - 1) * Real.log d +
      Real.log (Real.Gamma (α / d + (K₁ : ℝ))) - Real.log (Real.Gamma (α / d + 1))
  rw [hsplit, hconst, htel]
  ring

end GammaIdentities

section CoincidenceDecomposition

private lemma log_gamma_sub_succ {d : ℝ} (hd : d < 1) {m : ℕ} (hm : 2 ≤ m) :
    Real.log (Real.Gamma ((m : ℝ) - d)) -
        Real.log (Real.Gamma (((m - 1 : ℕ) : ℝ) - d)) =
      Real.log ((m : ℝ) - 1 - d) := by
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) - 1 - d := by linarith
  have harg : (m : ℝ) - d = ((m : ℝ) - 1 - d) + 1 := by ring
  rw [hm_cast, harg, Real.Gamma_add_one (ne_of_gt hpos),
    Real.log_mul (ne_of_gt hpos) (ne_of_gt (Real.Gamma_pos_of_pos hpos))]
  ring

/-- Coincidence decomposition of the log-Gamma sum (Eq. (29)): for any $d < 1$,
$\sum_{x \in \mathbb{K}} \log \Gamma(n_x - d) - K_1 \log \Gamma(1 - d) =
K_2 \log(1 - d) + Q(d)$. -/
theorem sum_log_gamma_sub_eq {ι : Type*} [Fintype ι] (n : ι → ℕ) {d : ℝ} (hd : d < 1) :
    (∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d))) -
      (occupancyThreshold n 1 : ℝ) * Real.log (Real.Gamma (1 - d)) =
    (occupancyThreshold n 2 : ℝ) * Real.log (1 - d) + pypLogRemainder n d := by
  classical
  let f : ℕ → ℝ := fun m => if m = 0 then 0 else Real.log (Real.Gamma ((m : ℝ) - d))
  have hsum_occ :
      ∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d)) = ∑ x : ι, f (n x) := by
    have hpart :=
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (fun x => 1 ≤ n x)
        (fun x => f (n x))
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : ι => 1 ≤ n x), f (n x) =
          ∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d)) := by
      rw [occupiedStates_def]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hnx := (Finset.mem_filter.mp hx).2
      simp [f, show n x ≠ 0 by omega]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : ι => ¬ 1 ≤ n x), f (n x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hnx := (Finset.mem_filter.mp hx).2
      simp [f, show n x = 0 by omega]
    rw [h1, h0, add_zero] at hpart
    exact hpart
  rw [hsum_occ, sum_real_eq_sum_occupancyThreshold n f rfl, pypLogRemainder_def]
  let mf : ℕ := maxOccupancy n
  change (∑ m ∈ Finset.Icc 1 mf, (occupancyThreshold n m : ℝ) * (f m - f (m - 1))) -
      (occupancyThreshold n 1 : ℝ) * Real.log (Real.Gamma (1 - d)) =
    (occupancyThreshold n 2 : ℝ) * Real.log (1 - d) +
      ∑ m ∈ Finset.Icc 3 mf, (occupancyThreshold n m : ℝ) * Real.log ((m : ℝ) - 1 - d)
  rcases eq_or_ne mf 0 with hmf0 | hmf_ne0
  · have hK1 : occupancyThreshold n 1 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
    have hK2 : occupancyThreshold n 2 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
    simp [hmf0, hK1, hK2]
  · have hIcc1 : Finset.Icc 1 mf = insert 1 (Finset.Icc 2 mf) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 mf := by simp
    rw [hIcc1, Finset.sum_insert hnot1]
    have hf1 : f 1 - f 0 = Real.log (Real.Gamma (1 - d)) := by simp [f]
    rw [hf1]
    have hcancel :
        (occupancyThreshold n 1 : ℝ) * Real.log (Real.Gamma (1 - d)) +
            (∑ m ∈ Finset.Icc 2 mf, (occupancyThreshold n m : ℝ) * (f m - f (m - 1))) -
          (occupancyThreshold n 1 : ℝ) * Real.log (Real.Gamma (1 - d)) =
        ∑ m ∈ Finset.Icc 2 mf, (occupancyThreshold n m : ℝ) * (f m - f (m - 1)) := by
      ring
    rw [hcancel]
    rcases eq_or_ne mf 1 with hmf1 | hmf_ne1
    · have hK2 : occupancyThreshold n 2 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
      have hIcc2 : Finset.Icc 2 mf = ∅ := Finset.Icc_eq_empty (by omega)
      have hIcc3 : Finset.Icc 3 mf = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hK2, hIcc2, hIcc3]
    · have hIcc2 : Finset.Icc 2 mf = insert 2 (Finset.Icc 3 mf) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 mf := by simp
      rw [hIcc2, Finset.sum_insert hnot2]
      have hf2 : f 2 - f 1 = Real.log (1 - d) := by
        have h2 := log_gamma_sub_succ hd (m := 2) le_rfl
        norm_num at h2
        simpa [f] using h2
      rw [hf2]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
      have hfm : f m - f (m - 1) = Real.log ((m : ℝ) - 1 - d) := by
        simpa [f, show m ≠ 0 by omega, show m - 1 ≠ 0 by omega] using
          log_gamma_sub_succ hd (by omega : 2 ≤ m)
      rw [hfm]

/-- Exact coincidence identity decomposing `pypLogLikelihood` into `approxPypLogLikelihood`,
$Q_1 d$, and $Q(d)$ (Eqs. (20), (33)): for $\alpha > 0$, $0 < d < 1$, and $K_1 \ge 1$,
$\mathcal{L}(\mathbf{n} \mid \alpha, d) = \mathcal{L}_a(\mathcal{K} \mid \alpha, d) + Q_1 d + Q(d)$.
-/
theorem pypLogLikelihood_eq_approx_add {ι : Type*} [Fintype ι] (n : ι → ℕ)
    {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d) (hd1 : d < 1)
    (hK1 : 1 ≤ occupancyThreshold n 1) :
    pypLogLikelihood n α d =
      approxPypLogLikelihood n α d + dispersionStat n 1 * d + pypLogRemainder n d := by
  rw [pypLogLikelihood_def,
    show (∑ l ∈ Finset.Ico 1 (occupancyThreshold n 1), Real.log (α + (l : ℝ) * d)) +
        (∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d))) -
        (occupancyThreshold n 1 : ℝ) * Real.log (Real.Gamma (1 - d)) +
        Real.log (Real.Gamma (1 + α)) -
        Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)) =
      (∑ l ∈ Finset.Ico 1 (occupancyThreshold n 1), Real.log (α + (l : ℝ) * d)) +
        ((∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d))) -
          (occupancyThreshold n 1 : ℝ) * Real.log (Real.Gamma (1 - d))) +
        Real.log (Real.Gamma (1 + α)) -
        Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)) by ring,
    sum_log_alpha_add_mul_eq n hα hd0 hK1, sum_log_gamma_sub_eq n hd1,
    approxPypLogLikelihood_def]
  ring

end CoincidenceDecomposition

section RemainderSeries

private lemma hasSum_log_sub_term {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {m : ℕ} (hm : 3 ≤ m) :
    HasSum (fun j : ℕ => (d / ((m : ℝ) - 1)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
      (Real.log ((m : ℝ) - 1) - Real.log ((m : ℝ) - 1 - d)) := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  have hdiff_pos : 0 < (m : ℝ) - 1 - d := by linarith
  have hx_nonneg : 0 ≤ d / ((m : ℝ) - 1) := div_nonneg hd0 (le_of_lt hm1_pos)
  have hx_lt_one : |d / ((m : ℝ) - 1)| < 1 := by
    rw [abs_of_nonneg hx_nonneg, div_lt_one hm1_pos]
    linarith
  have hlog :
      -Real.log (1 - d / ((m : ℝ) - 1)) =
        Real.log ((m : ℝ) - 1) - Real.log ((m : ℝ) - 1 - d) := by
    have h1sub : 1 - d / ((m : ℝ) - 1) = ((m : ℝ) - 1 - d) / ((m : ℝ) - 1) := by
      field_simp [hm1_ne]
    rw [h1sub, Real.log_div (ne_of_gt hdiff_pos) hm1_ne]
    ring
  rw [← hlog]
  simpa using Real.hasSum_pow_div_log_of_abs_lt_one hx_lt_one

/-- Power-series identity for $Q(0) - Q(d)$ (Eq. (31)): for $0 \le d < 1$,
$Q(0) - Q(d) = \sum_{j=0}^{\infty} Q_{j+1} d^{j+1} / (j + 1)$. -/
theorem hasSum_pypLogRemainder {ι : Type*} [Fintype ι] (n : ι → ℕ)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    HasSum (fun j : ℕ => dispersionStat n (j + 1) * d ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
      (pypLogRemainder n 0 - pypLogRemainder n d) := by
  have hsum_terms :
      HasSum
        (fun j : ℕ =>
          ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
            (occupancyThreshold n m : ℝ) *
              ((d / ((m : ℝ) - 1)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)))
        (∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) *
            (Real.log ((m : ℝ) - 1) - Real.log ((m : ℝ) - 1 - d))) := by
    refine hasSum_sum fun m hm => ?_
    exact (hasSum_log_sub_term hd0 hd1 (Finset.mem_Icc.mp hm).1).mul_left _
  have hfn :
      (fun j : ℕ =>
          ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
            (occupancyThreshold n m : ℝ) *
              ((d / ((m : ℝ) - 1)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) =
        (fun j : ℕ => dispersionStat n (j + 1) * d ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by
    ext j
    rw [dispersionStat_def, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [div_pow]
    ring
  have hval :
      (∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) *
            (Real.log ((m : ℝ) - 1) - Real.log ((m : ℝ) - 1 - d))) =
        pypLogRemainder n 0 - pypLogRemainder n d := by
    rw [pypLogRemainder_def, pypLogRemainder_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [sub_zero]
    ring
  rwa [hfn, hval] at hsum_terms

private lemma dispersionStat_add_two_le {ι : Type*} [Fintype ι] (n : ι → ℕ) (j : ℕ) :
    dispersionStat n (j + 2) ≤ dispersionStat n 2 * (1 / 2 : ℝ) ^ j := by
  rw [dispersionStat_def, dispersionStat_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hm1_ge2 : (2 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hpow_ge : (2 : ℝ) ^ j ≤ ((m : ℝ) - 1) ^ j := pow_le_pow_left₀ (by norm_num) hm1_ge2 j
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hinv_le : (((m : ℝ) - 1) ^ j)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
    have hinv : (((m : ℝ) - 1) ^ j)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := inv_anti₀ hpow_pos hpow_ge
    simpa [one_div, inv_pow] using hinv
  have hsplit :
      (occupancyThreshold n m : ℝ) / ((m : ℝ) - 1) ^ (j + 2) =
        ((occupancyThreshold n m : ℝ) / ((m : ℝ) - 1) ^ 2) * (((m : ℝ) - 1) ^ j)⁻¹ := by
    rw [pow_add, mul_comm (((m : ℝ) - 1) ^ j) (((m : ℝ) - 1) ^ 2),
      div_mul_eq_div_div, div_eq_mul_inv]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left hinv_le
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 2))

/-- Non-asymptotic remainder bound for the linear-in-$d$ approximation of $Q(d)$: for $0 \le d < 1$,
$0 \le Q(0) - Q_1 d - Q(d) \le \frac{d^2}{2 - d} Q_2$. -/
theorem pypLogRemainder_taylor_bound {ι : Type*} [Fintype ι] (n : ι → ℕ)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    0 ≤ pypLogRemainder n 0 - dispersionStat n 1 * d - pypLogRemainder n d ∧
      pypLogRemainder n 0 - dispersionStat n 1 * d - pypLogRemainder n d ≤
        d ^ 2 / (2 - d) * dispersionStat n 2 := by
  have h0 :
      HasSum (fun j : ℕ => dispersionStat n (j + 1) * d ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        ((pypLogRemainder n 0 - dispersionStat n 1 * d - pypLogRemainder n d) +
          ∑ i ∈ Finset.range 1,
            dispersionStat n (i + 1) * d ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) := by
    have h1 :
        (pypLogRemainder n 0 - dispersionStat n 1 * d - pypLogRemainder n d) +
          ∑ i ∈ Finset.range 1,
            dispersionStat n (i + 1) * d ^ (i + 1) / ((i + 1 : ℕ) : ℝ) =
          pypLogRemainder n 0 - pypLogRemainder n d := by
      simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_one, div_one]
      ring
    rw [h1]
    exact hasSum_pypLogRemainder n hd0 hd1
  have hshift := (hasSum_nat_add_iff 1).mpr h0
  have hterm_nonneg :
      ∀ j : ℕ, 0 ≤ dispersionStat n (j + 2) * d ^ (j + 2) / ((j + 2 : ℕ) : ℝ) := fun j =>
    div_nonneg (mul_nonneg (dispersionStat_nonneg n (j + 2)) (pow_nonneg hd0 (j + 2)))
      (Nat.cast_nonneg _)
  refine ⟨hshift.nonneg hterm_nonneg, ?_⟩
  have hgeom_sum :
      HasSum (fun j : ℕ => ((1 / 2 : ℝ) * dispersionStat n 2 * d ^ 2) * (d / 2) ^ j)
        (d ^ 2 / (2 - d) * dispersionStat n 2) := by
    have hr0 : 0 ≤ d / 2 := by linarith
    have hr1 : d / 2 < 1 := by linarith
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
      ((1 / 2 : ℝ) * dispersionStat n 2 * d ^ 2)
    have hval :
        ((1 / 2 : ℝ) * dispersionStat n 2 * d ^ 2) * (1 - d / 2)⁻¹ =
          d ^ 2 / (2 - d) * dispersionStat n 2 := by
      have h2d : 2 - d ≠ 0 := by linarith
      field_simp [h2d]
    rwa [hval] at hg
  refine hasSum_le (fun j => ?_) hshift hgeom_sum
  have hQ_le := dispersionStat_add_two_le n j
  have hj2_ge : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 2)
  have hinv_j : (((j + 2 : ℕ) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hj2_ge
  have hpow_split : d ^ (j + 2) = d ^ 2 * d ^ j := by
    rw [pow_add, mul_comm (d ^ j) (d ^ 2)]
  calc
    dispersionStat n (j + 2) * d ^ (j + 2) / ((j + 2 : ℕ) : ℝ)
        = dispersionStat n (j + 2) * (d ^ 2 * d ^ j) * (((j + 2 : ℕ) : ℝ))⁻¹ := by
          rw [hpow_split, div_eq_mul_inv]
    _ ≤ (dispersionStat n 2 * (1 / 2 : ℝ) ^ j) * (d ^ 2 * d ^ j) * (1 / 2 : ℝ) := by
          refine mul_le_mul ?_ hinv_j (inv_nonneg.mpr (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (dispersionStat_nonneg n 2) (by positivity)) (by positivity))
          exact mul_le_mul_of_nonneg_right hQ_le (by positivity)
    _ = ((1 / 2 : ℝ) * dispersionStat n 2 * d ^ 2) * (d / 2) ^ j := by
          simp only [div_eq_mul_inv, mul_pow]
          ring

end RemainderSeries

section DirichletLimit

private lemma tendsto_finset_sum_real {α : Type*} {s : Finset α} {f : α → ℝ → ℝ}
    {g : α → ℝ} {l : Filter ℝ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_log_gamma_of_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t : ℝ => Real.log (Real.Gamma t)) x := by
  have hdiff : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma fun m => by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
  exact (Real.continuousAt_log (ne_of_gt (Real.Gamma_pos_of_pos hx))).comp hdiff.continuousAt

/-- Dirichlet Process ($d \to 0^+$) limit of the Pitman–Yor marginal log-likelihood: for
$\alpha > 0$ and $K_1 \ge 1$,
$\lim_{d \to 0^+} \mathcal{L}(\mathbf{n} \mid \alpha, d) =
K_1 \log \alpha + \log \Gamma(\alpha) - \log \Gamma(N + \alpha) +
\sum_{x \in \mathbb{K}} \log \Gamma(n_x)$. -/
theorem tendsto_pypLogLikelihood_zero {ι : Type*} [Fintype ι] (n : ι → ℕ)
    {α : ℝ} (hα : 0 < α) (hK1 : 1 ≤ occupancyThreshold n 1) :
    Filter.Tendsto (fun d => pypLogLikelihood n α d) (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds ((occupancyThreshold n 1 : ℝ) * Real.log α + Real.log (Real.Gamma α) -
        Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)) +
        ∑ x ∈ occupiedStates n, Real.log (Real.Gamma (n x : ℝ)))) := by
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  let K₁ : ℕ := occupancyThreshold n 1
  have h1 :
      Filter.Tendsto
        (fun d : ℝ => ∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d))
        (nhds 0) (nhds (((K₁ : ℝ) - 1) * Real.log α)) := by
    have hsum :
        Filter.Tendsto
          (fun d : ℝ => ∑ l ∈ Finset.Ico 1 K₁, Real.log (α + (l : ℝ) * d))
          (nhds 0) (nhds (∑ _ ∈ Finset.Ico 1 K₁, Real.log α)) := by
      refine tendsto_finset_sum_real fun l _ => ?_
      have hlin : Filter.Tendsto (fun d : ℝ => α + (l : ℝ) * d) (nhds 0) (nhds α) := by
        simpa using (tendsto_const_nhds (x := α) (f := nhds (0 : ℝ))).add
          ((tendsto_const_nhds (x := (l : ℝ)) (f := nhds (0 : ℝ))).mul
            (Filter.tendsto_id : Filter.Tendsto (fun d : ℝ => d) (nhds 0) (nhds 0)))
      exact (Real.continuousAt_log (ne_of_gt hα)).tendsto.comp hlin
    have hconst : (∑ _ ∈ Finset.Ico 1 K₁, Real.log α) = ((K₁ : ℝ) - 1) * Real.log α := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hK1, Nat.cast_one]
    rwa [hconst] at hsum
  have h2 :
      Filter.Tendsto
        (fun d : ℝ => ∑ x ∈ occupiedStates n, Real.log (Real.Gamma ((n x : ℝ) - d)))
        (nhds 0) (nhds (∑ x ∈ occupiedStates n, Real.log (Real.Gamma (n x : ℝ)))) := by
    refine tendsto_finset_sum_real fun x hx => ?_
    have hnx_pos : (0 : ℝ) < (n x : ℝ) := Nat.cast_pos.mpr (mem_occupiedStates.mp hx)
    have hlin : Filter.Tendsto (fun d : ℝ => (n x : ℝ) - d) (nhds 0) (nhds (n x : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (n x : ℝ)) (f := nhds (0 : ℝ))).sub
        (Filter.tendsto_id : Filter.Tendsto (fun d : ℝ => d) (nhds 0) (nhds 0))
    exact (continuousAt_log_gamma_of_pos hnx_pos).tendsto.comp hlin
  have h3 :
      Filter.Tendsto
        (fun d : ℝ => (K₁ : ℝ) * Real.log (Real.Gamma (1 - d)))
        (nhds 0) (nhds 0) := by
    have hlin : Filter.Tendsto (fun d : ℝ => 1 - d) (nhds 0) (nhds (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := nhds (0 : ℝ))).sub
        (Filter.tendsto_id : Filter.Tendsto (fun d : ℝ => d) (nhds 0) (nhds 0))
    have hlg := (continuousAt_log_gamma_of_pos zero_lt_one).tendsto.comp hlin
    simpa [Real.Gamma_one, Real.log_one] using hlg.const_mul (K₁ : ℝ)
  have h4 :
      Filter.Tendsto
        (fun _ : ℝ =>
          Real.log (Real.Gamma (1 + α)) - Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)))
        (nhds 0)
        (nhds (Real.log (Real.Gamma (1 + α)) - Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)))) :=
    tendsto_const_nhds
  have hcomb := ((h1.add h2).sub h3).add h4
  have hG1α : Real.log (Real.Gamma (1 + α)) = Real.log α + Real.log (Real.Gamma α) := by
    rw [add_comm 1 α, Real.Gamma_add_one (ne_of_gt hα),
      Real.log_mul (ne_of_gt hα) (ne_of_gt (Real.Gamma_pos_of_pos hα))]
  have hlim_eq :
      ((K₁ : ℝ) - 1) * Real.log α +
          (∑ x ∈ occupiedStates n, Real.log (Real.Gamma (n x : ℝ))) - 0 +
          (Real.log (Real.Gamma (1 + α)) - Real.log (Real.Gamma ((∑ x, n x : ℝ) + α))) =
        (K₁ : ℝ) * Real.log α + Real.log (Real.Gamma α) -
          Real.log (Real.Gamma ((∑ x, n x : ℝ) + α)) +
          ∑ x ∈ occupiedStates n, Real.log (Real.Gamma (n x : ℝ)) := by
    rw [hG1α]
    ring
  rw [hlim_eq] at hcomb
  simpa [pypLogLikelihood_def, K₁, add_sub_assoc] using hcomb

end DirichletLimit

end Papers.arxiv_2207_00962
