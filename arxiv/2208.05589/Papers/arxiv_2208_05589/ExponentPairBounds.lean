module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Stucky, "Certain floor function sums
   over powers", arXiv:2208.05589, https://arxiv.org/abs/2208.05589. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.SawtoothSum
public import Papers.arxiv_2208_05589.GeneralWuZhai

import PaperLib.NumberTheory.ExponentialSum.AProcess
import PaperLib.NumberTheory.ExponentialSum.PowerPhaseExt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2208_05589.DualSawtooth

/-!
# Exponent-Pair Bounds, Theorem 1.3, Corollary 1.4(3), and Conjecture 1.5

Formalization of Section 3.3, Lemma 3.1 (Graham--Kolesnik sawtooth bound), Theorem 1.3 on the full
closed interval $\alpha \in [0, 1 / (2r - 1)]$, Corollary 1.4 part 3 ($r = 4$), and Conjecture 1.5
(exponent-pair ratio density) from Joshua Stucky, *Certain floor function sums over powers*
(`arXiv:2208.05589`), in Lean with standard Lean axioms.

## Main declarations

- `graham_kolesnik_sawtooth_lemma`, `graham_kolesnik_sawtooth_shifted_power`,
  `graham_kolesnik_literal_counterexample`
- `sawtoothFlat_exponent_pair_bound_pos`, `sawtoothFlat_exponent_pair_bound_zero`
- `sawtoothErr_exponent_pair_bound_pos`, `sawtoothErr_exponent_pair_bound_zero`
- `conj_proof_pos`, `conj_proof_zero`, `conj_proof_endpoint`, `conj_proof`
- `cor_conj_proof_four`
- `exponent_pair_ratio_conjecture`
- `cor_conj_proof_four_benchmark`

## Source correspondence

- `Fractional_Sums_over_Powers.tex`: `\label{lem:GK}`
  (`graham_kolesnik_sawtooth_lemma`, `graham_kolesnik_sawtooth_shifted_power`,
  `graham_kolesnik_literal_counterexample`), `\eqref{eq:GKResult}` and Section 3.3
  (`sawtoothFlat_exponent_pair_bound_pos`, `sawtoothFlat_exponent_pair_bound_zero`,
  `sawtoothErr_exponent_pair_bound_pos`, `sawtoothErr_exponent_pair_bound_zero`),
  `\label{thm:ConjProof}` (`conj_proof_pos`, `conj_proof_zero`, `conj_proof_endpoint`,
  `conj_proof`), `\label{cor:ConjProof}` item 3 (`cor_conj_proof_four`), and Conjecture 1.5
  (`exponent_pair_ratio_conjecture`).

## Formalization Notes

Lemma 3.1 informally writes `$g(n) \asymp y n^{-r}$` and
`$g \in C^1([N, 2N])$` as shorthand for Graham--Kolesnik's finite-order monomial derivative class
`CircleMethod.HasMonomialSmoothScaleOrder`: `graham_kolesnik_literal_counterexample` proves that
the literal $C^1 + g(t) \asymp y t^{-r}$ statement fails for the constant integer phase
$g(t) \equiv m$ on $[m^2, 2 m^2]$ with $y = (m^2)^{r + 1/2}$. At the closed right endpoint
$\alpha = 1 / (2r - 1)$ of Theorem 1.3, where the paper's spacing
step `\eqref{eq:ParamRange}` at $l = r$ has a logarithmic boundary loss,
`norm_floorClosedTruncSum_le_of_dual_sawtooth` (`DualSawtooth.lean`) proves the log-free
$S_f^\dagger(x; x^{1/(r+1)})$ estimate directly, so `conj_proof` holds verbatim on the full
closed interval $[0, 1 / (2r - 1)]$.
-/

public section

namespace Papers.arxiv_2208_05589

open scoped Asymptotics

section GrahamKolesnikLemma

private lemma one_le_gk_rpow_rhs {κ lam r N y : ℝ}
    (hκ0 : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hN : 1 ≤ N) (hy : 0 < y) :
    1 ≤ y ^ (κ / (κ + 1)) * N ^ ((lam - r * κ) / (κ + 1)) + N ^ (r + 1) / y := by
  have hN0 : 0 < N := by linarith
  have hκ1 : 0 < κ + 1 := by linarith
  by_cases h1 : 1 ≤ N ^ (r + 1) / y
  · linarith [show 0 ≤ y ^ (κ / (κ + 1)) * N ^ ((lam - r * κ) / (κ + 1)) by positivity]
  · push Not at h1
    have hy_gt : N ^ (r + 1) < y := (div_lt_one hy).mp h1
    have hpow : (N ^ (r + 1)) ^ (κ / (κ + 1)) ≤ y ^ (κ / (κ + 1)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hy_gt.le (by positivity)
    have hmul : (N ^ (r + 1)) ^ (κ / (κ + 1)) * N ^ ((lam - r * κ) / (κ + 1)) =
        N ^ ((κ + lam) / (κ + 1)) := by
      rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      congr 1; field_simp [hκ1.ne']; ring
    have hge1 : 1 ≤ N ^ ((κ + lam) / (κ + 1)) := Real.one_le_rpow hN (by positivity)
    have hX : 1 ≤ y ^ (κ / (κ + 1)) * N ^ ((lam - r * κ) / (κ + 1)) :=
      hge1.trans (hmul ▸ mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hN0.le _))
    linarith [div_nonneg (Real.rpow_nonneg hN0.le (r + 1)) hy.le]

/-- Graham--Kolesnik sawtooth bound: for any finite-order Graham--Kolesnik exponent pair
$(\kappa, \lambda)$ and any real $r > 0$, every phase $g$ satisfying
`CircleMethod.HasMonomialSmoothScaleOrder` of order $P$ on $[N, N']$ ($1 \le N \le N' \le 2N$)
with exponent $r + 1$ and derivative scale $r y N^{-(r + 1)}$ ($y > 0$) satisfies
$$\left|\sum_{\lfloor N \rfloor < n \le \lfloor N' \rfloor} \psi(g(n))\right| \le
C\left(y^{\kappa / (\kappa + 1)} N^{(\lambda - r\kappa) / (\kappa + 1)} +
\frac{N^{r + 1}}{y}\right).$$ -/
theorem graham_kolesnik_sawtooth_lemma
    {κ lam : ℝ} (hpair : CircleMethod.IsGKExponentPair κ lam)
    {r : ℝ} (hr : 0 < r) :
    ∃ P : ℕ, 2 ≤ P ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ (N N' y : ℝ) (g : ℝ → ℝ),
            1 ≤ N → N ≤ N' → N' ≤ 2 * N → 0 < y →
              CircleMethod.HasMonomialSmoothScaleOrder P g N (N' - N) (r + 1)
                (r * y * N ^ (-(r + 1))) ε →
                |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊, Asymptotics.periodicBernoulli 1 (g n)| ≤
                  C * (y ^ (κ / (κ + 1)) * N ^ ((lam - r * κ) / (κ + 1)) +
                    N ^ (r + 1) / y) := by
  have hκ0 : 0 ≤ κ := (CircleMethod.isGKExponentPair_iff.mp hpair).1
  have hlam0 : 0 ≤ lam := by linarith [(CircleMethod.isGKExponentPair_iff.mp hpair).2.2.1]
  obtain ⟨P, hP, ε, hε0, hε1, C₀, hC₀, hbd⟩ :=
    CircleMethod.abs_sum_Ioc_periodicBernoulli_le_rpow_of_isGKExponentPair hpair hr
  refine ⟨P, hP, ε, hε0, hε1, max C₀ 1, lt_of_lt_of_le hC₀ (le_max_left _ _),
    fun N N' y g hN hNN' hN'2 hy hg ↦ ?_⟩
  by_cases hlen : 1 ≤ N' - N
  · have hsum := hbd N (N' - N) y g hN hlen (by linarith) hy hg
    rw [add_sub_cancel] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity))
  · push Not at hlen
    have hfl_le : ⌊N'⌋₊ ≤ ⌊N⌋₊ + 1 := by
      have hlt : N' < ((⌊N⌋₊ + 2 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.lt_floor_add_one N]
      have : ⌊N'⌋₊ < ⌊N⌋₊ + 2 := (Nat.floor_lt (by linarith)).mpr hlt
      omega
    have hcard : ((Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊).card : ℝ) ≤ 1 := by
      rw [Nat.card_Ioc]; exact_mod_cast (by omega : ⌊N'⌋₊ - ⌊N⌋₊ ≤ 1)
    have habs : |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊, Asymptotics.periodicBernoulli 1 (g n)| ≤ 1 := by
      calc |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊, Asymptotics.periodicBernoulli 1 (g n)|
          ≤ ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊, |Asymptotics.periodicBernoulli 1 (g n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ Asymptotics.abs_periodicBernoulli_one_le (g n)
        _ = ((Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊).card : ℝ) * (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 := by linarith
    have hrhs1 := one_le_gk_rpow_rhs (r := r) hκ0 hlam0 hN hy
    calc |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊, Asymptotics.periodicBernoulli 1 (g n)|
        ≤ 1 := habs
      _ ≤ 1 * (y ^ (κ / (κ + 1)) * N ^ ((lam - r * κ) / (κ + 1)) + N ^ (r + 1) / y) := by
          linarith
      _ ≤ max C₀ 1 * (y ^ (κ / (κ + 1)) * N ^ ((lam - r * κ) / (κ + 1)) + N ^ (r + 1) / y) :=
          mul_le_mul_of_nonneg_right (le_max_right C₀ 1) (by linarith)

/-- Specialization of `graham_kolesnik_sawtooth_lemma` to the shifted reciprocal power phase
$g(d) = x / (d^r + \delta)$ ($r \ge 1$, $\delta \ge 0$, $x > 0$) uniformly for all
$1 \le D \le D' \le 2D$. -/
theorem graham_kolesnik_sawtooth_shifted_power
    {κ lam : ℝ} (hpair : CircleMethod.IsGKExponentPair κ lam)
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D D' x : ℝ), 1 ≤ D → D ≤ D' → D' ≤ 2 * D → 0 < x →
        |∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊,
            Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))| ≤
          C * (x ^ (κ / (κ + 1)) * D ^ ((lam - (r : ℝ) * κ) / (κ + 1)) +
            D ^ ((r : ℝ) + 1) / x) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hκ0 : 0 ≤ κ := (CircleMethod.isGKExponentPair_iff.mp hpair).1
  have hlam0 : 0 ≤ lam := by linarith [(CircleMethod.isGKExponentPair_iff.mp hpair).2.2.1]
  obtain ⟨P, _, ε, hε0, _, C₀, hC₀, hgk⟩ := graham_kolesnik_sawtooth_lemma hpair hr_pos
  obtain ⟨B₀, hB₀, hmon1⟩ :=
    CircleMethod.hasMonomialSmoothScaleOrder_div_rpow_add_const P hr_pos one_pos hδ hε0
  refine ⟨max C₀ B₀, lt_of_lt_of_le hC₀ (le_max_left _ _), fun D D' x hD hDD' hD'2 hx ↦ ?_⟩
  by_cases hDB₀ : B₀ ≤ D
  · have hscale : CircleMethod.HasMonomialSmoothScaleOrder P
        (fun t : ℝ ↦ x / (t ^ (r : ℝ) + δ)) D (D' - D) ((r : ℝ) + 1)
        ((r : ℝ) * x * D ^ (-((r : ℝ) + 1))) ε := by
      have h1 := (hmon1 D (D' - D) hDB₀ (sub_nonneg.mpr hDD') (by linarith)).const_mul hx.ne'
      have hfun : (fun t : ℝ ↦ x * (1 / (t ^ (r : ℝ) + δ))) =
          fun t : ℝ ↦ x / (t ^ (r : ℝ) + δ) := funext fun t ↦ by ring
      have hA : |x| * ((r : ℝ) * 1 * D ^ (-((r : ℝ) + 1))) =
          (r : ℝ) * x * D ^ (-((r : ℝ) + 1)) := by rw [abs_of_pos hx]; ring
      rwa [hfun, hA] at h1
    have hsum := hgk D D' x (fun t : ℝ ↦ x / (t ^ (r : ℝ) + δ)) hD hDD' hD'2 hx hscale
    have hcongr : ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊,
          Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ)) =
        ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊,
          Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ (r : ℝ) + δ)) :=
      Finset.sum_congr rfl fun d _ ↦ by rw [Real.rpow_natCast]
    rw [hcongr]
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ B₀) (by positivity))
  · push Not at hDB₀
    have hcard : ((Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊).card : ℝ) ≤ 2 * B₀ := by
      rw [Nat.card_Ioc]
      have h1 : ((⌊D'⌋₊ - ⌊D⌋₊ : ℕ) : ℝ) ≤ (⌊D'⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have h2 : (⌊D'⌋₊ : ℝ) ≤ D' := Nat.floor_le (by linarith)
      linarith
    have habs : |∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊,
          Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))| ≤ B₀ := by
      calc |∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊,
              Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))|
          ≤ ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊,
              |Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun d _ ↦ Asymptotics.abs_periodicBernoulli_one_le _
        _ = ((Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊).card : ℝ) * (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ B₀ := by linarith
    have hrhs1 := one_le_gk_rpow_rhs (r := (r : ℝ)) hκ0 hlam0 hD hx
    calc |∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊D'⌋₊,
            Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))|
        ≤ B₀ := habs
      _ ≤ B₀ * (x ^ (κ / (κ + 1)) * D ^ ((lam - (r : ℝ) * κ) / (κ + 1)) +
            D ^ ((r : ℝ) + 1) / x) :=
          le_mul_of_one_le_right (by linarith) hrhs1
      _ ≤ max C₀ B₀ * (x ^ (κ / (κ + 1)) * D ^ ((lam - (r : ℝ) * κ) / (κ + 1)) +
            D ^ ((r : ℝ) + 1) / x) :=
          mul_le_mul_of_nonneg_right (le_max_right C₀ B₀) (by linarith)

/-- Counterexample showing that requiring only $g(t) \asymp y t^{-r}$ and $g \in C^1([N, 2N])$
without monomial higher-derivative control fails for the exponent pair $(1/2, 1/2)$: for any
$r > 0$ and $C > 0$, taking a constant positive integer phase $g(t) \equiv m$ on $[m^2, 2 m^2]$
with $y = (m^2)^{r + 1 / 2}$ satisfies $y t^{-r} \le g(t) \le 2^r y t^{-r}$ and
$g \in C^1([N, 2N])$, yet the sawtooth sum has magnitude $m^2 / 2 > C \cdot 2m$ for large $m$. -/
theorem graham_kolesnik_literal_counterexample {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ (N y : ℝ) (g : ℝ → ℝ),
      1 ≤ N ∧ 0 < y ∧ ContDiffOn ℝ 1 g (Set.Icc N (2 * N)) ∧
        (∀ t ∈ Set.Icc N (2 * N), y * t ^ (-r) ≤ g t ∧ g t ≤ (2 : ℝ) ^ r * (y * t ^ (-r))) ∧
        C * (y ^ ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) *
              N ^ (((1 / 2 : ℝ) - r * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) + 1)) +
            N ^ (r + 1) / y) <
          |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, Asymptotics.periodicBernoulli 1 (g n)| := by
  let m : ℕ := ⌈4 * max C 0⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_gt : 4 * C < (m : ℝ) := by
    have h1 : 4 * C ≤ 4 * max C 0 := by linarith [le_max_left C 0]
    have h2 : 4 * max C 0 ≤ (⌈4 * max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈4 * max C 0⌉₊ : ℝ) + 1 = (m : ℝ) := by exact_mod_cast rfl
    linarith
  let N : ℝ := (m : ℝ) ^ 2
  let y : ℝ := N ^ (r + 1 / 2 : ℝ)
  let g : ℝ → ℝ := fun _ ↦ (m : ℝ)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    dsimp [N]; nlinarith
  have hN0 : 0 < N := by linarith
  have hy0 : 0 < y := Real.rpow_pos_of_pos hN0 _
  have hN_half : N ^ (1 / 2 : ℝ) = (m : ℝ) := by
    dsimp [N]
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hyNr : y * N ^ (-r) = (m : ℝ) := by
    dsimp [y]; rw [← Real.rpow_add hN0, show r + 1 / 2 + -r = 1 / 2 by ring, hN_half]
  refine ⟨N, y, g, hN1, hy0, contDiffOn_const, fun t ht ↦ ?_, ?_⟩
  · have ht0 : 0 < t := lt_of_lt_of_le hN0 ht.1
    have htr_le : t ^ (-r) ≤ N ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos hN0 ht.1 (by linarith)
    have h2N_le : (2 * N) ^ (-r) ≤ t ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
    have h2Nr : (2 : ℝ) ^ r * (y * (2 * N) ^ (-r)) = (m : ℝ) := by
      rw [Real.mul_rpow zero_le_two hN0.le, show (2 : ℝ) ^ r * (y * ((2 : ℝ) ^ (-r) * N ^ (-r))) =
          ((2 : ℝ) ^ r * (2 : ℝ) ^ (-r)) * (y * N ^ (-r)) by ring,
        ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul, hyNr]
    refine ⟨?_, ?_⟩
    · calc y * t ^ (-r) ≤ y * N ^ (-r) := mul_le_mul_of_nonneg_left htr_le hy0.le
        _ = g t := hyNr
    · calc g t = (2 : ℝ) ^ r * (y * (2 * N) ^ (-r)) := h2Nr.symm
        _ ≤ (2 : ℝ) ^ r * (y * t ^ (-r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2N_le hy0.le) (by positivity)
  · have hrhs : y ^ ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) *
          N ^ (((1 / 2 : ℝ) - r * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) + 1)) +
        N ^ (r + 1) / y = 2 * (m : ℝ) := by
      have h1 : y ^ ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) *
          N ^ (((1 / 2 : ℝ) - r * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) + 1)) = (m : ℝ) := by
        dsimp [y]; rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0,
          show (r + 1 / 2) * ((1 / 2) / ((1 / 2) + 1)) +
            ((1 / 2) - r * (1 / 2)) / ((1 / 2) + 1) = 1 / 2 by ring, hN_half]
      have h2 : N ^ (r + 1) / y = (m : ℝ) := by
        dsimp [y]; rw [← Real.rpow_sub hN0, show r + 1 - (r + 1 / 2) = 1 / 2 by ring, hN_half]
      rw [h1, h2]; ring
    have hflN : ⌊N⌋₊ = m ^ 2 := by
      have : N = ((m ^ 2 : ℕ) : ℝ) := by dsimp [N]; push_cast; rfl
      rw [this, Nat.floor_natCast]
    have hfl2N : ⌊2 * N⌋₊ = 2 * m ^ 2 := by
      have : 2 * N = ((2 * m ^ 2 : ℕ) : ℝ) := by dsimp [N]; push_cast; rfl
      rw [this, Nat.floor_natCast]
    have hpsi : ∀ n : ℕ, Asymptotics.periodicBernoulli 1 (g n) = -(1 / 2 : ℝ) := fun _ ↦ by
      dsimp [g]; rw [Asymptotics.periodicBernoulli_one_eq, Int.fract_natCast]; norm_num
    have hsum : |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, Asymptotics.periodicBernoulli 1 (g n)| =
        (m : ℝ) ^ 2 / 2 := by
      simp_rw [hpsi]
      rw [Finset.sum_const, nsmul_eq_mul, hflN, hfl2N, Nat.card_Ioc,
        show 2 * m ^ 2 - m ^ 2 = m ^ 2 by omega, Nat.cast_pow, abs_mul,
        abs_of_nonneg (sq_nonneg (m : ℝ)), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hrhs, hsum]
    nlinarith

end GrahamKolesnikLemma

section DyadicAbelHelpers

private lemma kappa_pos_of_ratio {κ lam : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hpair : CircleMethod.IsGKExponentPair κ lam) (hlam : lam = (r : ℝ) * κ) : 0 < κ := by
  have hlam_ge : 1 / 2 ≤ lam := (CircleMethod.isGKExponentPair_iff.mp hpair).2.2.1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  nlinarith

private lemma sum_Ioc_mul_eq_sub {M N : ℕ} (hMN : M ≤ N) (w a : ℕ → ℝ) :
    ∑ d ∈ Finset.Ioc M N, w d * a d =
      w N * (∑ d ∈ Finset.Ioc M N, a d) -
        ∑ m ∈ Finset.Ioo M N, (w (m + 1) - w m) * (∑ d ∈ Finset.Ioc M m, a d) := by
  induction N with
  | zero =>
    obtain rfl : M = 0 := Nat.eq_zero_of_le_zero hMN
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simp
    · have hMk : M ≤ k := Nat.le_of_lt_succ hlt
      have hIoc : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot_ioc : k + 1 ∉ Finset.Ioc M k := by simp
      rw [hIoc, Finset.sum_insert hnot_ioc, Finset.sum_insert hnot_ioc, ih hMk]
      rcases eq_or_lt_of_le hMk with rfl | hMk_lt
      · have hIoo : Finset.Ioo M (M + 1) = ∅ := by
          ext m; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
        rw [hIoo, Finset.Ioc_eq_empty_of_le le_rfl]; simp
      · have hIoo : Finset.Ioo M (k + 1) = insert k (Finset.Ioo M k) := by
          ext m; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
        have hnot_ioo : k ∉ Finset.Ioo M k := by simp
        rw [hIoo, Finset.sum_insert hnot_ioo]; ring

private lemma sum_Ioo_sub_eq {M N : ℕ} (hMN : M < N) (w : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioo M N, (w (m + 1) - w m) = w N - w (M + 1) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMN) with rfl | hlt
    · have hIoo_empty : Finset.Ioo M (M + 1) = ∅ := by
        ext m; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hIoo_empty, Finset.sum_empty, sub_self]
    · have hIoo : Finset.Ioo M (k + 1) = insert k (Finset.Ioo M k) := by
        ext m; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [hIoo, Finset.sum_insert (by simp), ih hlt]; ring

private lemma abs_sum_Ioc_mul_le_abel {M N : ℕ} (hMN : M ≤ N) {w a : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hw_nn : ∀ d ∈ Finset.Icc M N, 0 ≤ w d)
    (hw_mono : ∀ m ∈ Finset.Ioo M N, w m ≤ w (m + 1))
    (ha : ∀ m ∈ Finset.Icc M N, |∑ d ∈ Finset.Ioc M m, a d| ≤ K) :
    |∑ d ∈ Finset.Ioc M N, w d * a d| ≤ 2 * w N * K := by
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (hw_nn M (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))) hK
  · rw [sum_Ioc_mul_eq_sub hMN]
    have hwN : 0 ≤ w N := hw_nn N (Finset.mem_Icc.mpr ⟨hMN, le_rfl⟩)
    have hwM1 : 0 ≤ w (M + 1) := hw_nn (M + 1) (Finset.mem_Icc.mpr ⟨by omega, hlt⟩)
    have h1 : |w N * (∑ d ∈ Finset.Ioc M N, a d)| ≤ w N * K := by
      rw [abs_mul, abs_of_nonneg hwN]
      exact mul_le_mul_of_nonneg_left (ha N (Finset.mem_Icc.mpr ⟨hMN, le_rfl⟩)) hwN
    have h2 : |∑ m ∈ Finset.Ioo M N, (w (m + 1) - w m) * (∑ d ∈ Finset.Ioc M m, a d)| ≤
        (w N - w (M + 1)) * K := by
      calc |∑ m ∈ Finset.Ioo M N, (w (m + 1) - w m) * (∑ d ∈ Finset.Ioc M m, a d)|
          ≤ ∑ m ∈ Finset.Ioo M N, |(w (m + 1) - w m) * (∑ d ∈ Finset.Ioc M m, a d)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioo M N, (w (m + 1) - w m) * K := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hdiff : 0 ≤ w (m + 1) - w m := sub_nonneg.mpr (hw_mono m hm)
            have hm_icc : m ∈ Finset.Icc M N :=
              Finset.mem_Icc.mpr ⟨(Finset.mem_Ioo.mp hm).1.le, (Finset.mem_Ioo.mp hm).2.le⟩
            rw [abs_mul, abs_of_nonneg hdiff]
            exact mul_le_mul_of_nonneg_left (ha m hm_icc) hdiff
        _ = (∑ m ∈ Finset.Ioo M N, (w (m + 1) - w m)) * K := (Finset.sum_mul _ _ _).symm
        _ = (w N - w (M + 1)) * K := by rw [sum_Ioo_sub_eq hlt]
    have htri := abs_sub (w N * (∑ d ∈ Finset.Ioc M N, a d))
      (∑ m ∈ Finset.Ioo M N, (w (m + 1) - w m) * (∑ d ∈ Finset.Ioc M m, a d))
    nlinarith

private lemma sum_Ioc_eq_dyadic_sum {L U : ℕ} (hL : 1 ≤ L) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Ioc L U, f d =
      ∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
        ∑ d ∈ Finset.Ioc (max L (2 ^ k)) (min U (2 ^ (k + 1))), f d := by
  let S : ℕ → Finset ℕ := fun k ↦ Finset.Ioc (max L (2 ^ k)) (min U (2 ^ (k + 1)))
  have hbi : Finset.Ioc L U = (Finset.Icc (Nat.log 2 L) (Nat.log 2 U)).biUnion S := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc, S]
    constructor
    · rintro ⟨hLd, hdU⟩
      refine ⟨Nat.log 2 (d - 1),
        ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩, ?_, ?_⟩
      · have h1 := Nat.pow_log_le_self 2 (by omega : d - 1 ≠ 0)
        exact max_lt hLd (by omega)
      · have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d - 1)
        exact le_min hdU (by omega)
    · rintro ⟨k, _, hlo, hhi⟩
      exact ⟨(le_max_left _ _).trans_lt hlo, hhi.trans (min_le_left _ _)⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (Nat.log 2 L) (Nat.log 2 U) : Set ℕ) S := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun d h1 h2 ↦ ?_
    simp only [S, Finset.mem_Ioc, max_lt_iff, le_min_iff] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hp : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) hgt
      omega
  rw [hbi, Finset.sum_biUnion hdisj]

private lemma sum_Icc_two_pow_succ_rpow_pos {γ : ℝ} (hγ : 0 < γ) (kmin kmax : ℕ) :
    ∑ k ∈ Finset.Icc kmin kmax, ((2 ^ (k + 1) : ℕ) : ℝ) ^ γ ≤
      (2 ^ (2 * γ) / (2 ^ γ - 1)) * ((2 ^ kmax : ℕ) : ℝ) ^ γ := by
  let q : ℝ := 2 ^ γ
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) hγ
  have hq0 : 0 < q := by linarith
  have hsub : 0 < q - 1 := sub_pos.mpr hq1
  have hpow : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ^ γ = q ^ k := fun k ↦ by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
      mul_comm (k : ℝ) γ, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsucc : ∀ k : ℕ, ((2 ^ (k + 1) : ℕ) : ℝ) ^ γ = q * q ^ k := fun k ↦ by
    rw [hpow (k + 1), pow_succ']
  simp_rw [hsucc, ← Finset.mul_sum, hpow]
  by_cases hle : kmin ≤ kmax
  · have hsum : ∑ k ∈ Finset.Icc kmin kmax, q ^ k ≤ q ^ (kmax + 1) / (q - 1) := by
      refine ((Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
            (by have := (Finset.mem_Icc.mp hk).2; omega))
            (fun _ _ _ ↦ pow_nonneg hq0.le _)).trans_eq (geom_sum_eq hq1.ne' (kmax + 1))).trans ?_
      exact div_le_div_of_nonneg_right (by linarith) hsub.le
    calc q * ∑ k ∈ Finset.Icc kmin kmax, q ^ k
        ≤ q * (q ^ (kmax + 1) / (q - 1)) := mul_le_mul_of_nonneg_left hsum hq0.le
      _ = (q * q / (q - 1)) * q ^ kmax := by rw [pow_succ']; ring
      _ = (2 ^ (2 * γ) / (2 ^ γ - 1)) * q ^ kmax := by
          congr 2; dsimp [q]; rw [← Real.rpow_add two_pos]; congr 1; ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) hsub.le) (pow_nonneg hq0.le _)

private lemma sawtoothFlat_dyadic_step
    {κ lam : ℝ} (hpair : CircleMethod.IsGKExponentPair κ lam)
    {r : ℕ} (hr : 1 ≤ r) (hlam : lam = (r : ℝ) * κ) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x A B : ℝ), 1 ≤ x → 1 ≤ B → B ≤ A → A ≤ x →
        ∀ (L U : ℕ), L = ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ →
          U = ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ - 1 → L < U →
          |sawtoothFlat r α δ x A B| ≤
            C * (x ^ (κ / (κ + 1)) *
                (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
                  ((2 ^ (k + 1) : ℕ) : ℝ) ^ α) +
              x⁻¹ * (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
                ((2 ^ (k + 1) : ℕ) : ℝ) ^ (α + (r : ℝ) + 1))) := by
  obtain ⟨C₀, hC₀, hgk⟩ := graham_kolesnik_sawtooth_shifted_power hpair hr hδ
  refine ⟨2 * C₀, by positivity, fun x A B hx hB hBA hAx L U hL hU hLU ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hY1 : 1 ≤ (x / A) ^ (1 / (r : ℝ)) :=
    Real.one_le_rpow ((one_le_div hA0).mpr hAx) (by positivity)
  have hZ1 : 1 ≤ (x / B) ^ (1 / (r : ℝ)) :=
    Real.one_le_rpow ((one_le_div hB0).mpr (hBA.trans hAx)) (by positivity)
  have hL1 : 1 ≤ L := by rw [hL]; have := Nat.floor_pos.mpr hY1; omega
  have hceil1 : 1 ≤ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ := by exact_mod_cast hZ1.trans (Nat.le_ceil _)
  have hIoo_eq : Finset.Ioo ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ =
      Finset.Ioc L U := by
    ext d; simp only [Finset.mem_Ioo, Finset.mem_Ioc]; omega
  rw [sawtoothFlat_def, hIoo_eq, sum_Ioc_eq_dyadic_sum hL1]
  have hblock : ∀ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
      |∑ d ∈ Finset.Ioc (max L (2 ^ k)) (min U (2 ^ (k + 1))),
          (d : ℝ) ^ α * Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))| ≤
        (2 * C₀) * (x ^ (κ / (κ + 1)) * ((2 ^ (k + 1) : ℕ) : ℝ) ^ α +
          x⁻¹ * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (α + (r : ℝ) + 1)) := fun k _ ↦ by
    let M : ℕ := max L (2 ^ k)
    let N : ℕ := min U (2 ^ (k + 1))
    by_cases hMN : M ≤ N
    · have hM1 : 1 ≤ M := hL1.trans (le_max_left _ _)
      have hM_le_pow : (M : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hMN.trans (min_le_right _ _)
      have hN_le_pow : (N : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
      have hN_le_2M : N ≤ 2 * M := by
        have h1 : N ≤ 2 ^ (k + 1) := min_le_right _ _
        have h2 : 2 ^ k ≤ M := le_max_right _ _
        rw [pow_succ'] at h1; omega
      let K_blk : ℝ := C₀ * (x ^ (κ / (κ + 1)) + ((2 ^ (k + 1) : ℕ) : ℝ) ^ ((r : ℝ) + 1) / x)
      have hK_nn : 0 ≤ K_blk := by dsimp [K_blk]; positivity
      have ha_bd : ∀ m ∈ Finset.Icc M N,
          |∑ d ∈ Finset.Ioc M m,
              Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))| ≤ K_blk := fun m hm ↦ by
        have hm_icc := Finset.mem_Icc.mp hm
        have h1 := hgk (M : ℝ) (m : ℝ) x (by exact_mod_cast hM1)
          (by exact_mod_cast hm_icc.1)
          (by exact_mod_cast hm_icc.2.trans hN_le_2M) hx0
        rw [Nat.floor_natCast, Nat.floor_natCast, hlam, sub_self, zero_div, Real.rpow_zero,
          mul_one] at h1
        have hM_pow : (M : ℝ) ^ ((r : ℝ) + 1) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) ^ ((r : ℝ) + 1) :=
          Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_pow (by positivity)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
        gcongr
      have habel := abs_sum_Ioc_mul_le_abel hMN hK_nn
        (fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) α)
        (fun m _ ↦ Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m) hα)
        ha_bd
      have hNα : (N : ℝ) ^ α ≤ ((2 ^ (k + 1) : ℕ) : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_pow hα
      have hpow_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
      calc |∑ d ∈ Finset.Ioc M N,
              (d : ℝ) ^ α * Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))|
          ≤ 2 * (N : ℝ) ^ α * K_blk := habel
        _ ≤ 2 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ α * K_blk := by gcongr
        _ = (2 * C₀) * (x ^ (κ / (κ + 1)) * ((2 ^ (k + 1) : ℕ) : ℝ) ^ α +
              x⁻¹ * (((2 ^ (k + 1) : ℕ) : ℝ) ^ α *
                ((2 ^ (k + 1) : ℕ) : ℝ) ^ ((r : ℝ) + 1))) := by
            dsimp [K_blk]; rw [div_eq_mul_inv]; ring
        _ = (2 * C₀) * (x ^ (κ / (κ + 1)) * ((2 ^ (k + 1) : ℕ) : ℝ) ^ α +
              x⁻¹ * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (α + (r : ℝ) + 1)) := by
            rw [← Real.rpow_add hpow_pos, add_assoc]
    · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, abs_zero]
      positivity
  calc |∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
          ∑ d ∈ Finset.Ioc (max L (2 ^ k)) (min U (2 ^ (k + 1))),
            (d : ℝ) ^ α * Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))|
      ≤ ∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
          |∑ d ∈ Finset.Ioc (max L (2 ^ k)) (min U (2 ^ (k + 1))),
            (d : ℝ) ^ α * Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
          (2 * C₀) * (x ^ (κ / (κ + 1)) * ((2 ^ (k + 1) : ℕ) : ℝ) ^ α +
            x⁻¹ * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (α + (r : ℝ) + 1)) :=
        Finset.sum_le_sum hblock
    _ = (2 * C₀) * (x ^ (κ / (κ + 1)) *
            (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
              ((2 ^ (k + 1) : ℕ) : ℝ) ^ α) +
          x⁻¹ * (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
            ((2 ^ (k + 1) : ℕ) : ℝ) ^ (α + (r : ℝ) + 1))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma sawtoothFlat_second_term_le {r : ℕ} (hr : 1 ≤ r) {α x B : ℝ}
    (hα : 0 ≤ α) (hx : 1 ≤ x) (hB : 1 ≤ B) {U : ℕ}
    (hU_pos : 1 ≤ U) (hU_le : (U : ℝ) ≤ (x / B) ^ (1 / (r : ℝ))) :
    x⁻¹ * ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ (α + (r : ℝ) + 1) ≤
      (x / B) ^ (α / (r : ℝ)) * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hlog_le : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (x / B) ^ (1 / (r : ℝ)) :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : U ≠ 0) :
      ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (U : ℝ)).trans hU_le
  have hpow : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ (α + (r : ℝ) + 1) ≤
      ((x / B) ^ (1 / (r : ℝ))) ^ (α + (r : ℝ) + 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hlog_le (by positivity)
  calc x⁻¹ * ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ (α + (r : ℝ) + 1)
      ≤ x⁻¹ * ((x / B) ^ (1 / (r : ℝ))) ^ (α + (r : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hx0.le)
    _ = x⁻¹ * (x / B) ^ (α / (r : ℝ) + (1 + 1 / (r : ℝ))) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 2; field_simp [hr_ne]; ring
    _ = (x / B) ^ (α / (r : ℝ)) * (x⁻¹ * (x / B) ^ (1 + 1 / (r : ℝ))) := by
        rw [Real.rpow_add (by positivity)]; ring
    _ = (x / B) ^ (α / (r : ℝ)) * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) := by
        congr 1
        rw [Real.div_rpow hx0.le hB0.le, Real.rpow_add hx0, Real.rpow_one,
          mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ hx0.ne', one_mul]

end DyadicAbelHelpers

section SawtoothExponentPairBounds

/-- Exponent-pair estimate on `sawtoothFlat` when $\alpha > 0$: for any Graham--Kolesnik
exponent pair $(\kappa, \lambda)$ with $\lambda = r\kappa$ ($r \ge 1$) and $\delta \ge 0$,
$$|\mathcal{E}_\delta^\flat(x; A, B)| \le K (x / B)^{\alpha / r}
\left(x^{\kappa / (\kappa + 1)} + \frac{x^{1 / r}}{B^{1 + 1 / r}}\right)$$
uniformly for $1 \le B \le A \le x$ (with no $\log x$ factor). -/
theorem sawtoothFlat_exponent_pair_bound_pos
    {κ lam : ℝ} (hpair : CircleMethod.IsGKExponentPair κ lam)
    {r : ℕ} (hr : 1 ≤ r) (hlam : lam = (r : ℝ) * κ)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (x A B : ℝ), 1 ≤ x → 1 ≤ B → B ≤ A → A ≤ x →
        |sawtoothFlat r α δ x A B| ≤
          K * ((x / B) ^ (α / (r : ℝ)) *
            (x ^ (κ / (κ + 1)) + x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)))) := by
  obtain ⟨C, hC, hstep⟩ := sawtoothFlat_dyadic_step hpair hr hlam hα.le hδ
  have hγ2_pos : 0 < α + (r : ℝ) + 1 := by positivity
  let M₁ : ℝ := 2 ^ (2 * α) / (2 ^ α - 1)
  let M₂ : ℝ := 2 ^ (2 * (α + (r : ℝ) + 1)) / (2 ^ (α + (r : ℝ) + 1) - 1)
  have hM₁_pos : 0 < M₁ := div_pos (Real.rpow_pos_of_pos two_pos _)
    (sub_pos.mpr (Real.one_lt_rpow one_lt_two hα))
  have hM₂_pos : 0 < M₂ := div_pos (Real.rpow_pos_of_pos two_pos _)
    (sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ2_pos))
  refine ⟨C * max M₁ M₂, by positivity, fun x A B hx hB hBA hAx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  let L : ℕ := ⌊(x / A) ^ (1 / (r : ℝ))⌋₊
  let U : ℕ := ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ - 1
  by_cases hLU : L < U
  · have hZ1 : 1 ≤ (x / B) ^ (1 / (r : ℝ)) :=
      Real.one_le_rpow ((one_le_div hB0).mpr (hBA.trans hAx)) (by positivity)
    have hceil1 : 1 ≤ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ := by exact_mod_cast hZ1.trans (Nat.le_ceil _)
    have hU_pos : 1 ≤ U := by
      have hY1 : 1 ≤ (x / A) ^ (1 / (r : ℝ)) :=
        Real.one_le_rpow ((one_le_div hA0).mpr hAx) (by positivity)
      have hL1 : 1 ≤ L := by dsimp [L]; have := Nat.floor_pos.mpr hY1; omega
      omega
    have hU_le : (U : ℝ) ≤ (x / B) ^ (1 / (r : ℝ)) :=
      (Nat.lt_ceil.mp (by dsimp [U]; omega)).le
    have hlog_le : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (x / B) ^ (1 / (r : ℝ)) :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : U ≠ 0) :
        ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (U : ℝ)).trans hU_le
    have hsum1 : x ^ (κ / (κ + 1)) *
          (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U), ((2 ^ (k + 1) : ℕ) : ℝ) ^ α) ≤
        M₁ * ((x / B) ^ (α / (r : ℝ)) * x ^ (κ / (κ + 1))) := by
      have hgeo := sum_Icc_two_pow_succ_rpow_pos hα (Nat.log 2 L) (Nat.log 2 U)
      have hpow : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ α ≤ (x / B) ^ (α / (r : ℝ)) := by
        calc ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ α
            ≤ ((x / B) ^ (1 / (r : ℝ))) ^ α := Real.rpow_le_rpow (Nat.cast_nonneg _) hlog_le hα.le
          _ = (x / B) ^ (α / (r : ℝ)) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
      calc x ^ (κ / (κ + 1)) *
              (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U), ((2 ^ (k + 1) : ℕ) : ℝ) ^ α)
          ≤ x ^ (κ / (κ + 1)) * (M₁ * ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ ≤ x ^ (κ / (κ + 1)) * (M₁ * (x / B) ^ (α / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hM₁_pos.le) (by positivity)
        _ = M₁ * ((x / B) ^ (α / (r : ℝ)) * x ^ (κ / (κ + 1))) := by ring
    have hsum2 : x⁻¹ *
          (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
            ((2 ^ (k + 1) : ℕ) : ℝ) ^ (α + (r : ℝ) + 1)) ≤
        M₂ * ((x / B) ^ (α / (r : ℝ)) * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)))) := by
      have hgeo := sum_Icc_two_pow_succ_rpow_pos hγ2_pos (Nat.log 2 L) (Nat.log 2 U)
      have hsec := sawtoothFlat_second_term_le hr hα.le hx hB hU_pos hU_le
      calc x⁻¹ * (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
              ((2 ^ (k + 1) : ℕ) : ℝ) ^ (α + (r : ℝ) + 1))
          ≤ x⁻¹ * (M₂ * ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ (α + (r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hgeo (inv_nonneg.mpr hx0.le)
        _ = M₂ * (x⁻¹ * ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ (α + (r : ℝ) + 1)) := by ring
        _ ≤ M₂ * ((x / B) ^ (α / (r : ℝ)) * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsec hM₂_pos.le
    have hbase := hstep x A B hx hB hBA hAx L U rfl rfl hLU
    have hcomb : x ^ (κ / (κ + 1)) *
          (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U), ((2 ^ (k + 1) : ℕ) : ℝ) ^ α) +
        x⁻¹ * (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
          ((2 ^ (k + 1) : ℕ) : ℝ) ^ (α + (r : ℝ) + 1)) ≤
        max M₁ M₂ * ((x / B) ^ (α / (r : ℝ)) *
          (x ^ (κ / (κ + 1)) + x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)))) := by
      have h1' : M₁ * ((x / B) ^ (α / (r : ℝ)) * x ^ (κ / (κ + 1))) ≤
          max M₁ M₂ * ((x / B) ^ (α / (r : ℝ)) * x ^ (κ / (κ + 1))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2' : M₂ * ((x / B) ^ (α / (r : ℝ)) * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)))) ≤
          max M₁ M₂ * ((x / B) ^ (α / (r : ℝ)) * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    exact (hbase.trans (mul_le_mul_of_nonneg_left hcomb hC.le)).trans_eq (by ring)
  · have hemp : Finset.Ioo ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ = ∅ := by
      ext d; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      dsimp [L, U] at hLU; omega
    rw [sawtoothFlat_def, hemp, Finset.sum_empty, abs_zero]
    positivity

/-- Exponent-pair estimate on `sawtoothFlat` when $\alpha = 0$: for any Graham--Kolesnik
exponent pair $(\kappa, \lambda)$ with $\lambda = r\kappa$ ($r \ge 1$) and $\delta \ge 0$,
$$|\mathcal{E}_\delta^\flat(x; A, B)| \le K \left(x^{\kappa / (\kappa + 1)} (\log x + 1) +
\frac{x^{1 / r}}{B^{1 + 1 / r}}\right)$$
uniformly for $1 \le B \le A \le x$. -/
theorem sawtoothFlat_exponent_pair_bound_zero
    {κ lam : ℝ} (hpair : CircleMethod.IsGKExponentPair κ lam)
    {r : ℕ} (hr : 1 ≤ r) (hlam : lam = (r : ℝ) * κ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (x A B : ℝ), 1 ≤ x → 1 ≤ B → B ≤ A → A ≤ x →
        |sawtoothFlat r 0 δ x A B| ≤
          K * (x ^ (κ / (κ + 1)) * (Real.log x + 1) +
            x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) := by
  obtain ⟨C, hC, hstep⟩ := sawtoothFlat_dyadic_step hpair hr hlam le_rfl hδ
  have hγ2_pos : 0 < (0 : ℝ) + (r : ℝ) + 1 := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M₁ : ℝ := 1 / Real.log 2 + 1
  let M₂ : ℝ := 2 ^ (2 * ((0 : ℝ) + (r : ℝ) + 1)) / (2 ^ ((0 : ℝ) + (r : ℝ) + 1) - 1)
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; positivity
  have hM₂_pos : 0 < M₂ := div_pos (Real.rpow_pos_of_pos two_pos _)
    (sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ2_pos))
  refine ⟨C * max M₁ M₂, by positivity, fun x A B hx hB hBA hAx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let L : ℕ := ⌊(x / A) ^ (1 / (r : ℝ))⌋₊
  let U : ℕ := ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ - 1
  by_cases hLU : L < U
  · have hZ1 : 1 ≤ (x / B) ^ (1 / (r : ℝ)) :=
      Real.one_le_rpow ((one_le_div hB0).mpr (hBA.trans hAx)) (by positivity)
    have hceil1 : 1 ≤ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ := by exact_mod_cast hZ1.trans (Nat.le_ceil _)
    have hU_pos : 1 ≤ U := by
      have hY1 : 1 ≤ (x / A) ^ (1 / (r : ℝ)) :=
        Real.one_le_rpow ((one_le_div hA0).mpr hAx) (by positivity)
      have hL1 : 1 ≤ L := by dsimp [L]; have := Nat.floor_pos.mpr hY1; omega
      omega
    have hU_le : (U : ℝ) ≤ (x / B) ^ (1 / (r : ℝ)) :=
      (Nat.lt_ceil.mp (by dsimp [U]; omega)).le
    have hU_le_x : (U : ℝ) ≤ x := by
      have hle1 : 1 / (r : ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hr)
      calc (U : ℝ) ≤ (x / B) ^ (1 / (r : ℝ)) := hU_le
        _ ≤ x ^ (1 / (r : ℝ)) := Real.rpow_le_rpow (by positivity) (div_le_self hx0.le hB)
            (by positivity)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hle1
        _ = x := Real.rpow_one x
    have hcard_le : ((Finset.Icc (Nat.log 2 L) (Nat.log 2 U)).card : ℝ) ≤
        M₁ * (Real.log x + 1) := by
      have hpow_le : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : U ≠ 0) :
          ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (U : ℝ)).trans hU_le_x
      have hlog_pow : ((Nat.log 2 U : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
        have h1 := Real.log_le_log (by positivity) hpow_le
        rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
      have hlog_div : ((Nat.log 2 U : ℕ) : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
        rw [one_div_mul_eq_div]
        exact (le_div_iff₀ hlog2).mpr hlog_pow
      have hcard_nat : (Finset.Icc (Nat.log 2 L) (Nat.log 2 U)).card ≤ Nat.log 2 U + 1 := by
        rw [Nat.card_Icc]; omega
      have hcard_real : ((Finset.Icc (Nat.log 2 L) (Nat.log 2 U)).card : ℝ) ≤
          ((Nat.log 2 U : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
      dsimp [M₁]
      nlinarith [div_nonneg zero_le_one hlog2.le]
    have hsum1 : x ^ (κ / (κ + 1)) *
          (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U), ((2 ^ (k + 1) : ℕ) : ℝ) ^ (0 : ℝ)) ≤
        M₁ * (x ^ (κ / (κ + 1)) * (Real.log x + 1)) := by
      simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      calc x ^ (κ / (κ + 1)) * ((Finset.Icc (Nat.log 2 L) (Nat.log 2 U)).card : ℝ)
          ≤ x ^ (κ / (κ + 1)) * (M₁ * (Real.log x + 1)) :=
            mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = M₁ * (x ^ (κ / (κ + 1)) * (Real.log x + 1)) := by ring
    have hsum2 : x⁻¹ *
          (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
            ((2 ^ (k + 1) : ℕ) : ℝ) ^ ((0 : ℝ) + (r : ℝ) + 1)) ≤
        M₂ * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) := by
      have hgeo := sum_Icc_two_pow_succ_rpow_pos hγ2_pos (Nat.log 2 L) (Nat.log 2 U)
      have hsec := sawtoothFlat_second_term_le hr le_rfl hx hB hU_pos hU_le
      rw [zero_div, Real.rpow_zero, one_mul] at hsec
      calc x⁻¹ * (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
              ((2 ^ (k + 1) : ℕ) : ℝ) ^ ((0 : ℝ) + (r : ℝ) + 1))
          ≤ x⁻¹ * (M₂ * ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ ((0 : ℝ) + (r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hgeo (inv_nonneg.mpr hx0.le)
        _ = M₂ * (x⁻¹ * ((2 ^ Nat.log 2 U : ℕ) : ℝ) ^ ((0 : ℝ) + (r : ℝ) + 1)) := by ring
        _ ≤ M₂ * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hsec hM₂_pos.le
    have hbase := hstep x A B hx hB hBA hAx L U rfl rfl hLU
    have hcomb : x ^ (κ / (κ + 1)) *
          (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U), ((2 ^ (k + 1) : ℕ) : ℝ) ^ (0 : ℝ)) +
        x⁻¹ * (∑ k ∈ Finset.Icc (Nat.log 2 L) (Nat.log 2 U),
          ((2 ^ (k + 1) : ℕ) : ℝ) ^ ((0 : ℝ) + (r : ℝ) + 1)) ≤
        max M₁ M₂ * (x ^ (κ / (κ + 1)) * (Real.log x + 1) +
          x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) := by
      have h1' : M₁ * (x ^ (κ / (κ + 1)) * (Real.log x + 1)) ≤
          max M₁ M₂ * (x ^ (κ / (κ + 1)) * (Real.log x + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2' : M₂ * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) ≤
          max M₁ M₂ * (x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    exact (hbase.trans (mul_le_mul_of_nonneg_left hcomb hC.le)).trans_eq (by ring)
  · have hemp : Finset.Ioo ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ = ∅ := by
      ext d; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      dsimp [L, U] at hLU; omega
    rw [sawtoothFlat_def, hemp, Finset.sum_empty, abs_zero]
    positivity

/-- Exponent-pair bound on the combined sawtooth error `sawtoothErr` when $\alpha > 0$, combining
`sawtoothFlat_exponent_pair_bound_pos` ($\delta = 0, 1$) with `norm_sawtoothSharp_le`. -/
theorem sawtoothErr_exponent_pair_bound_pos
    {κ lam : ℝ} (hpair : CircleMethod.IsGKExponentPair κ lam)
    {r : ℕ} (hr : 1 ≤ r) (hlam : lam = (r : ℝ) * κ)
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
        ∀ (x A B : ℝ), 1 ≤ x → 1 ≤ B → B ≤ A → A ≤ x →
          sawtoothErr r h α x A B ≤
            K * ((x / B) ^ (α / (r : ℝ)) *
                (x ^ (κ / (κ + 1)) + x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) +
              (x / A) ^ ((1 + α) / (r : ℝ))) := by
  obtain ⟨K₀, hK₀, hbd0⟩ := sawtoothFlat_exponent_pair_bound_pos hpair hr hlam hα le_rfl
  obtain ⟨K₁, hK₁, hbd1⟩ := sawtoothFlat_exponent_pair_bound_pos hpair hr hlam hα zero_le_one
  refine ⟨K₀ + K₁ + C, by linarith, fun h hh x A B hx hB hBA hAx ↦ ?_⟩
  rw [sawtoothErr_def]
  have hf0 := hbd0 x A B hx hB hBA hAx
  have hf1 := hbd1 x A B hx hB hBA hAx
  have hs0 := norm_sawtoothSharp_le hr hα.le hC h hh 0 hx (hB.trans hBA) hAx
  have hs1 := norm_sawtoothSharp_le hr hα.le hC h hh 1 hx (hB.trans hBA) hAx
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have hflat_nn : 0 ≤ (x / B) ^ (α / (r : ℝ)) *
      (x ^ (κ / (κ + 1)) + x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) := by positivity
  have hsharp_nn : 0 ≤ (x / A) ^ ((1 + α) / (r : ℝ)) := by positivity
  nlinarith

/-- Exponent-pair bound on the combined sawtooth error `sawtoothErr` when $\alpha = 0$, combining
`sawtoothFlat_exponent_pair_bound_zero` ($\delta = 0, 1$) with `norm_sawtoothSharp_le`. -/
theorem sawtoothErr_exponent_pair_bound_zero
    {κ lam : ℝ} (hpair : CircleMethod.IsGKExponentPair κ lam)
    {r : ℕ} (hr : 1 ≤ r) (hlam : lam = (r : ℝ) * κ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ (0 : ℝ)) →
        ∀ (x A B : ℝ), 1 ≤ x → 1 ≤ B → B ≤ A → A ≤ x →
          sawtoothErr r h 0 x A B ≤
            K * (x ^ (κ / (κ + 1)) * (Real.log x + 1) +
              x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)) +
              (x / A) ^ (1 / (r : ℝ))) := by
  obtain ⟨K₀, hK₀, hbd0⟩ := sawtoothFlat_exponent_pair_bound_zero hpair hr hlam le_rfl
  obtain ⟨K₁, hK₁, hbd1⟩ := sawtoothFlat_exponent_pair_bound_zero hpair hr hlam zero_le_one
  refine ⟨K₀ + K₁ + C, by linarith, fun h hh x A B hx hB hBA hAx ↦ ?_⟩
  rw [sawtoothErr_def]
  have hf0 := hbd0 x A B hx hB hBA hAx
  have hf1 := hbd1 x A B hx hB hBA hAx
  have hs0 := norm_sawtoothSharp_le hr le_rfl hC h hh 0 hx (hB.trans hBA) hAx
  have hs1 := norm_sawtoothSharp_le hr le_rfl hC h hh 1 hx (hB.trans hBA) hAx
  rw [add_zero] at hs0 hs1
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hflat_nn : 0 ≤ x ^ (κ / (κ + 1)) * (Real.log x + 1) +
      x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)) := by positivity
  have hsharp_nn : 0 ≤ (x / A) ^ (1 / (r : ℝ)) := by positivity
  nlinarith

end SawtoothExponentPairBounds

section TheoremConjProof

private lemma parameter_choice_props {r : ℕ} (hr : 2 ≤ r) {C_r x : ℝ}
    (hCr_pos : 0 < C_r) (hCr_le1 : C_r ≤ 1)
    (hx_exp : Real.exp 1 ≤ x) (hx_Cr : (1 / C_r) ^ ((r : ℝ) + 1) ≤ x) :
    let A : ℝ := x ^ (1 / 2 : ℝ)
    let B : ℝ := C_r * x ^ (1 / ((r : ℝ) + 1))
    1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ B ∧ B ≤ A ∧ A ≤ x ∧
      x / A = x ^ (1 / 2 : ℝ) ∧
      x / B = (1 / C_r) * x ^ ((r : ℝ) / ((r : ℝ) + 1)) ∧
      (A ^ 2 / x) * (x / A) ^ ((1 + (0 : ℝ)) / (r : ℝ)) = x ^ (1 / (2 * (r : ℝ))) := by
  intro A B
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx_exp
  have hx0 : 0 < x := by linarith
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : 0 < (r : ℝ) + 1 := by linarith
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx_exp
    rwa [Real.log_exp] at this
  have hB1 : 1 ≤ B := by
    have hpow := Real.rpow_le_rpow (by positivity) hx_Cr (by positivity : 0 ≤ 1 / ((r : ℝ) + 1))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr1_pos.ne', Real.rpow_one] at hpow
    calc (1 : ℝ) = C_r * (1 / C_r) := by field_simp [hCr_pos.ne']
      _ ≤ C_r * x ^ (1 / ((r : ℝ) + 1)) := mul_le_mul_of_nonneg_left hpow hCr_pos.le
  have hBA : B ≤ A := by
    have hexp : 1 / ((r : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by linarith)
    calc B ≤ 1 * x ^ (1 / ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hCr_le1 (by positivity)
      _ ≤ x ^ (1 / 2 : ℝ) := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hx1 hexp
  have hAx : A ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
  have hxA : x / A = x ^ (1 / 2 : ℝ) := by
    dsimp [A]; rw [div_eq_iff (Real.rpow_pos_of_pos hx0 _).ne', ← Real.rpow_add hx0]; norm_num
  have hxB : x / B = (1 / C_r) * x ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
    have hB0 : 0 < B := by linarith
    rw [div_eq_iff hB0.ne']; dsimp [B]
    calc x = (C_r * (1 / C_r)) * x ^ ((r : ℝ) / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1)) := by
          rw [mul_one_div_cancel hCr_pos.ne', one_mul, ← add_div, div_self hr1_pos.ne',
            Real.rpow_one]
      _ = (1 / C_r) * x ^ ((r : ℝ) / ((r : ℝ) + 1)) * (C_r * x ^ (1 / ((r : ℝ) + 1))) := by
          rw [Real.rpow_add hx0]; ring
  have hA2 : A ^ 2 / x = 1 := by
    dsimp [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, div_self hx0.ne']
  refine ⟨hx1, hlogx, hB1, hBA, hAx, hxA, hxB, ?_⟩
  rw [hA2, one_mul, hxA, ← Real.rpow_mul hx0.le]; congr 1; ring

private lemma rpow_cancel_second_sawtooth {r : ℕ} (hr : 1 ≤ r) {C_r x : ℝ}
    (hCr_pos : 0 < C_r) (hx0 : 0 < x) :
    x ^ (1 / (r : ℝ)) / (C_r * x ^ (1 / ((r : ℝ) + 1))) ^ (1 + 1 / (r : ℝ)) =
      C_r ^ (-(1 + 1 / (r : ℝ))) := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hxp_ne : x ^ (1 / (r : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have hCp_ne : C_r ^ (1 + 1 / (r : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hCr_pos _).ne'
  rw [Real.mul_rpow hCr_pos.le (by positivity), ← Real.rpow_mul hx0.le,
    show 1 / ((r : ℝ) + 1) * (1 + 1 / (r : ℝ)) = 1 / (r : ℝ) by field_simp [hr_ne, hr1_ne],
    Real.rpow_neg hCr_pos.le]
  field_simp [hxp_ne, hCp_ne]

private lemma spacing_exp_le_conjecture {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα : α ≤ 1 / (2 * (r : ℝ) - 1)) :
    α / ((r : ℝ) + 1) + (r : ℝ) / (((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) ≤
      (1 + α) / (2 * (r : ℝ)) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2r1 : 0 < 2 * (r : ℝ) - 1 := by linarith
  have hα_mul : α * (2 * (r : ℝ) - 1) ≤ 1 := (le_div_iff₀ h2r1).mp hα
  have hden1 : 0 < ((r : ℝ) + 1) * (2 * (r : ℝ) - 1) := by positivity
  have hden2 : 0 < 2 * (r : ℝ) := by linarith
  have heq : α / ((r : ℝ) + 1) + (r : ℝ) / (((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) =
      (α * (2 * (r : ℝ) - 1) + (r : ℝ)) / (((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) := by
    rw [show α / ((r : ℝ) + 1) = (α * (2 * (r : ℝ) - 1)) / (((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) from
      (mul_div_mul_right α ((r : ℝ) + 1) h2r1.ne').symm, ← add_div]
  rw [heq, div_le_div_iff₀ hden1 hden2]
  nlinarith

private lemma conj_proof_four_terms_step {r : ℕ} (hr : 2 ≤ r) {α C : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 1 / (2 * (r : ℝ) - 1)) (hC : 0 ≤ C) :
    ∃ C_r : ℝ, 0 < C_r ∧ C_r ≤ 1 ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
          ∀ x : ℝ, Real.exp 1 ≤ x → (1 / C_r) ^ ((r : ℝ) + 1) ≤ x →
            ‖floorSum (powerSupported r h) x -
                floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
              K * (x ^ ((1 + α) / (2 * (r : ℝ))) +
                sawtoothErr r h α x (x ^ (1 / 2 : ℝ)) (C_r * x ^ (1 / ((r : ℝ) + 1)))) := by
  have hr1 : 1 ≤ r := by omega
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  obtain ⟨C_r, hCr_pos, hCr_le1, hfour⟩ := norm_floorSum_sub_main_four_terms hr1
  have hα_range : α < ((r + 1 - r : ℕ) : ℝ) / ((2 * r - 1 : ℕ) : ℝ) := by
    have h1 : ((r + 1 - r : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : r + 1 - r = 1)
    have h2 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
    rwa [h1, h2]
  obtain ⟨K₀, hK₀, hbd₀⟩ := hfour r hr1 le_rfl α C hα0 hα_range hC
  let M_sp : ℝ := (1 / C_r) ^ (α / (r : ℝ)) * C_r ^ ((1 : ℝ) / ((r : ℝ) * (2 * (r : ℝ) - 1)))
  have hMsp_nn : 0 ≤ M_sp := by dsimp [M_sp]; positivity
  refine ⟨C_r, hCr_pos, hCr_le1, K₀ * (1 + M_sp), by positivity,
    fun h hh x hx_exp hx_Cr ↦ ?_⟩
  obtain ⟨hx1, _, hB1, hBA, _, hxA, hxB, _⟩ :=
    parameter_choice_props hr hCr_pos hCr_le1 hx_exp hx_Cr
  have hx0 : 0 < x := by linarith
  let A : ℝ := x ^ (1 / 2 : ℝ)
  let B : ℝ := C_r * x ^ (1 / ((r : ℝ) + 1))
  have hBC : B ≤ C_r * x ^ (((r + 1 - r : ℕ) : ℝ) / ((2 * r + 1 - r : ℕ) : ℝ)) := by
    have h1 : ((r + 1 - r : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : r + 1 - r = 1)
    have h2 : ((2 * r + 1 - r : ℕ) : ℝ) = (r : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : r ≤ 2 * r + 1)]; push_cast; ring
    rw [h1, h2]
  have hmain := hbd₀ h hh x A B hx1 hB1 hBA le_rfl hBC
  have hA2 : A ^ 2 / x = 1 := by
    dsimp [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, div_self hx0.ne']
  have hterm1 : (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) = x ^ ((1 + α) / (2 * (r : ℝ))) := by
    rw [hA2, one_mul, hxA, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hterm2_eq : (x / B) ^ (α / (r : ℝ)) *
        x ^ (((r - 1 : ℕ) : ℝ) / ((r * (2 * r - 1) : ℕ) : ℝ)) *
        B ^ (((r + 1 - r : ℕ) : ℝ) / ((r * (2 * r - 1) : ℕ) : ℝ)) =
      M_sp * x ^ (α / ((r : ℝ) + 1) + (r : ℝ) / (((r : ℝ) + 1) * (2 * (r : ℝ) - 1))) := by
    have hc1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    have hc2 : ((r + 1 - r : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : r + 1 - r = 1)
    have hc3 : ((r * (2 * r - 1) : ℕ) : ℝ) = (r : ℝ) * (2 * (r : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
    rw [hc1, hc2, hc3, hxB, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hx0.le]
    dsimp [B, M_sp]
    rw [Real.mul_rpow hCr_pos.le (by positivity), ← Real.rpow_mul hx0.le]
    have hrearr : (1 / C_r) ^ (α / (r : ℝ)) *
          x ^ ((r : ℝ) / ((r : ℝ) + 1) * (α / (r : ℝ))) *
          x ^ (((r : ℝ) - 1) / ((r : ℝ) * (2 * (r : ℝ) - 1))) *
          (C_r ^ (1 / ((r : ℝ) * (2 * (r : ℝ) - 1))) *
            x ^ (1 / ((r : ℝ) + 1) * (1 / ((r : ℝ) * (2 * (r : ℝ) - 1))))) =
        ((1 / C_r) ^ (α / (r : ℝ)) * C_r ^ (1 / ((r : ℝ) * (2 * (r : ℝ) - 1)))) *
          (x ^ ((r : ℝ) / ((r : ℝ) + 1) * (α / (r : ℝ))) *
            x ^ (((r : ℝ) - 1) / ((r : ℝ) * (2 * (r : ℝ) - 1))) *
            x ^ (1 / ((r : ℝ) + 1) * (1 / ((r : ℝ) * (2 * (r : ℝ) - 1))))) := by ring
    rw [hrearr, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 2
    field_simp [hr_ne, show (r : ℝ) + 1 ≠ 0 by linarith, h2r1_pos.ne']
    ring
  have hterm2_le : (x / B) ^ (α / (r : ℝ)) *
        x ^ (((r - 1 : ℕ) : ℝ) / ((r * (2 * r - 1) : ℕ) : ℝ)) *
        B ^ (((r + 1 - r : ℕ) : ℝ) / ((r * (2 * r - 1) : ℕ) : ℝ)) ≤
      M_sp * x ^ ((1 + α) / (2 * (r : ℝ))) := by
    rw [hterm2_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (spacing_exp_le_conjecture hr hα.le)) hMsp_nn
  have hsaw_nn := sawtoothErr_nonneg r h α x A B
  calc ‖floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ)‖
      ≤ K₀ * (x ^ ((1 + α) / (2 * (r : ℝ))) + M_sp * x ^ ((1 + α) / (2 * (r : ℝ))) +
          sawtoothErr r h α x A B) := by
        rw [hterm1] at hmain
        exact hmain.trans (mul_le_mul_of_nonneg_left (by linarith) hK₀.le)
    _ ≤ K₀ * ((1 + M_sp) * (x ^ ((1 + α) / (2 * (r : ℝ))) + sawtoothErr r h α x A B)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hK₀.le
    _ = K₀ * (1 + M_sp) * (x ^ ((1 + α) / (2 * (r : ℝ))) + sawtoothErr r h α x A B) := by ring

private lemma sawtoothFlat_factor_pos_le {r : ℕ} (hr1 : 1 ≤ r) {α κ C_r x : ℝ}
    (hCr_pos : 0 < C_r) (hx1 : 1 ≤ x) (hκ_pos : 0 < κ) :
    let B : ℝ := C_r * x ^ (1 / ((r : ℝ) + 1))
    (x / B) ^ (α / (r : ℝ)) * (x ^ (κ / (κ + 1)) + x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) ≤
      ((1 / C_r) ^ (α / (r : ℝ)) * (1 + C_r ^ (-(1 + 1 / (r : ℝ))))) *
        x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) := by
  intro B
  have hx0 : 0 < x := by linarith
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hr1_pos : 0 < (r : ℝ) + 1 := by positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hxB : x / B = (1 / C_r) * x ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
    rw [div_eq_iff hB0.ne']; dsimp [B]
    calc x = (C_r * (1 / C_r)) * x ^ ((r : ℝ) / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1)) := by
          rw [mul_one_div_cancel hCr_pos.ne', one_mul, ← add_div, div_self hr1_pos.ne',
            Real.rpow_one]
      _ = (1 / C_r) * x ^ ((r : ℝ) / ((r : ℝ) + 1)) * (C_r * x ^ (1 / ((r : ℝ) + 1))) := by
          rw [Real.rpow_add hx0]; ring
  have hxB_pow : (x / B) ^ (α / (r : ℝ)) =
      (1 / C_r) ^ (α / (r : ℝ)) * x ^ (α / ((r : ℝ) + 1)) := by
    rw [hxB, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
    congr 2; field_simp [hr_ne]
  have hsec := rpow_cancel_second_sawtooth hr1 hCr_pos hx0
  have h1_le_xκ : 1 ≤ x ^ (κ / (κ + 1)) := Real.one_le_rpow hx1 (by positivity)
  rw [hxB_pow,
    show x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)) = C_r ^ (-(1 + 1 / (r : ℝ))) from hsec,
    Real.rpow_add hx0]
  have hC_nn : 0 ≤ C_r ^ (-(1 + 1 / (r : ℝ))) := by positivity
  have hsum_le : x ^ (κ / (κ + 1)) + C_r ^ (-(1 + 1 / (r : ℝ))) ≤
      (1 + C_r ^ (-(1 + 1 / (r : ℝ)))) * x ^ (κ / (κ + 1)) := by
    linarith [le_mul_of_one_le_right hC_nn h1_le_xκ]
  calc (1 / C_r) ^ (α / (r : ℝ)) * x ^ (α / ((r : ℝ) + 1)) *
          (x ^ (κ / (κ + 1)) + C_r ^ (-(1 + 1 / (r : ℝ))))
      ≤ (1 / C_r) ^ (α / (r : ℝ)) * x ^ (α / ((r : ℝ) + 1)) *
          ((1 + C_r ^ (-(1 + 1 / (r : ℝ)))) * x ^ (κ / (κ + 1))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((1 / C_r) ^ (α / (r : ℝ)) * (1 + C_r ^ (-(1 + 1 / (r : ℝ))))) *
          (x ^ (α / ((r : ℝ) + 1)) * x ^ (κ / (κ + 1))) := by ring

private lemma isBigO_of_conj_threshold {r : ℕ} (hr : 2 ≤ r) {C_r K_tot : ℝ}
    (hCr_pos : 0 < C_r) (hCr_le1 : C_r ≤ 1) {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hbd : ∀ x : ℝ, Real.exp 1 ≤ x → (1 / C_r) ^ ((r : ℝ) + 1) ≤ x →
      1 ≤ x → 1 ≤ Real.log x → 1 ≤ C_r * x ^ (1 / ((r : ℝ) + 1)) →
      C_r * x ^ (1 / ((r : ℝ) + 1)) ≤ x ^ (1 / 2 : ℝ) → x ^ (1 / 2 : ℝ) ≤ x →
      x / x ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) →
      x / (C_r * x ^ (1 / ((r : ℝ) + 1))) = (1 / C_r) * x ^ ((r : ℝ) / ((r : ℝ) + 1)) →
      0 ≤ g x ∧ ‖f x‖ ≤ K_tot * g x) :
    f =O[Filter.atTop] g := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨K_tot, Filter.eventually_atTop.mpr
    ⟨max (Real.exp 1) ((1 / C_r) ^ ((r : ℝ) + 1)), fun x hx ↦ ?_⟩⟩
  have hx_exp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx_Cr : (1 / C_r) ^ ((r : ℝ) + 1) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hx1, hlogx, hB1, hBA, hAx, hxA, hxB, _⟩ :=
    parameter_choice_props hr hCr_pos hCr_le1 hx_exp hx_Cr
  obtain ⟨hg_nn, hfx⟩ := hbd x hx_exp hx_Cr hx1 hlogx hB1 hBA hAx hxA hxB
  rwa [Real.norm_of_nonneg hg_nn]

private lemma mul_add_le_add_one_mul {M X Y : ℝ} (hM : 0 ≤ M) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    M * X + Y ≤ (M + 1) * (X + Y) := by
  have h1 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : M ≤ M + 1) hX
  have h2 := le_mul_of_one_le_left hY (by linarith : 1 ≤ M + 1)
  linarith

/-- Positive-exponent asymptotic bound for $0 < \alpha < 1 / (2r - 1)$: for $r \ge 2$ and a
Graham--Kolesnik exponent pair $(\kappa, \lambda)$ with $\lambda = r\kappa$, if
$h(d) = O(d^\alpha)$ then
$$S_f(x) = C_f x + O\left(x^{\frac{\alpha}{r + 1} + \frac{\kappa}{\kappa + 1}} +
x^{\frac{1 + \alpha}{2r}}\right)$$
with no $\log x$ factor. -/
theorem conj_proof_pos {r : ℕ} (hr : 2 ≤ r) {κ lam : ℝ}
    (hpair : CircleMethod.IsGKExponentPair κ lam) (hlam : lam = (r : ℝ) * κ)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / (2 * (r : ℝ) - 1))
    (h : ℕ → ℂ) (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α)) :
    (fun x : ℝ ↦
      floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
      =O[Filter.atTop]
        (fun x : ℝ ↦
          x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ ((1 + α) / (2 * (r : ℝ)))) := by
  have hr1 : 1 ≤ r := by omega
  have hκ_pos : 0 < κ := kappa_pos_of_ratio hr1 hpair hlam
  obtain ⟨C, hC, hbd⟩ := isBigO_rpow_iff_exists_bound.mp hh
  obtain ⟨C_r, hCr_pos, hCr_le1, K₁, hK₁, hfour⟩ := conj_proof_four_terms_step hr hα0.le hα hC
  obtain ⟨K₂, hK₂, hsaw⟩ := sawtoothErr_exponent_pair_bound_pos hpair hr1 hlam hα0 hC
  let M_flat : ℝ := (1 / C_r) ^ (α / (r : ℝ)) * (1 + C_r ^ (-(1 + 1 / (r : ℝ))))
  let K_tot : ℝ := K₁ * (1 + K₂ * (M_flat + 1))
  refine isBigO_of_conj_threshold hr hCr_pos hCr_le1 (K_tot := K_tot)
    fun x hx_exp hx_Cr hx1 _ hB1 hBA hAx hxA _ ↦ ?_
  have hx0 : 0 < x := by linarith
  have hMflat_nn : 0 ≤ M_flat := by dsimp [M_flat]; positivity
  have hE1_nn : 0 ≤ x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) := by positivity
  have hE2_nn : 0 ≤ x ^ ((1 + α) / (2 * (r : ℝ))) := by positivity
  refine ⟨add_nonneg hE1_nn hE2_nn, ?_⟩
  let A : ℝ := x ^ (1 / 2 : ℝ)
  let B : ℝ := C_r * x ^ (1 / ((r : ℝ) + 1))
  have hsaw_x := hsaw h hbd x A B hx1 hB1 hBA hAx
  have hxA_pow : (x / A) ^ ((1 + α) / (r : ℝ)) = x ^ ((1 + α) / (2 * (r : ℝ))) := by
    rw [hxA, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hflat_le := sawtoothFlat_factor_pos_le (α := α) hr1 hCr_pos hx1 hκ_pos
  have hstep := hfour h hbd x hx_exp hx_Cr
  have hsw2 : sawtoothErr r h α x A B ≤
      K₂ * (M_flat + 1) *
        (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ ((1 + α) / (2 * (r : ℝ)))) :=
    (hsaw_x.trans (mul_le_mul_of_nonneg_left
      ((add_le_add hflat_le (le_of_eq hxA_pow)).trans
        (mul_add_le_add_one_mul hMflat_nn hE1_nn hE2_nn)) hK₂.le)).trans_eq (by ring)
  have hsum_le : x ^ ((1 + α) / (2 * (r : ℝ))) + sawtoothErr r h α x A B ≤
      (1 + K₂ * (M_flat + 1)) *
        (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ ((1 + α) / (2 * (r : ℝ)))) := by linarith
  exact (hstep.trans (mul_le_mul_of_nonneg_left hsum_le hK₁.le)).trans_eq (by dsimp [K_tot]; ring)

/-- Zero-exponent asymptotic bound for $\alpha = 0$: for $r \ge 2$ and a Graham--Kolesnik
exponent pair $(\kappa, \lambda)$ with $\lambda = r\kappa$, if $h(d) = O(1)$ then
$$S_f(x) = C_f x + O\left(x^{\frac{\kappa}{\kappa + 1}} \log x + x^{\frac{1}{2r}}\right).$$ -/
theorem conj_proof_zero {r : ℕ} (hr : 2 ≤ r) {κ lam : ℝ}
    (hpair : CircleMethod.IsGKExponentPair κ lam) (hlam : lam = (r : ℝ) * κ)
    (h : ℕ → ℂ) (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (0 : ℝ))) :
    (fun x : ℝ ↦
      floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
      =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ (κ / (κ + 1)) * Real.log x + x ^ (1 / (2 * (r : ℝ)))) := by
  have hr1 : 1 ≤ r := by omega
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hκ_pos : 0 < κ := kappa_pos_of_ratio hr1 hpair hlam
  obtain ⟨C, hC, hbd⟩ := isBigO_rpow_iff_exists_bound.mp hh
  have hα0_lt : (0 : ℝ) < 1 / (2 * (r : ℝ) - 1) := div_pos zero_lt_one (by linarith)
  obtain ⟨C_r, hCr_pos, hCr_le1, K₁, hK₁, hfour⟩ := conj_proof_four_terms_step hr le_rfl hα0_lt hC
  obtain ⟨K₂, hK₂, hsaw⟩ := sawtoothErr_exponent_pair_bound_zero hpair hr1 hlam hC
  let M_flat : ℝ := 2 + C_r ^ (-(1 + 1 / (r : ℝ)))
  let K_tot : ℝ := K₁ * (1 + K₂ * (M_flat + 1))
  refine isBigO_of_conj_threshold hr hCr_pos hCr_le1 (K_tot := K_tot)
    fun x hx_exp hx_Cr hx1 hlogx hB1 hBA hAx hxA _ ↦ ?_
  have hx0 : 0 < x := by linarith
  have hMflat_nn : 0 ≤ M_flat := by dsimp [M_flat]; positivity
  have hE1_nn : 0 ≤ x ^ (κ / (κ + 1)) * Real.log x := by positivity
  have hE2_nn : 0 ≤ x ^ (1 / (2 * (r : ℝ))) := by positivity
  refine ⟨add_nonneg hE1_nn hE2_nn, ?_⟩
  let A : ℝ := x ^ (1 / 2 : ℝ)
  let B : ℝ := C_r * x ^ (1 / ((r : ℝ) + 1))
  have hsaw_x := hsaw h hbd x A B hx1 hB1 hBA hAx
  have hxA_pow : (x / A) ^ (1 / (r : ℝ)) = x ^ (1 / (2 * (r : ℝ))) := by
    rw [hxA, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hsec := rpow_cancel_second_sawtooth hr1 hCr_pos hx0
  have h1_le_E1 : 1 ≤ x ^ (κ / (κ + 1)) * Real.log x :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by positivity)) hlogx
  have hflat_le : x ^ (κ / (κ + 1)) * (Real.log x + 1) +
        x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ)) ≤
      M_flat * (x ^ (κ / (κ + 1)) * Real.log x) := by
    rw [hsec]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : Real.log x + 1 ≤ 2 * Real.log x)
      (Real.rpow_nonneg hx0.le (κ / (κ + 1)))
    have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ C_r ^ (-(1 + 1 / (r : ℝ)))) h1_le_E1
    dsimp [M_flat]; linarith
  have hstep := hfour h hbd x hx_exp hx_Cr
  rw [add_zero] at hstep
  have hsw2 : sawtoothErr r h 0 x A B ≤
      K₂ * (M_flat + 1) * (x ^ (κ / (κ + 1)) * Real.log x + x ^ (1 / (2 * (r : ℝ)))) :=
    (hsaw_x.trans (mul_le_mul_of_nonneg_left
      ((add_le_add hflat_le (le_of_eq hxA_pow)).trans
        (mul_add_le_add_one_mul hMflat_nn hE1_nn hE2_nn)) hK₂.le)).trans_eq (by ring)
  have hsum_le : x ^ (1 / (2 * (r : ℝ))) + sawtoothErr r h 0 x A B ≤
      (1 + K₂ * (M_flat + 1)) * (x ^ (κ / (κ + 1)) * Real.log x + x ^ (1 / (2 * (r : ℝ)))) := by
    linarith
  exact (hstep.trans (mul_le_mul_of_nonneg_left hsum_le hK₁.le)).trans_eq (by dsimp [K_tot]; ring)

private lemma norm_sub_four_terms_le (a b c d e : ℂ) :
    ‖a - e‖ ≤ ‖a - (b + c + d)‖ + ‖b‖ + ‖c‖ + ‖d - e‖ := by
  have hid : a - e = (a - (b + c + d)) + b + c + (d - e) := by ring
  rw [hid]
  have h1 := norm_add_le ((a - (b + c + d)) + b + c) (d - e)
  have h2 := norm_add_le ((a - (b + c + d)) + b) c
  have h3 := norm_add_le (a - (b + c + d)) b
  linarith

/-- Right-endpoint log-free asymptotic bound at $\alpha = 1 / (2r - 1)$: for $r \ge 2$ and any
Graham--Kolesnik exponent pair $(\kappa, \lambda)$ with $\lambda = r\kappa$, if
$h(d) = O(d^{1 / (2r - 1)})$ then
$$S_f(x) = C_f x + O\left(x^{\frac{1}{(r + 1)(2r - 1)} + \frac{\kappa}{\kappa + 1}} +
x^{\frac{1}{2r - 1}}\right),$$
proved without any logarithmic loss via `norm_floorClosedTruncSum_le_of_dual_sawtooth`. -/
theorem conj_proof_endpoint {r : ℕ} (hr : 2 ≤ r) {κ lam : ℝ}
    (hpair : CircleMethod.IsGKExponentPair κ lam) (hlam : lam = (r : ℝ) * κ)
    (h : ℕ → ℂ)
    (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (1 / (2 * (r : ℝ) - 1)))) :
    (fun x : ℝ ↦
      floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
      =O[Filter.atTop]
        (fun x : ℝ ↦
          x ^ ((1 / (2 * (r : ℝ) - 1)) / ((r : ℝ) + 1) + κ / (κ + 1)) +
            x ^ (1 / (2 * (r : ℝ) - 1))) := by
  have hr1 : 1 ≤ r := by omega
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  let α : ℝ := 1 / (2 * (r : ℝ) - 1)
  have hα_pos : 0 < α := div_pos zero_lt_one h2r1_pos
  have hα_lt_2r : α < 2 * (r : ℝ) - 1 :=
    ((div_lt_one h2r1_pos).mpr (by linarith)).trans (by linarith)
  have hκ_pos : 0 < κ := kappa_pos_of_ratio hr1 hpair hlam
  obtain ⟨C, hC, hbd⟩ := isBigO_rpow_iff_exists_bound.mp hh
  obtain ⟨X₀, hX₀, K_dual, hKdual, hdual⟩ :=
    norm_floorClosedTruncSum_le_of_dual_sawtooth hr hpair hlam hC
  obtain ⟨K_fl, hKfl, hfl⟩ := norm_floorFlatSum_le hr1 hα_lt_2r hC
  obtain ⟨K_sh, hKsh, hsh⟩ := norm_floorSharpSum_sub_main_le hr1 hα_lt_2r hC
  obtain ⟨K_sw, hKsw, hsaw⟩ := sawtoothErr_exponent_pair_bound_pos hpair hr1 hlam hα_pos hC
  let K_tot : ℝ := C + K_dual + (K_fl + K_sh) * (1 + K_sw * 3)
  rw [Asymptotics.isBigO_iff]
  refine ⟨K_tot, Filter.eventually_atTop.mpr ⟨X₀, fun x hx ↦ ?_⟩⟩
  have hx1 : 1 ≤ x := hX₀.trans hx
  have hx0 : 0 < x := by linarith
  let A : ℝ := x ^ (1 / 2 : ℝ)
  let B : ℝ := x ^ (1 / ((r : ℝ) + 1))
  have hB1 : 1 ≤ B := Real.one_le_rpow hx1 (by positivity)
  have hBA : B ≤ A := Real.rpow_le_rpow_of_exponent_le hx1
    (one_div_le_one_div_of_le zero_lt_two (by linarith))
  have hAx : A ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
  have hE1_nn : 0 ≤ x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) := by positivity
  have hE2_nn : 0 ≤ x ^ α := by positivity
  rw [Real.norm_of_nonneg (add_nonneg hE1_nn hE2_nn)]
  have hxA : x / A = x ^ (1 / 2 : ℝ) := by
    dsimp [A]; rw [div_eq_iff (Real.rpow_pos_of_pos hx0 _).ne', ← Real.rpow_add hx0]; norm_num
  have hA2 : A ^ 2 / x = 1 := by
    dsimp [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, div_self hx0.ne']
  have hA_exp : (1 + α) / (2 * (r : ℝ)) = α := by
    dsimp [α]; field_simp [hr_ne, h2r1_pos.ne']; ring
  have hxA_pow : (x / A) ^ ((1 + α) / (r : ℝ)) = x ^ α := by
    rw [hxA, ← Real.rpow_mul hx0.le,
      show (1 / 2 : ℝ) * ((1 + α) / (r : ℝ)) = (1 + α) / (2 * (r : ℝ)) by ring, hA_exp]
  have htail_eq : (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) = x ^ α := by
    rw [hA2, one_mul, hxA_pow]
  have hxB_α_le : (x / B) ^ (α / (r : ℝ)) ≤ x ^ α :=
    (Real.rpow_le_rpow (by positivity) (div_le_self hx0.le hB1) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (div_le_self hα_pos.le (by linarith)))
  have hdecomp_le : ‖floorSum (powerSupported r h) x -
        (floorClosedTruncSum (powerSupported r h) x B + floorFlatSum r h x A B +
          floorSharpSum r h x A)‖ ≤ C * x ^ α :=
    (norm_floorSum_sub_decomp_le hr1 hα_pos.le hC h hbd hx1 hB1 hBA le_rfl).trans
      (mul_le_mul_of_nonneg_left hxB_α_le hC)
  have hclosed_le : ‖floorClosedTruncSum (powerSupported r h) x B‖ ≤
      K_dual * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := hdual h hbd x hx
  have hflat_fac : (x / B) ^ (α / (r : ℝ)) *
        (x ^ (κ / (κ + 1)) + x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) ≤
      2 * x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) := by
    have h1 := sawtoothFlat_factor_pos_le (α := α) hr1 one_pos hx1 hκ_pos
    simpa only [one_mul, div_one, Real.one_rpow, one_add_one_eq_two] using h1
  have hsaw_le : sawtoothErr r h α x A B ≤
      K_sw * 3 * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
    have h1 := hsaw h hbd x A B hx1 hB1 hBA hAx
    have h2 : (x / B) ^ (α / (r : ℝ)) *
          (x ^ (κ / (κ + 1)) + x ^ (1 / (r : ℝ)) / B ^ (1 + 1 / (r : ℝ))) +
        (x / A) ^ ((1 + α) / (r : ℝ)) ≤
        3 * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
      rw [hxA_pow]; linarith
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hKsw.le)).trans_eq (by ring)
  have hfl_x : ‖floorFlatSum r h x A B‖ ≤ K_fl * (x ^ α + sawtoothErr r h α x A B) := by
    have h1 := hfl h hbd x A B hx1 hB1 hBA hAx
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hKfl.le)
    rw [htail_eq, sawtoothErr_def]
    linarith [norm_nonneg (sawtoothSharp r h 0 x A), norm_nonneg (sawtoothSharp r h 1 x A)]
  have hsh_x : ‖floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
      K_sh * (x ^ α + sawtoothErr r h α x A B) := by
    have h1 := hsh h hbd x A hx1 (hB1.trans hBA) hAx
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hKsh.le)
    rw [htail_eq, sawtoothErr_def]
    linarith [abs_nonneg (sawtoothFlat r α 0 x A B), abs_nonneg (sawtoothFlat r α 1 x A B)]
  have htri := norm_sub_four_terms_le (floorSum (powerSupported r h) x)
    (floorClosedTruncSum (powerSupported r h) x B) (floorFlatSum r h x A B)
    (floorSharpSum r h x A) (floorMainConst (powerSupported r h) * (x : ℂ))
  have hflsh_sum : ‖floorFlatSum r h x A B‖ +
      ‖floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
      (K_fl + K_sh) * (1 + K_sw * 3) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
    have h1 : x ^ α + sawtoothErr r h α x A B ≤
        (1 + K_sw * 3) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by linarith
    calc ‖floorFlatSum r h x A B‖ +
          ‖floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ)‖
        ≤ (K_fl + K_sh) * (x ^ α + sawtoothErr r h α x A B) := by linarith
      _ ≤ (K_fl + K_sh) * ((1 + K_sw * 3) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hpref_sum : ‖floorSum (powerSupported r h) x -
          (floorClosedTruncSum (powerSupported r h) x B + floorFlatSum r h x A B +
            floorSharpSum r h x A)‖ +
        ‖floorClosedTruncSum (powerSupported r h) x B‖ ≤
      (C + K_dual) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
    have hC_le : C * x ^ α ≤ C * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hE1_nn) hC
    linarith
  have hfour_sum : (‖floorSum (powerSupported r h) x -
            (floorClosedTruncSum (powerSupported r h) x B + floorFlatSum r h x A B +
              floorSharpSum r h x A)‖ +
          ‖floorClosedTruncSum (powerSupported r h) x B‖) +
        (‖floorFlatSum r h x A B‖ +
          ‖floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ)‖) ≤
      K_tot * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) :=
    (add_le_add hpref_sum hflsh_sum).trans_eq (by dsimp [K_tot]; ring)
  linarith [htri, hfour_sum]

/-- Exponent-pair asymptotic formula on the full closed interval $\alpha \in [0, 1 / (2r - 1)]$:
for $r \ge 2$ and a Graham--Kolesnik exponent pair $(\kappa, \lambda)$ with $\lambda = r\kappa$,
if $h(d) = O(d^\alpha)$ then
$$S_f(x) = C_f x + O\left(x^{\frac{\alpha}{r + 1} + \frac{\kappa}{\kappa + 1}}
\cdot (\text{if }\alpha = 0\text{ then }\log x\text{ else }1) +
x^{\frac{1 + \alpha}{2r}}\right).$$ -/
theorem conj_proof {r : ℕ} (hr : 2 ≤ r) {κ lam : ℝ}
    (hpair : CircleMethod.IsGKExponentPair κ lam) (hlam : lam = (r : ℝ) * κ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / (2 * (r : ℝ) - 1))
    (h : ℕ → ℂ) (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α)) :
    (fun x : ℝ ↦
      floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
      =O[Filter.atTop]
        (fun x : ℝ ↦
          x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) * (if α = 0 then Real.log x else 1) +
            x ^ ((1 + α) / (2 * (r : ℝ)))) := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
    have hne0 : 1 / (2 * (r : ℝ) - 1) ≠ 0 := (div_pos zero_lt_one h2r1_pos).ne'
    have hexp : (1 + 1 / (2 * (r : ℝ) - 1)) / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ) - 1) := by
      field_simp [(show (r : ℝ) ≠ 0 by linarith), h2r1_pos.ne']; ring
    simpa only [hne0, ↓reduceIte, mul_one, hexp] using conj_proof_endpoint hr hpair hlam h hh
  · rcases hα0.eq_or_lt with rfl | hα_pos
    · simpa only [zero_div, zero_add, add_zero, ite_true] using conj_proof_zero hr hpair hlam h hh
    · simpa only [hα_pos.ne', ↓reduceIte, mul_one] using
        conj_proof_pos hr hpair hlam hα_pos hα_lt h hh

end TheoremConjProof

section CorollaryFourAndConjecture

/-- Asymptotic formula for fourth powers ($r = 4$) across $\alpha \in [0, 1 / 7]$: if
$h(d) = O(d^\alpha)$ then
$$S_f(x) = C_f x + O\left(x^{\frac{\alpha}{5} + \frac{1}{7}}
\cdot (\text{if }\alpha = 0\text{ then }\log x\text{ else }1)\right),$$
using the $A$-process exponent pair $A(1/2, 1/2) = (1/6, 2/3)$. -/
theorem cor_conj_proof_four {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 7)
    (h : ℕ → ℂ) (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α)) :
    (fun x : ℝ ↦
      floorSum (powerSupported 4 h) x - floorMainConst (powerSupported 4 h) * (x : ℂ))
      =O[Filter.atTop]
        (fun x : ℝ ↦
          x ^ (α / 5 + 1 / 7) * (if α = 0 then Real.log x else 1)) := by
  have hpair := CircleMethod.isGKExponentPair_one_sixth_two_thirds
  have hlam : (2 / 3 : ℝ) = ((4 : ℕ) : ℝ) * (1 / 6 : ℝ) := by norm_num
  have hmain := conj_proof (r := 4) (by decide) hpair hlam hα0 (by norm_num; linarith) h hh
  have hdom : (fun x : ℝ ↦
        x ^ (α / (((4 : ℕ) : ℝ) + 1) + (1 / 6 : ℝ) / ((1 / 6 : ℝ) + 1)) *
            (if α = 0 then Real.log x else 1) +
          x ^ ((1 + α) / (2 * ((4 : ℕ) : ℝ))))
      =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ (α / 5 + 1 / 7) * (if α = 0 then Real.log x else 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨Real.exp 1, fun x hx ↦ ?_⟩⟩
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hlogx : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx; rwa [Real.log_exp] at this
    have hfac1 : 1 ≤ (if α = 0 then Real.log x else 1) := by split_ifs <;> linarith
    have hexp1 : α / (((4 : ℕ) : ℝ) + 1) + (1 / 6 : ℝ) / ((1 / 6 : ℝ) + 1) = α / 5 + 1 / 7 := by
      norm_num
    have hexp2 : (1 + α) / (2 * ((4 : ℕ) : ℝ)) ≤ α / 5 + 1 / 7 := by norm_num; linarith
    have hpow_le : x ^ ((1 + α) / (2 * ((4 : ℕ) : ℝ))) ≤ x ^ (α / 5 + 1 / 7) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp2
    have hE1_nn : 0 ≤ x ^ (α / 5 + 1 / 7) * (if α = 0 then Real.log x else 1) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
    rw [hexp1, Real.norm_of_nonneg (add_nonneg hE1_nn (Real.rpow_nonneg (by linarith) _)),
      Real.norm_of_nonneg hE1_nn]
    nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ x) (α / 5 + 1 / 7)]
  exact hmain.trans hdom

/-- Unconditional proof of exponent-pair ratio density (`CircleMethod.ExponentPairRatioConjecture`):
for every real $r \ge 1$ and every $\varepsilon > 0$, there exists a Graham--Kolesnik exponent pair
$(\kappa, \lambda)$ with $\kappa > 0$ such that $|\lambda / \kappa - r| < \varepsilon$, obtained
via convex interpolation between $(0, 1)$ and $(1/2, 1/2)$. -/
theorem exponent_pair_ratio_conjecture : CircleMethod.ExponentPairRatioConjecture :=
  CircleMethod.exponentPairRatioConjecture

/-- Concrete non-vacuity benchmark for `cor_conj_proof_four` at $r = 4$, $\alpha = 0$, and
$h \equiv 1$: the asymptotic main constant $C_f$ is strictly nonzero and
$S_f(x) = C_f x + O(x^{1/7} \log x)$. -/
theorem cor_conj_proof_four_benchmark :
    floorMainConst (powerSupported 4 (fun _ ↦ (1 : ℂ))) ≠ 0 ∧
    (fun x : ℝ ↦
      floorSum (powerSupported 4 (fun _ ↦ (1 : ℂ))) x -
        floorMainConst (powerSupported 4 (fun _ ↦ (1 : ℂ))) * (x : ℂ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 / 7 : ℝ) * Real.log x) := by
  have hhh : (fun _ : ℕ ↦ (1 : ℂ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (0 : ℝ)) :=
    isBigO_rpow_iff_exists_bound.mpr ⟨1, zero_le_one, fun d _ ↦ by simp⟩
  have hmain := cor_conj_proof_four (α := 0) le_rfl (by norm_num) (fun _ ↦ (1 : ℂ)) hhh
  simp only [zero_div, zero_add, ite_true] at hmain
  refine ⟨?_, hmain⟩
  intro hzero
  have hre : (floorMainConst (powerSupported 4 (fun _ ↦ (1 : ℂ)))).re = 0 := by
    rw [hzero]; simp
  rw [floorMainConst_powerSupported (by decide)] at hre
  let u : ℕ → ℝ := fun d ↦
    1 / ((((d + 1 : ℕ) ^ 4 : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ 4 + 1 : ℕ) : ℝ)))
  have hu_sum : Summable u := by
    have hp8 : Summable fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) ^ (-(8 : ℝ)) := by
      have hs := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 8)).comp_injective
        (fun a b (h : a + 1 = b + 1) ↦ by omega)
      exact hs.congr fun d ↦ (Real.rpow_neg (Nat.cast_nonneg (d + 1)) 8).symm
    refine hp8.of_nonneg_of_le (fun _ ↦ by dsimp [u]; positivity) fun d ↦ ?_
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hden : ((d + 1 : ℕ) : ℝ) ^ 4 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤
        (((d + 1 : ℕ) ^ 4 : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ 4 + 1 : ℕ) : ℝ)) := by
      push_cast; gcongr; linarith
    refine (one_div_le_one_div_of_le (by positivity) hden).trans_eq ?_
    rw [Real.rpow_neg hd_pos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]; ring_nf
  have hcast_eq : (∑' d : ℕ, (1 : ℂ) /
        ((((d + 1 : ℕ) ^ 4 : ℕ) : ℂ) * ((((d + 1 : ℕ) ^ 4 + 1 : ℕ) : ℂ)))) =
      ((∑' d : ℕ, u d : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun d ↦ by dsimp [u]; push_cast; rfl
  rw [hcast_eq, Complex.ofReal_re] at hre
  have hpos : (0 : ℝ) < ∑' d : ℕ, u d :=
    lt_of_lt_of_le (by dsimp [u]; positivity : 0 < u 0)
      (hu_sum.le_tsum 0 fun d _ ↦ by dsimp [u]; positivity)
  linarith
end CorollaryFourAndConjecture
end Papers.arxiv_2208_05589
