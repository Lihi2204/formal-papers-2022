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
public import Papers.arxiv_2208_05589.Defs

import PaperLib.NumberTheory.ExponentialSum.PowerPhaseExt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log

/-!
# Dual Sawtooth Bound for Truncated Floor Sums at the Critical Endpoint

This module establishes the dual sawtooth exponent-pair bound for `floorClosedTruncSum` at the
critical exponent $\alpha = 1 / (2r - 1)$ ($r \ge 2$) and truncation $B = x^{1 / (r + 1)}$,
avoiding the critical-line logarithmic loss in the Roth--Halberstam spacing estimate:

- Expressing the power-indicator via
  $\mathbf{1}_{\lfloor x / n \rfloor = d^r} \le \lfloor (x / n)^{1/r} \rfloor -
  \lfloor (x / n - 1)^{1/r} \rfloor$ and rewriting floor differences via
  `Asymptotics.periodicBernoulli 1` splits `floorClosedTruncSum` into a smooth main sum bounded by
  $O(x^{(1 + \alpha) / (2r)})$ and two weighted sawtooth sums with phases $(x / n - \delta)^{1/r}$
  ($\delta \in \{0, 1\}$).
- Applying `CircleMethod.hasMonomialSmoothScaleOrder_rpow_inv_sub_const` and
  `CircleMethod.abs_sum_Ioc_periodicBernoulli_le_rpow_of_isGKExponentPair` on dyadic blocks
  $n \in (2^k, \min(\lfloor B \rfloor, 2^{k+1})]$ via Abel summation with antitone weights yields a
  convergent geometric sum in $2^k$ (zero $\log x$ factor), giving
  $$\|S_f^\dagger(x; x^{1/(r+1)})\| \ll x^{\frac{\alpha}{r + 1} + \frac{\kappa}{\kappa + 1}}
  + x^{\frac{1 + \alpha}{2r}}$$
  for every Graham--Kolesnik exponent pair $(\kappa, \lambda)$ with $\lambda = r\kappa$.

## Main declarations

- `norm_floorClosedTruncSum_le_of_dual_sawtooth`

## Source correspondence

- `Fractional_Sums_over_Powers.tex`: supplies the log-free
  $S_f^\dagger(x; B)$ estimate at the closed right endpoint $\alpha = 1 / (2r - 1)$ of
  `\label{thm:ConjProof}` and `\label{cor:ConjProof}` (item 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_05589

section DualSawtoothHelpers

private lemma abel_sum_Ioc_antitone_le {M N : ℕ} (hMN : M ≤ N) {w a : ℕ → ℝ} {K : ℝ}
    (hw_nn : ∀ n ∈ Finset.Ioc M N, 0 ≤ w n)
    (hw_anti : ∀ m ∈ Finset.Ioo M N, w (m + 1) ≤ w m)
    (ha : ∀ m ∈ Finset.Ioc M N, |∑ n ∈ Finset.Ioc M m, a n| ≤ K) :
    |∑ n ∈ Finset.Ioc M N, w n * a n| ≤ (if M < N then w (M + 1) else 0) * K := by
  by_cases hlt : M < N
  · simp only [hlt, ↓reduceIte]
    let S : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ioc M m, a n
    have hsum_eq : ∑ n ∈ Finset.Ioc M N, w n * a n =
        w N * S N + ∑ m ∈ Finset.Ioo M N, (w m - w (m + 1)) * S m := by
      have hstep : ∀ n ∈ Finset.Ioc M N,
          w n * a n = w n * S n - (if M < n - 1 then w n * S (n - 1) else 0) := by
        intro n hn
        have hn' := Finset.mem_Ioc.mp hn
        by_cases hn1 : n = M + 1
        · subst hn1
          have hnot : ¬ M < M + 1 - 1 := by omega
          simp only [hnot, ↓reduceIte, sub_zero]
          have hS : S (M + 1) = a (M + 1) := by
            dsimp [S]
            have hI : Finset.Ioc M (M + 1) = {M + 1} := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            rw [hI, Finset.sum_singleton]
          rw [hS]
        · have hgt : M < n - 1 := by omega
          simp only [hgt, ↓reduceIte]
          have hS : S n = S (n - 1) + a n := by
            dsimp [S]
            have hIoc : Finset.Ioc M n = insert n (Finset.Ioc M (n - 1)) := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hnotmem : n ∉ Finset.Ioc M (n - 1) := by simp only [Finset.mem_Ioc]; omega
            rw [hIoc, Finset.sum_insert hnotmem]
            ring
          rw [hS]; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
      have hshift : ∑ n ∈ Finset.Ioc M N, (if M < n - 1 then w n * S (n - 1) else 0) =
          ∑ m ∈ Finset.Ioo M N, w (m + 1) * S m := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun n ↦ n - 1) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
          exact Finset.mem_Ioo.mpr ⟨hn.2, by omega⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
          dsimp only at heq; omega
        · intro m hm
          rw [Finset.mem_coe, Finset.mem_Ioo] at hm
          refine ⟨m + 1, ?_, by simp⟩
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
          rw [show n - 1 + 1 = n by omega]
      rw [hshift]
      have hsplit : ∑ n ∈ Finset.Ioc M N, w n * S n =
          w N * S N + ∑ m ∈ Finset.Ioo M N, w m * S m := by
        have hIoc : Finset.Ioc M N = insert N (Finset.Ioo M N) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
        rw [hIoc, Finset.sum_insert (by simp)]
      rw [hsplit, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have htel : ∑ m ∈ Finset.Ioo M N, (w m - w (m + 1)) = w (M + 1) - w N := by
      have hIoo : Finset.Ioo M N = Finset.Ico (M + 1) N := by
        ext k; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
      rw [hIoo]
      have hneg := Finset.sum_Ico_sub (f := w) (show M + 1 ≤ N by omega)
      have hrew : ∑ k ∈ Finset.Ico (M + 1) N, (w k - w (k + 1)) =
          -(∑ k ∈ Finset.Ico (M + 1) N, (w (k + 1) - w k)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, hneg]; ring
    have hN_mem : N ∈ Finset.Ioc M N := Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩
    have h1 : |w N * S N| ≤ w N * K := by
      rw [abs_mul, abs_of_nonneg (hw_nn N hN_mem)]
      exact mul_le_mul_of_nonneg_left (ha N hN_mem) (hw_nn N hN_mem)
    have h2 : |∑ m ∈ Finset.Ioo M N, (w m - w (m + 1)) * S m| ≤ (w (M + 1) - w N) * K := by
      calc |∑ m ∈ Finset.Ioo M N, (w m - w (m + 1)) * S m|
          ≤ ∑ m ∈ Finset.Ioo M N, |(w m - w (m + 1)) * S m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioo M N, (w m - w (m + 1)) * K := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hdiff : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hm)
            have hm' := Finset.mem_Ioo.mp hm
            rw [abs_mul, abs_of_nonneg hdiff]
            exact mul_le_mul_of_nonneg_left (ha m (Finset.mem_Ioc.mpr ⟨hm'.1, hm'.2.le⟩)) hdiff
        _ = (∑ m ∈ Finset.Ioo M N, (w m - w (m + 1))) * K := (Finset.sum_mul _ _ _).symm
        _ = (w (M + 1) - w N) * K := by rw [htel]
    rw [hsum_eq]
    calc |w N * S N + ∑ m ∈ Finset.Ioo M N, (w m - w (m + 1)) * S m|
        ≤ |w N * S N| + |∑ m ∈ Finset.Ioo M N, (w m - w (m + 1)) * S m| := abs_add_le _ _
      _ ≤ w N * K + (w (M + 1) - w N) * K := add_le_add h1 h2
      _ = w (M + 1) * K := by ring
  · have hEq : M = N := le_antisymm hMN (not_lt.mp hlt)
    subst hEq; simp

private lemma sum_Ioc_one_eq_dyadic {U : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc 1 U, f n =
      ∑ k ∈ Finset.Icc 0 (Nat.log 2 U),
        ∑ n ∈ Finset.Ioc (2 ^ k) (min U (2 ^ (k + 1))), f n := by
  let S : ℕ → Finset ℕ := fun k ↦ Finset.Ioc (2 ^ k) (min U (2 ^ (k + 1)))
  have hbi : Finset.Ioc 1 U = (Finset.Icc 0 (Nat.log 2 U)).biUnion S := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and, S]
    constructor
    · rintro ⟨hn1, hnU⟩
      refine ⟨Nat.log 2 (n - 1), Nat.log_mono_right (by omega), ?_, ?_⟩
      · have h1 := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0)
        omega
      · have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
        exact le_min hnU (by omega)
    · rintro ⟨k, _, hlo, hhi⟩
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      exact ⟨by omega, hhi.trans (min_le_left _ _)⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 (Nat.log 2 U) : Set ℕ) S := by
    intro k₁ _ k₂ _ hne
    change Disjoint (S k₁) (S k₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [S, Finset.mem_Ioc] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hlt
      have := hn₁.2.trans (min_le_right _ _)
      omega
    · have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) hgt
      have := hn₂.2.trans (min_le_right _ _)
      omega
  rw [hbi, Finset.sum_biUnion hdisj]

private lemma sum_Icc_two_pow_rpow_le {γ : ℝ} (hγ : 0 < γ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 0 K, ((2 ^ k : ℕ) : ℝ) ^ γ ≤
      ((2 : ℝ) ^ γ / ((2 : ℝ) ^ γ - 1)) * ((2 ^ K : ℕ) : ℝ) ^ γ := by
  let q : ℝ := (2 : ℝ) ^ γ
  have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) hγ
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq_gt
  have hterm : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ^ γ = q ^ k := fun k ↦ by
    push_cast; rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hIcc : Finset.Icc 0 K = Finset.range (K + 1) := by
    ext k; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]; omega
  rw [hIcc, Finset.sum_congr rfl fun k _ ↦ hterm k, geom_sum_eq hq_gt.ne', hterm K]
  have hnum : q ^ (K + 1) - 1 ≤ q ^ (K + 1) := by linarith
  calc (q ^ (K + 1) - 1) / (q - 1)
      ≤ q ^ (K + 1) / (q - 1) := div_le_div_of_nonneg_right hnum hq1_pos.le
    _ = (q / (q - 1)) * q ^ K := by rw [pow_succ]; ring

private lemma norm_powerSupported_floor_le_floor_diff {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {u : ℝ} (hu : 1 ≤ u) :
    ‖powerSupported r h ⌊u⌋₊‖ ≤
      C * u ^ (α / (r : ℝ)) *
        (((⌊u ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) - ((⌊(u - 1) ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hu0 : 0 < u := by linarith
  have hu1 : 0 ≤ u - 1 := by linarith
  by_cases hpow : ∃ d : ℕ, 1 ≤ d ∧ d ^ r = ⌊u⌋₊
  · rcases hpow with ⟨d, hd1, hdr⟩
    have hd_real : (d : ℝ) ≤ u ^ (1 / (r : ℝ)) := by
      have h1 : ((d ^ r : ℕ) : ℝ) ≤ u := hdr ▸ Nat.floor_le hu0.le
      have h2 : ((d : ℝ) ^ r) ^ (1 / (r : ℝ)) ≤ u ^ (1 / (r : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by simpa using h1) (by positivity)
      rwa [← Real.rpow_natCast (d : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg d),
        mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h2
    have hgt_b : (u - 1) ^ (1 / (r : ℝ)) < (d : ℝ) := by
      have h1 : u < ((d ^ r : ℕ) : ℝ) + 1 := hdr ▸ Nat.lt_floor_add_one u
      have h2 : u - 1 < (d : ℝ) ^ r := by push_cast at h1; linarith
      have h3 : (u - 1) ^ (1 / (r : ℝ)) < ((d : ℝ) ^ r) ^ (1 / (r : ℝ)) :=
        Real.rpow_lt_rpow hu1 h2 (by positivity)
      rwa [← Real.rpow_natCast (d : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg d),
        mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h3
    have hd_le_fl : d ≤ ⌊u ^ (1 / (r : ℝ))⌋₊ := Nat.le_floor hd_real
    have hfl_lt_d : ⌊(u - 1) ^ (1 / (r : ℝ))⌋₊ < d := (Nat.floor_lt (by positivity)).mpr hgt_b
    have hdiff_ge1 : (1 : ℝ) ≤
        ((⌊u ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) - ((⌊(u - 1) ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) := by
      have hnat : ⌊(u - 1) ^ (1 / (r : ℝ))⌋₊ + 1 ≤ ⌊u ^ (1 / (r : ℝ))⌋₊ := by omega
      have hcast : ((⌊(u - 1) ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) + 1 ≤
          ((⌊u ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hval : powerSupported r h ⌊u⌋₊ = h d := by
      rw [← hdr, powerSupported_pow hr hd1]
    have hnorm_hd : ‖h d‖ ≤ C * u ^ (α / (r : ℝ)) := by
      have hpow_le : (d : ℝ) ^ α ≤ (u ^ (1 / (r : ℝ))) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) hd_real hα
      rw [← Real.rpow_mul hu0.le, one_div_mul_eq_div] at hpow_le
      exact (hh d hd1).trans (mul_le_mul_of_nonneg_left hpow_le hC)
    rw [hval]
    calc ‖h d‖ ≤ C * u ^ (α / (r : ℝ)) := hnorm_hd
      _ = C * u ^ (α / (r : ℝ)) * 1 := (mul_one _).symm
      _ ≤ C * u ^ (α / (r : ℝ)) *
            (((⌊u ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) - ((⌊(u - 1) ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_ge1 (by positivity)
  · have hzero : powerSupported r h ⌊u⌋₊ = 0 := by
      rw [powerSupported_def]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hne : d ^ r ≠ ⌊u⌋₊ := fun hEq ↦ hpow ⟨d, hd1, hEq⟩
      simp only [hne, ↓reduceIte]
    rw [hzero, norm_zero]
    have hle : (u - 1) ^ (1 / (r : ℝ)) ≤ u ^ (1 / (r : ℝ)) :=
      Real.rpow_le_rpow hu1 (by linarith) (by positivity)
    have hfl_le : ((⌊(u - 1) ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) ≤ ((⌊u ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.floor_mono hle)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hfl_le)

private lemma rpow_inv_sub_le {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 2 ≤ u) :
    u ^ (1 / (r : ℝ)) - (u - 1) ^ (1 / (r : ℝ)) ≤ u ^ (1 / (r : ℝ) - 1) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hlt : u - 1 < u := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / (r : ℝ))) (Set.Icc (u - 1) u) := fun t ht ↦
    (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le hu1_pos ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (u - 1) u,
      HasDerivAt (fun x : ℝ ↦ x ^ (1 / (r : ℝ)))
        ((1 / (r : ℝ)) * t ^ (1 / (r : ℝ) - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_trans hu1_pos ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / (r : ℝ)))
    (fun t : ℝ ↦ (1 / (r : ℝ)) * t ^ (1 / (r : ℝ) - 1)) hlt hcont hderiv
  rw [show u - (u - 1) = 1 by ring, div_one] at hslope
  rw [← hslope]
  have hc_ge : u / 2 ≤ c := by linarith [hc.1]
  have hexp_neg : 1 / (r : ℝ) - 1 ≤ 0 := by
    have : 1 / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    linarith
  have hc_pow : c ^ (1 / (r : ℝ) - 1) ≤ (u / 2) ^ (1 / (r : ℝ) - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hc_ge hexp_neg
  have hdiv_pow : (u / 2) ^ (1 / (r : ℝ) - 1) =
      (2 : ℝ) ^ (1 - 1 / (r : ℝ)) * u ^ (1 / (r : ℝ) - 1) := by
    rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(1 / (r : ℝ) - 1) = 1 - 1 / (r : ℝ) by
        ring, mul_comm]
  have h2pow : (2 : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [one_div_pos.mpr hr_pos])
      _ = 2 := Real.rpow_one 2
  have hcoeff : (1 / (r : ℝ)) * (2 : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ 1 := by
    calc (1 / (r : ℝ)) * (2 : ℝ) ^ (1 - 1 / (r : ℝ))
        ≤ (1 / 2 : ℝ) * 2 := by
          refine mul_le_mul ?_ h2pow (by positivity) (by norm_num)
          exact one_div_le_one_div_of_le two_pos hr_ge2
      _ = 1 := by norm_num
  calc (1 / (r : ℝ)) * c ^ (1 / (r : ℝ) - 1)
      ≤ (1 / (r : ℝ)) * ((u / 2) ^ (1 / (r : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hc_pow (by positivity)
    _ = ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - 1 / (r : ℝ))) * u ^ (1 / (r : ℝ) - 1) := by
        rw [hdiv_pow]; ring
    _ ≤ 1 * u ^ (1 / (r : ℝ) - 1) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = u ^ (1 / (r : ℝ) - 1) := one_mul _

private lemma floor_nat_sub_eq_periodicBernoulli {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((⌊a⌋₊ : ℕ) : ℝ) - ((⌊b⌋₊ : ℕ) : ℝ) =
      (a - b) - Asymptotics.periodicBernoulli 1 a + Asymptotics.periodicBernoulli 1 b := by
  have hfa : ⌊a⌋ = (⌊a⌋₊ : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le ha, by exact_mod_cast Nat.lt_floor_add_one a⟩
  have hfb : ⌊b⌋ = (⌊b⌋₊ : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hb, by exact_mod_cast Nat.lt_floor_add_one b⟩
  have h1 : ((⌊a⌋₊ : ℕ) : ℝ) = a - Asymptotics.periodicBernoulli 1 a - 1 / 2 := by
    rw [Asymptotics.periodicBernoulli_one_eq, Int.fract, hfa]; push_cast; ring
  have h2 : ((⌊b⌋₊ : ℕ) : ℝ) = b - Asymptotics.periodicBernoulli 1 b - 1 / 2 := by
    rw [Asymptotics.periodicBernoulli_one_eq, Int.fract, hfb]; push_cast; ring
  linarith

private lemma dual_main_term_le {r : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx1 : 1 ≤ x) (hBx : 2 * x ^ (1 / ((r : ℝ) + 1)) ≤ x) :
    let α : ℝ := 1 / (2 * (r : ℝ) - 1)
    let B : ℝ := x ^ (1 / ((r : ℝ) + 1))
    ∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
        (x / (n : ℝ)) ^ (α / (r : ℝ)) *
          ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ))) ≤
      x ^ α := by
  intro α B
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := Real.rpow_pos_of_pos hx0 _
  have hexp_neg : α / (r : ℝ) + (1 / (r : ℝ) - 1) ≤ 0 := by
    have : α / (r : ℝ) + (1 / (r : ℝ) - 1) = -(2 * (r : ℝ) - 3) / (2 * (r : ℝ) - 1) := by
      dsimp [α]; field_simp [hr_pos.ne', h2r1_pos.ne']; ring
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2r1_pos.le
  have hterm_le : ∀ n ∈ Finset.Icc 1 ⌊B⌋₊,
      (x / (n : ℝ)) ^ (α / (r : ℝ)) *
        ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ))) ≤
        (x / B) ^ (α / (r : ℝ) + (1 / (r : ℝ) - 1)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnB : (n : ℝ) ≤ B :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hB0.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hu_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
    have hu2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by nlinarith)
    have hdiff := rpow_inv_sub_le hr hu2
    calc (x / (n : ℝ)) ^ (α / (r : ℝ)) *
            ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))
        ≤ (x / (n : ℝ)) ^ (α / (r : ℝ)) * (x / (n : ℝ)) ^ (1 / (r : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hu_pos.le _)
      _ = (x / (n : ℝ)) ^ (α / (r : ℝ) + (1 / (r : ℝ) - 1)) :=
          (Real.rpow_add hu_pos _ _).symm
      _ ≤ (x / B) ^ (α / (r : ℝ) + (1 / (r : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hx0 hB0)
            (div_le_div_of_nonneg_left hx0.le hn_pos hnB) hexp_neg
  have hcard : ((Finset.Icc 1 ⌊B⌋₊).card : ℝ) ≤ B := by
    rw [Nat.card_Icc, show ⌊B⌋₊ + 1 - 1 = ⌊B⌋₊ by omega]; exact Nat.floor_le hB0.le
  have hxB_eq : x / B = x ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
    dsimp [B]
    rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
    conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    congr 1; field_simp [(show (r : ℝ) + 1 ≠ 0 by linarith)]; ring
  have hprod_eq : B * (x / B) ^ (α / (r : ℝ) + (1 / (r : ℝ) - 1)) =
      x ^ (1 / ((r : ℝ) + 1) +
        ((r : ℝ) / ((r : ℝ) + 1)) * (α / (r : ℝ) + (1 / (r : ℝ) - 1))) := by
    rw [hxB_eq, ← Real.rpow_mul hx0.le]; dsimp [B]; rw [← Real.rpow_add hx0]
  have hexp_le : 1 / ((r : ℝ) + 1) +
      ((r : ℝ) / ((r : ℝ) + 1)) * (α / (r : ℝ) + (1 / (r : ℝ) - 1)) ≤ α := by
    have hdiff : α - (1 / ((r : ℝ) + 1) +
        ((r : ℝ) / ((r : ℝ) + 1)) * (α / (r : ℝ) + (1 / (r : ℝ) - 1))) =
        2 * ((r : ℝ) - 1) ^ 2 / (((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) := by
      dsimp [α]; field_simp [hr_pos.ne', (show (r : ℝ) + 1 ≠ 0 by linarith), h2r1_pos.ne']; ring
    have hnn : 0 ≤ 2 * ((r : ℝ) - 1) ^ 2 / (((r : ℝ) + 1) * (2 * (r : ℝ) - 1)) := by positivity
    linarith
  calc ∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          (x / (n : ℝ)) ^ (α / (r : ℝ)) *
            ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊B⌋₊, (x / B) ^ (α / (r : ℝ) + (1 / (r : ℝ) - 1)) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc 1 ⌊B⌋₊).card : ℝ) * (x / B) ^ (α / (r : ℝ) + (1 / (r : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B * (x / B) ^ (α / (r : ℝ) + (1 / (r : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (div_pos hx0 hB0).le _)
    _ = x ^ (1 / ((r : ℝ) + 1) +
          ((r : ℝ) / ((r : ℝ) + 1)) * (α / (r : ℝ) + (1 / (r : ℝ) - 1))) := hprod_eq
    _ ≤ x ^ α := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le

private lemma dual_gamma1_pos {r : ℕ} (hr : 2 ≤ r) {κ lam : ℝ}
    (hpair : CircleMethod.IsGKExponentPair κ lam) (hlam : lam = (r : ℝ) * κ) :
    0 < (lam - (1 / (r : ℝ)) * κ) / (κ + 1) - (1 / (2 * (r : ℝ) - 1)) / (r : ℝ) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  have h2r1p_pos : 0 < 2 * (r : ℝ) + 1 := by linarith
  have hlam_ge : 1 / 2 ≤ lam := (CircleMethod.isGKExponentPair_iff.mp hpair).2.2.1
  have hκ_ge : 1 / (2 * (r : ℝ)) ≤ κ := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hκ1_pos : 0 < κ + 1 := by linarith [show (0 : ℝ) < 1 / (2 * (r : ℝ)) by positivity]
  have hfrac_ge : 1 / (2 * (r : ℝ) + 1) ≤ κ / (κ + 1) := by
    rw [div_le_div_iff₀ h2r1p_pos hκ1_pos]
    have h1 : 1 ≤ 2 * (r : ℝ) * κ := by linarith
    nlinarith
  have hEq : (lam - (1 / (r : ℝ)) * κ) / (κ + 1) - (1 / (2 * (r : ℝ) - 1)) / (r : ℝ) =
      ((r : ℝ) ^ 2 - 1) / (r : ℝ) * (κ / (κ + 1)) - 1 / ((r : ℝ) * (2 * (r : ℝ) - 1)) := by
    rw [hlam]; field_simp [hr_pos.ne', hκ1_pos.ne', h2r1_pos.ne']
  have hnn : 0 ≤ ((r : ℝ) ^ 2 - 1) / (r : ℝ) := div_nonneg (by nlinarith) hr_pos.le
  have hlb : ((r : ℝ) ^ 2 - 1) / (r : ℝ) * (1 / (2 * (r : ℝ) + 1)) -
      1 / ((r : ℝ) * (2 * (r : ℝ) - 1)) ≤
      (lam - (1 / (r : ℝ)) * κ) / (κ + 1) - (1 / (2 * (r : ℝ) - 1)) / (r : ℝ) := by
    rw [hEq]; linarith [mul_le_mul_of_nonneg_left hfrac_ge hnn]
  have hdiff_eq : ((r : ℝ) ^ 2 - 1) / (r : ℝ) * (1 / (2 * (r : ℝ) + 1)) -
      1 / ((r : ℝ) * (2 * (r : ℝ) - 1)) =
      (2 * (r : ℝ) ^ 2 - (r : ℝ) - 4) / ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) - 1)) := by
    rw [eq_div_iff (mul_ne_zero h2r1p_pos.ne' h2r1_pos.ne'), sub_mul]
    have h1 : ((r : ℝ) ^ 2 - 1) / (r : ℝ) * (1 / (2 * (r : ℝ) + 1)) *
        ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) - 1)) =
        (((r : ℝ) ^ 2 - 1) * (2 * (r : ℝ) - 1)) / (r : ℝ) := by
      field_simp [hr_pos.ne', h2r1p_pos.ne']
    have h2 : 1 / ((r : ℝ) * (2 * (r : ℝ) - 1)) * ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) - 1)) =
        (2 * (r : ℝ) + 1) / (r : ℝ) := by
      field_simp [hr_pos.ne', h2r1_pos.ne']; exact div_self (by linarith)
    rw [h1, h2, ← sub_div, div_eq_iff hr_pos.ne']
    ring
  rw [hdiff_eq] at hlb
  exact lt_of_lt_of_le (div_pos (by nlinarith) (mul_pos h2r1p_pos h2r1_pos)) hlb

private lemma dual_sawtooth_sum_le {r : ℕ} (hr : 2 ≤ r) {κ lam : ℝ}
    (hpair : CircleMethod.IsGKExponentPair κ lam) (hlam : lam = (r : ℝ) * κ)
    {P : ℕ} {ε C_sw K₀ : ℝ} (hCsw : 0 < C_sw)
    (hsw_raw : ∀ (B h y : ℝ) (g : ℝ → ℝ),
      1 ≤ B → 1 ≤ h → h ≤ B → 0 < y →
        CircleMethod.HasMonomialSmoothScaleOrder P g B h (1 / (r : ℝ) + 1)
          (1 / (r : ℝ) * y * B ^ (-(1 / (r : ℝ) + 1))) ε →
          |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)| ≤
            C_sw * (y ^ (κ / (κ + 1)) * B ^ ((lam - (1 / (r : ℝ)) * κ) / (κ + 1)) +
              B ^ (1 / (r : ℝ) + 1) / y))
    (hmon_inv : ∀ x₀ δ B h : ℝ, 0 < B → 0 ≤ h → h ≤ B → 0 ≤ δ → δ ≤ 1 →
      K₀ * (B + h) ≤ x₀ →
      CircleMethod.HasMonomialSmoothScaleOrder P (fun t ↦ (x₀ / t - δ) ^ (1 / (r : ℝ))) B h
        (1 / (r : ℝ) + 1) (1 / (r : ℝ) * x₀ ^ (1 / (r : ℝ)) * B ^ (-(1 / (r : ℝ) + 1))) ε)
    {x δ : ℝ} (hx1 : 1 ≤ x) (h4K₀B : 4 * K₀ * x ^ (1 / ((r : ℝ) + 1)) ≤ x)
    (hK₀_pos : 0 < K₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let α : ℝ := 1 / (2 * (r : ℝ) - 1)
    let B : ℝ := x ^ (1 / ((r : ℝ) + 1))
    let γ₁ : ℝ := (lam - (1 / (r : ℝ)) * κ) / (κ + 1) - α / (r : ℝ)
    let γ₂ : ℝ := 1 / (r : ℝ) + 1 - α / (r : ℝ)
    let G₁ : ℝ := (2 : ℝ) ^ γ₁ / ((2 : ℝ) ^ γ₁ - 1)
    let G₂ : ℝ := (2 : ℝ) ^ γ₂ / ((2 : ℝ) ^ γ₂ - 1)
    |∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
        (x / (n : ℝ)) ^ (α / (r : ℝ)) *
          Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - δ) ^ (1 / (r : ℝ)))| ≤
      (1 / 2 + C_sw * (G₁ + G₂)) *
        (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
  intro α B γ₁ γ₂ G₁ G₂
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  have hα_pos : 0 < α := div_pos zero_lt_one h2r1_pos
  have hκ0 : 0 ≤ κ := (CircleMethod.isGKExponentPair_iff.mp hpair).1
  have hκ1_pos : 0 < κ + 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hB1 : 1 ≤ B := Real.one_le_rpow hx1 (by positivity)
  have hB0 : 0 < B := by linarith
  have hγ₁_pos : 0 < γ₁ := dual_gamma1_pos hr hpair hlam
  have hγ₂_pos : 0 < γ₂ := by
    have hα_lt1 : α < 1 := (div_lt_one h2r1_pos).mpr (by linarith)
    dsimp [γ₂]
    have : 0 < (1 - α) / (r : ℝ) := div_pos (by linarith) hr_pos
    linarith [show 1 / (r : ℝ) - α / (r : ℝ) = (1 - α) / (r : ℝ) by ring]
  have hG₁_pos : 0 < G₁ :=
    div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ₁_pos))
  have hG₂_pos : 0 < G₂ :=
    div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ₂_pos))
  let w : ℕ → ℝ := fun n ↦ (x / (n : ℝ)) ^ (α / (r : ℝ))
  have hflB1 : 1 ≤ ⌊B⌋₊ := Nat.floor_pos.mpr hB1
  have hsplit1 : Finset.Icc 1 ⌊B⌋₊ = insert 1 (Finset.Ioc 1 ⌊B⌋₊) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit1, Finset.sum_insert (by simp)]
  have hn1_le : |w 1 * Asymptotics.periodicBernoulli 1 ((x / (1 : ℕ) - δ) ^ (1 / (r : ℝ)))| ≤
      (1 / 2 : ℝ) * x ^ α := by
    have hw1 : w 1 = x ^ (α / (r : ℝ)) := by dsimp [w]; simp
    have hw1_nn : 0 ≤ w 1 := by rw [hw1]; positivity
    rw [abs_mul, abs_of_nonneg hw1_nn]
    have hpow1 : x ^ (α / (r : ℝ)) ≤ x ^ α :=
      Real.rpow_le_rpow_of_exponent_le hx1 (div_le_self hα_pos.le (by linarith))
    calc w 1 * |Asymptotics.periodicBernoulli 1 ((x / (1 : ℕ) - δ) ^ (1 / (r : ℝ)))|
        ≤ w 1 * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Asymptotics.abs_periodicBernoulli_one_le _) hw1_nn
      _ ≤ x ^ α * (1 / 2 : ℝ) := by rw [hw1]; linarith
      _ = (1 / 2 : ℝ) * x ^ α := by ring
  have hblock : ∀ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊),
      |∑ n ∈ Finset.Ioc (2 ^ k) (min ⌊B⌋₊ (2 ^ (k + 1))),
          w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - δ) ^ (1 / (r : ℝ)))| ≤
        C_sw * (x ^ (α / (r : ℝ) + (1 / (r : ℝ)) * (κ / (κ + 1))) * ((2 ^ k : ℕ) : ℝ) ^ γ₁ +
          x ^ (α / (r : ℝ) - 1 / (r : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ γ₂) := by
    intro k hk
    let M : ℕ := 2 ^ k
    let N : ℕ := min ⌊B⌋₊ (2 ^ (k + 1))
    have hM1 : 1 ≤ M := Nat.one_le_pow k 2 (by decide)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have hM_le_fl : M ≤ ⌊B⌋₊ :=
      (Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp hk).2).trans
        (Nat.pow_log_le_self 2 (by omega : ⌊B⌋₊ ≠ 0))
    have hM_le_B : (M : ℝ) ≤ B := (Nat.cast_le.mpr hM_le_fl).trans (Nat.floor_le hB0.le)
    have hMN : M ≤ N := le_min hM_le_fl (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    let K_blk : ℝ := C_sw *
      ((x ^ (1 / (r : ℝ))) ^ (κ / (κ + 1)) * (M : ℝ) ^ ((lam - (1 / (r : ℝ)) * κ) / (κ + 1)) +
        (M : ℝ) ^ (1 / (r : ℝ) + 1) / x ^ (1 / (r : ℝ)))
    have hK_blk_nn : 0 ≤ K_blk := by dsimp [K_blk]; positivity
    have hpart : ∀ m ∈ Finset.Ioc M N,
        |∑ n ∈ Finset.Ioc M m,
            Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - δ) ^ (1 / (r : ℝ)))| ≤ K_blk := by
      intro m hm
      have hm' := Finset.mem_Ioc.mp hm
      have hMm_le : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm'.1.le
      have hm2M : (m : ℝ) ≤ 2 * (M : ℝ) := by
        have hcast : (m : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hm'.2.trans (min_le_right _ _))
        simpa [M, pow_succ, mul_comm] using hcast
      have hlen_ge1 : (1 : ℝ) ≤ (m : ℝ) - (M : ℝ) := by
        have : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show M + 1 ≤ m by omega)
        linarith
      have hK₀_m : K₀ * ((M : ℝ) + ((m : ℝ) - (M : ℝ))) ≤ x := by
        rw [add_sub_cancel]
        have hm_le_2B : (m : ℝ) ≤ 2 * B := hm2M.trans (by linarith)
        have h1 : K₀ * (m : ℝ) ≤ K₀ * (2 * B) := mul_le_mul_of_nonneg_left hm_le_2B hK₀_pos.le
        have h2 : 0 ≤ 2 * K₀ * B := by positivity
        linarith
      have hmon := hmon_inv x δ (M : ℝ) ((m : ℝ) - (M : ℝ)) hM_pos (by linarith) (by linarith)
        hδ0 hδ1 hK₀_m
      have hraw := hsw_raw (M : ℝ) ((m : ℝ) - (M : ℝ)) (x ^ (1 / (r : ℝ)))
        (fun t : ℝ ↦ (x / t - δ) ^ (1 / (r : ℝ))) hM_ge1 hlen_ge1 (by linarith)
        (Real.rpow_pos_of_pos hx0 _) hmon
      rw [add_sub_cancel, Nat.floor_natCast, Nat.floor_natCast] at hraw
      exact hraw
    have habel := abel_sum_Ioc_antitone_le hMN
      (fun _ _ ↦ Real.rpow_nonneg (div_nonneg hx0.le (Nat.cast_nonneg _)) _)
      (fun m hm ↦ by
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioo.mp hm).1; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        exact Real.rpow_le_rpow (div_nonneg hx0.le (by positivity))
          (div_le_div_of_nonneg_left hx0.le hm_pos (by exact_mod_cast Nat.le_succ m))
          (div_nonneg hα_pos.le hr_pos.le))
      hpart
    have hw_le : (if M < N then w (M + 1) else 0) ≤ w M := by
      split_ifs
      · exact Real.rpow_le_rpow (div_nonneg hx0.le (by positivity))
          (div_le_div_of_nonneg_left hx0.le hM_pos (by exact_mod_cast Nat.le_succ M))
          (div_nonneg hα_pos.le hr_pos.le)
      · exact Real.rpow_nonneg (div_nonneg hx0.le (Nat.cast_nonneg _)) _
    have hprod_eq : w M * K_blk =
        C_sw * (x ^ (α / (r : ℝ) + (1 / (r : ℝ)) * (κ / (κ + 1))) * (M : ℝ) ^ γ₁ +
          x ^ (α / (r : ℝ) - 1 / (r : ℝ)) * (M : ℝ) ^ γ₂) := by
      dsimp only [w, K_blk]
      rw [Real.div_rpow hx0.le hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le,
        ← Real.rpow_mul hx0.le]
      have h1 : (x ^ (α / (r : ℝ)) * (M : ℝ) ^ (-(α / (r : ℝ)))) *
          (x ^ (1 / (r : ℝ) * (κ / (κ + 1))) * (M : ℝ) ^ ((lam - 1 / (r : ℝ) * κ) / (κ + 1))) =
          x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) * (M : ℝ) ^ γ₁ := by
        calc _ = (x ^ (α / (r : ℝ)) * x ^ (1 / (r : ℝ) * (κ / (κ + 1)))) *
              ((M : ℝ) ^ (-(α / (r : ℝ))) *
                (M : ℝ) ^ ((lam - 1 / (r : ℝ) * κ) / (κ + 1))) := by ring
          _ = x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) * (M : ℝ) ^ γ₁ := by
              rw [← Real.rpow_add hx0, ← Real.rpow_add hM_pos]
              congr 2; dsimp [γ₁]; ring
      have h2 : (x ^ (α / (r : ℝ)) * (M : ℝ) ^ (-(α / (r : ℝ)))) *
          ((M : ℝ) ^ (1 / (r : ℝ) + 1) / x ^ (1 / (r : ℝ))) =
          x ^ (α / (r : ℝ) - 1 / (r : ℝ)) * (M : ℝ) ^ γ₂ := by
        rw [show (M : ℝ) ^ (1 / (r : ℝ) + 1) / x ^ (1 / (r : ℝ)) =
            (M : ℝ) ^ (1 / (r : ℝ) + 1) * x ^ (-(1 / (r : ℝ))) by
          rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]]
        calc _ = (x ^ (α / (r : ℝ)) * x ^ (-(1 / (r : ℝ)))) *
              ((M : ℝ) ^ (-(α / (r : ℝ))) * (M : ℝ) ^ (1 / (r : ℝ) + 1)) := by ring
          _ = x ^ (α / (r : ℝ) - 1 / (r : ℝ)) * (M : ℝ) ^ γ₂ := by
              rw [← Real.rpow_add hx0, ← Real.rpow_add hM_pos, sub_eq_add_neg]
              congr 2; dsimp [γ₂]; ring
      rw [mul_left_comm, mul_add, h1, h2]
    exact (habel.trans (mul_le_mul_of_nonneg_right hw_le hK_blk_nn)).trans_eq hprod_eq
  have hIoc_le : |∑ n ∈ Finset.Ioc 1 ⌊B⌋₊,
      w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - δ) ^ (1 / (r : ℝ)))| ≤
      C_sw * (G₁ + G₂) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
    rw [sum_Ioc_one_eq_dyadic]
    have hpow_le_B : ((2 ^ Nat.log 2 ⌊B⌋₊ : ℕ) : ℝ) ≤ B :=
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega : ⌊B⌋₊ ≠ 0))).trans (Nat.floor_le hB0.le)
    have hB1_eq : x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) * B ^ γ₁ =
        x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) := by
      dsimp only [B]; rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1; dsimp [γ₁]; rw [hlam]
      field_simp [hr_pos.ne', (show (r : ℝ) + 1 ≠ 0 by linarith), hκ1_pos.ne']; ring
    have hB2_le : x ^ (α / (r : ℝ) - 1 / (r : ℝ)) * B ^ γ₂ ≤ x ^ α := by
      dsimp only [B]; rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hexp : α / (r : ℝ) - 1 / (r : ℝ) + 1 / ((r : ℝ) + 1) * γ₂ = α / ((r : ℝ) + 1) := by
        dsimp [γ₂]; field_simp [hr_pos.ne', (show (r : ℝ) + 1 ≠ 0 by linarith)]; ring
      rw [hexp]; exact div_le_self hα_pos.le (by linarith)
    have hgeo1 : x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) *
        ∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊), ((2 ^ k : ℕ) : ℝ) ^ γ₁ ≤
        G₁ * x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) := by
      have h1 := sum_Icc_two_pow_rpow_le hγ₁_pos (Nat.log 2 ⌊B⌋₊)
      have h2 : ((2 ^ Nat.log 2 ⌊B⌋₊ : ℕ) : ℝ) ^ γ₁ ≤ B ^ γ₁ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hpow_le_B hγ₁_pos.le
      calc x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) *
            ∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊), ((2 ^ k : ℕ) : ℝ) ^ γ₁
          ≤ x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) * (G₁ * B ^ γ₁) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hG₁_pos.le))
              (by positivity)
        _ = G₁ * (x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) * B ^ γ₁) := by ring
        _ = G₁ * x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) := by rw [hB1_eq]
    have hgeo2 : x ^ (α / (r : ℝ) - 1 / (r : ℝ)) *
        ∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊), ((2 ^ k : ℕ) : ℝ) ^ γ₂ ≤ G₂ * x ^ α := by
      have h1 := sum_Icc_two_pow_rpow_le hγ₂_pos (Nat.log 2 ⌊B⌋₊)
      have h2 : ((2 ^ Nat.log 2 ⌊B⌋₊ : ℕ) : ℝ) ^ γ₂ ≤ B ^ γ₂ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hpow_le_B hγ₂_pos.le
      calc x ^ (α / (r : ℝ) - 1 / (r : ℝ)) *
            ∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊), ((2 ^ k : ℕ) : ℝ) ^ γ₂
          ≤ x ^ (α / (r : ℝ) - 1 / (r : ℝ)) * (G₂ * B ^ γ₂) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hG₂_pos.le))
              (by positivity)
        _ = G₂ * (x ^ (α / (r : ℝ) - 1 / (r : ℝ)) * B ^ γ₂) := by ring
        _ ≤ G₂ * x ^ α := mul_le_mul_of_nonneg_left hB2_le hG₂_pos.le
    have hGsum : G₁ * x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + G₂ * x ^ α ≤
        (G₁ + G₂) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
      nlinarith [show 0 ≤ x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) by positivity,
        show 0 ≤ x ^ α by positivity]
    calc |∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊),
            ∑ n ∈ Finset.Ioc (2 ^ k) (min ⌊B⌋₊ (2 ^ (k + 1))),
              w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - δ) ^ (1 / (r : ℝ)))|
        ≤ ∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊),
            |∑ n ∈ Finset.Ioc (2 ^ k) (min ⌊B⌋₊ (2 ^ (k + 1))),
              w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - δ) ^ (1 / (r : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊),
            C_sw * (x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) * ((2 ^ k : ℕ) : ℝ) ^ γ₁ +
              x ^ (α / (r : ℝ) - 1 / (r : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ γ₂) :=
          Finset.sum_le_sum hblock
      _ = C_sw * (x ^ (α / (r : ℝ) + 1 / (r : ℝ) * (κ / (κ + 1))) *
            (∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊), ((2 ^ k : ℕ) : ℝ) ^ γ₁) +
            x ^ (α / (r : ℝ) - 1 / (r : ℝ)) *
            (∑ k ∈ Finset.Icc 0 (Nat.log 2 ⌊B⌋₊), ((2 ^ k : ℕ) : ℝ) ^ γ₂)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C_sw * (G₁ * x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + G₂ * x ^ α) :=
          mul_le_mul_of_nonneg_left (add_le_add hgeo1 hgeo2) hCsw.le
      _ ≤ C_sw * ((G₁ + G₂) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α)) :=
          mul_le_mul_of_nonneg_left hGsum hCsw.le
      _ = C_sw * (G₁ + G₂) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by ring
  calc |w 1 * Asymptotics.periodicBernoulli 1 ((x / (1 : ℕ) - δ) ^ (1 / (r : ℝ))) +
          ∑ n ∈ Finset.Ioc 1 ⌊B⌋₊,
            w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - δ) ^ (1 / (r : ℝ)))|
      ≤ |w 1 * Asymptotics.periodicBernoulli 1 ((x / (1 : ℕ) - δ) ^ (1 / (r : ℝ)))| +
          |∑ n ∈ Finset.Ioc 1 ⌊B⌋₊,
            w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - δ) ^ (1 / (r : ℝ)))| :=
        abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) +
          C_sw * (G₁ + G₂) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
        have hnn : 0 ≤ x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) := by positivity
        linarith
    _ = (1 / 2 + C_sw * (G₁ + G₂)) *
          (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by ring

end DualSawtoothHelpers

section DualSawtoothMain

/-- Log-free dual sawtooth bound for `floorClosedTruncSum` at the critical exponent
$\alpha = 1 / (2r - 1)$ and truncation $B = x^{1 / (r + 1)}$ ($r \ge 2$): for every finite-order
Graham--Kolesnik exponent pair $(\kappa, \lambda)$ with $\lambda = r\kappa$ and every $C \ge 0$,
there exist $X_0 \ge 1$ and $K > 0$ such that for all $h : \mathbb{N} \to \mathbb{C}$ satisfying
$\|h(d)\| \le C d^{1 / (2r - 1)}$ ($d \ge 1$) and all $x \ge X_0$,
$$\|S_f^\dagger(x; x^{1 / (r + 1)})\| \le
K \left(x^{\frac{1}{(r + 1)(2r - 1)} + \frac{\kappa}{\kappa + 1}} +
x^{\frac{1}{2r - 1}}\right).$$ -/
theorem norm_floorClosedTruncSum_le_of_dual_sawtooth {r : ℕ} (hr : 2 ≤ r) {κ lam C : ℝ}
    (hpair : CircleMethod.IsGKExponentPair κ lam) (hlam : lam = (r : ℝ) * κ) (hC : 0 ≤ C) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (h : ℕ → ℂ),
        (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ (1 / (2 * (r : ℝ) - 1))) →
        ∀ x : ℝ, X₀ ≤ x →
          ‖floorClosedTruncSum (powerSupported r h) x (x ^ (1 / ((r : ℝ) + 1)))‖ ≤
            K * (x ^ ((1 / (2 * (r : ℝ) - 1)) / ((r : ℝ) + 1) + κ / (κ + 1)) +
              x ^ (1 / (2 * (r : ℝ) - 1))) := by
  have hr1 : 1 ≤ r := by omega
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  let α : ℝ := 1 / (2 * (r : ℝ) - 1)
  have hα_pos : 0 < α := div_pos zero_lt_one h2r1_pos
  have hs_inv : 0 < 1 / (r : ℝ) := one_div_pos.mpr hr_pos
  obtain ⟨P, _, ε, hε0, _, C_sw, hCsw, hsw_raw⟩ :=
    CircleMethod.abs_sum_Ioc_periodicBernoulli_le_rpow_of_isGKExponentPair hpair hs_inv
  obtain ⟨K₀, hK₀2, hmon_inv⟩ :=
    CircleMethod.hasMonomialSmoothScaleOrder_rpow_inv_sub_const P hs_inv hε0
  have hK₀_pos : 0 < K₀ := by linarith
  let γ₁ : ℝ := (lam - (1 / (r : ℝ)) * κ) / (κ + 1) - α / (r : ℝ)
  have hγ₁_pos : 0 < γ₁ := dual_gamma1_pos hr hpair hlam
  let γ₂ : ℝ := 1 / (r : ℝ) + 1 - α / (r : ℝ)
  have hγ₂_pos : 0 < γ₂ := by
    have hα_lt1 : α < 1 := (div_lt_one h2r1_pos).mpr (by linarith)
    dsimp [γ₂]
    have : 0 < (1 - α) / (r : ℝ) := div_pos (by linarith) hr_pos
    linarith [show 1 / (r : ℝ) - α / (r : ℝ) = (1 - α) / (r : ℝ) by ring]
  let G₁ : ℝ := (2 : ℝ) ^ γ₁ / ((2 : ℝ) ^ γ₁ - 1)
  let G₂ : ℝ := (2 : ℝ) ^ γ₂ / ((2 : ℝ) ^ γ₂ - 1)
  have hG₁_pos : 0 < G₁ :=
    div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ₁_pos))
  have hG₂_pos : 0 < G₂ :=
    div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ₂_pos))
  let X₀ : ℝ := max 4 ((4 * K₀) ^ (((r : ℝ) + 1) / (r : ℝ)))
  have hX₀_ge1 : 1 ≤ X₀ := le_trans (by norm_num) (le_max_left _ _)
  let K : ℝ := C * (2 + 2 * C_sw * (G₁ + G₂)) + 1
  refine ⟨X₀, hX₀_ge1, K, by positivity, fun h hh x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := hX₀_ge1.trans hx
  have hx0 : 0 < x := by linarith
  let B : ℝ := x ^ (1 / ((r : ℝ) + 1))
  have hB0 : 0 < B := Real.rpow_pos_of_pos hx0 _
  have h4K₀B : 4 * K₀ * B ≤ x := by
    have hx_ge_pow : (4 * K₀) ^ (((r : ℝ) + 1) / (r : ℝ)) ≤ x := (le_max_right _ _).trans hx
    have hpow := Real.rpow_le_rpow (by positivity) hx_ge_pow
      (show 0 ≤ (r : ℝ) / ((r : ℝ) + 1) by positivity)
    rw [← Real.rpow_mul (by positivity),
      show (((r : ℝ) + 1) / (r : ℝ)) * ((r : ℝ) / ((r : ℝ) + 1)) = 1 by
        field_simp [hr_pos.ne', (show (r : ℝ) + 1 ≠ 0 by linarith)],
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hB0.le
    have hx_eq : x ^ ((r : ℝ) / ((r : ℝ) + 1)) * B = x := by
      dsimp [B]; rw [← Real.rpow_add hx0,
        show (r : ℝ) / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1) = 1 by
          field_simp [(show (r : ℝ) + 1 ≠ 0 by linarith)],
        Real.rpow_one]
    linarith
  have hB_le_x : 2 * B ≤ x := by nlinarith
  let w : ℕ → ℝ := fun n ↦ (x / (n : ℝ)) ^ (α / (r : ℝ))
  have hstep1 : ‖floorClosedTruncSum (powerSupported r h) x B‖ ≤
      C * (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) +
        C * |∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ)))| +
        C * |∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))| := by
    rw [floorClosedTruncSum_def]
    have hpt : ∀ n ∈ Finset.Icc 1 ⌊B⌋₊,
        ‖powerSupported r h ⌊x / (n : ℝ)⌋₊‖ ≤
          C * (w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ))) -
            w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ))) +
            w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnB : (n : ℝ) ≤ B :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hB0.le)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hu2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by nlinarith)
      have hu1_nn : 0 ≤ x / (n : ℝ) - 1 := by linarith
      have h1 := norm_powerSupported_floor_le_floor_diff hr1 hα_pos.le hC h hh
        (by linarith : 1 ≤ x / (n : ℝ))
      rw [floor_nat_sub_eq_periodicBernoulli (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg hu1_nn _)] at h1
      simpa only [w, mul_assoc, mul_sub, mul_add] using h1
    have hsum1 : ‖∑ n ∈ Finset.Icc 1 ⌊B⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊‖ ≤
        C * ((∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
            w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) -
          (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
            w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ)))) +
          (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
            w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ))))) := by
      calc ‖∑ n ∈ Finset.Icc 1 ⌊B⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, ‖powerSupported r h ⌊x / (n : ℝ)⌋₊‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
              C * (w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ))) -
                w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ))) +
                w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) :=
            Finset.sum_le_sum hpt
        _ = C * ((∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
              w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) -
            (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
              w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ)))) +
            (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
              w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ))))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hneg_le := neg_le_abs (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
      w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ))))
    have hpos_le := le_abs_self (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
      w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ))))
    have hcomb := mul_le_mul_of_nonneg_left (by linarith :
      (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) -
        (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ)))) +
        (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) ≤
      (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) +
        |∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ)))| +
        |∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
          w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))|) hC
    linarith [hsum1.trans hcomb]
  have hmain_le := dual_main_term_le hr hx1 hB_le_x
  have hs0 := dual_sawtooth_sum_le hr hpair hlam hCsw hsw_raw hmon_inv hx1 h4K₀B hK₀_pos
    le_rfl zero_le_one
  have hs1 := dual_sawtooth_sum_le hr hpair hlam hCsw hsw_raw hmon_inv hx1 h4K₀B hK₀_pos
    zero_le_one le_rfl
  have hs0' : |∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
      w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ)))| ≤
      (1 / 2 + C_sw * (G₁ + G₂)) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
    simpa only [w, B, α, sub_zero] using hs0
  have hE_nn : 0 ≤ x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α := by positivity
  have hmain_le' : ∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
      w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ))) ≤
      x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α :=
    hmain_le.trans (le_add_of_nonneg_left (by positivity))
  have hcomb : C * (∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
        w n * ((x / (n : ℝ)) ^ (1 / (r : ℝ)) - (x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))) +
      C * |∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
        w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ)) ^ (1 / (r : ℝ)))| +
      C * |∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
        w n * Asymptotics.periodicBernoulli 1 ((x / (n : ℝ) - 1) ^ (1 / (r : ℝ)))| ≤
      (C * (2 + 2 * C_sw * (G₁ + G₂))) * (x ^ (α / ((r : ℝ) + 1) + κ / (κ + 1)) + x ^ α) := by
    have h1 := mul_le_mul_of_nonneg_left hmain_le' hC
    have h2 := mul_le_mul_of_nonneg_left hs0' hC
    have h3 := mul_le_mul_of_nonneg_left hs1 hC
    linarith
  have hK_le : C * (2 + 2 * C_sw * (G₁ + G₂)) ≤ K := by dsimp [K]; linarith
  exact (hstep1.trans hcomb).trans (mul_le_mul_of_nonneg_right hK_le hE_nn)

end DualSawtoothMain

end Papers.arxiv_2208_05589
