module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11213.ThresholdFunctions
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Stochastic Dominance of Epoch Service Distributions in $\epsilon$ and $K$

This module establishes strict stochastic dominance results for the negative-binomial–Erlang epoch
service-time mixture arising in Sections IV–V of Banawan, Arafa, and Seddik, *"Timely Multi-Process
Estimation with Erasures"* (`arXiv:2209.11213v1`):

1. **Negative-Binomial Stochastic Dominance**:
   `strictAntiOn_tsum_negBinomWeight_eps`, `strictMonoOn_tsum_negBinomWeight_eps`,
   `tsum_negBinomWeight_succ_lt`, and `tsum_negBinomWeight_lt_succ` for strictly monotone, linearly
   bounded sequences under the shifted negative-binomial trial-count distribution.
2. **Parameter Monotonicity of $H(\tau)$ and $H^{-1}(y)$**:
   `strictAntiOn_epochWaitH_eps`, `epochWaitH_succ_lt`, `strictMonoOn_epochWaitHInv_eps`, and
   `epochWaitHInv_lt_succ`.
3. **Parameter Monotonicity of $F_k(\tau)$**:
   `erlangLaplaceTerm_succ_lt`, `strictAntiOn_epochLaplaceF_eps`, and `epochLaplaceF_succ_lt`.

## Main declarations

* `Papers.arxiv_2209_11213.strictAntiOn_tsum_negBinomWeight_eps`,
  `Papers.arxiv_2209_11213.strictMonoOn_tsum_negBinomWeight_eps`: strict monotonicity of
  negative-binomial expectations in $\epsilon \in [0, 1)$.
* `Papers.arxiv_2209_11213.tsum_negBinomWeight_succ_lt`,
  `Papers.arxiv_2209_11213.tsum_negBinomWeight_lt_succ`: strict monotonicity of
  negative-binomial expectations in the number of processes $K \ge 1$.
* `Papers.arxiv_2209_11213.strictAntiOn_epochWaitH_eps`,
  `Papers.arxiv_2209_11213.epochWaitH_succ_lt`,
  `Papers.arxiv_2209_11213.strictMonoOn_epochWaitHInv_eps`,
  `Papers.arxiv_2209_11213.epochWaitHInv_lt_succ`: strict monotonicity of $H$ and $H^{-1}$ in
  $\epsilon$ and $K$.
* `Papers.arxiv_2209_11213.strictAntiOn_epochLaplaceF_eps`,
  `Papers.arxiv_2209_11213.epochLaplaceF_succ_lt`: strict monotonicity of $F_k$ in $\epsilon$ and
  $K$.

## Source correspondence

* Section V comparative statics (lines 285–302): parameter monotonicity of $H(\tau)$, $H^{-1}(y)$,
  and $F_k(\tau)$ in $\epsilon$ and $K$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Combinatorial & Power-Series Helpers -/

private theorem choose_succ_mul_eq {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (Nat.choose (n + K) (K - 1) : ℝ) =
      (K : ℝ) * (Nat.choose (n + K) K : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  simp only [Nat.add_sub_cancel]
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := n + (m + 1)) (k := m) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := n + (m + 1)) (k := m + 1) (by omega)
  have hsub1 : n + (m + 1) - m = n + 1 := by omega
  have hsub2 : n + (m + 1) - (m + 1) = n := by omega
  rw [hsub1, Nat.factorial_succ n] at h1
  rw [hsub2, Nat.factorial_succ m] at h2
  have h1R : ((n + (m + 1)).choose m : ℝ) * (m.factorial : ℝ) *
      (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) = ((n + (m + 1)).factorial : ℝ) := by
    exact_mod_cast h1
  have h2R : ((n + (m + 1)).choose (m + 1) : ℝ) *
      (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * (n.factorial : ℝ) =
      ((n + (m + 1)).factorial : ℝ) := by
    exact_mod_cast h2
  have hdenom : (m.factorial : ℝ) * (n.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  apply mul_right_cancel₀ hdenom
  linarith

private theorem choose_pascal_shift {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    Nat.choose (n + K - 1) K + Nat.choose (n + K - 1) (K - 1) = Nat.choose (n + K) K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have h1 : n + (m + 1) - 1 = n + m := by omega
  have h2 : n + (m + 1) = (n + m) + 1 := by omega
  rw [h1, h2, Nat.add_sub_cancel, add_comm, Nat.choose_succ_succ]

private theorem sum_range_choose_hockey {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Nat.choose (j + K - 1) (K - 1) = Nat.choose (n + K) K := by
  induction n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := choose_pascal_shift hK (m + 1)
    have h1 : m + 1 + K - 1 = m + K := by omega
    rw [h1] at h ⊢
    exact h

private theorem summable_choose_mul_pow_linear {K : ℕ} {r : ℝ}
    (hK : 1 ≤ K) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℕ ↦
      (Nat.choose (n + K - 1) (K - 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_mul_negBinomWeight hK hr₀ hr₁).mul_left (1 / (1 - r) ^ K))
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + K : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hrew : (1 / (1 - r) ^ K) * (((n + K : ℕ) : ℝ) * negBinomWeight K r n) =
      (Nat.choose (n + K - 1) (K - 1) : ℝ) * ((n + K : ℕ) : ℝ) * r ^ n := by
    rw [negBinomWeight_def]
    field_simp [h1r.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) (pow_nonneg hr₀ n)

private theorem summable_choose_mul_pow_quad {K : ℕ} {r : ℝ}
    (hK : 1 ≤ K) (hr₀ : 0 < r) (hr₁ : r < 1) :
    Summable (fun n : ℕ ↦
      (Nat.choose (n + K - 1) (K - 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n : ℝ) * r ^ (n - 1)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hK1 : 1 ≤ K + 1 := Nat.le_add_right_of_le hK
  have hsum2 := (summable_mul_negBinomWeight hK1 hr₀.le hr₁).mul_left
    ((K : ℝ) / ((1 - r) ^ (K + 1) * r))
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum2
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg K) (mul_nonneg (pow_nonneg h1r.le _) hr₀.le))
      (mul_nonneg (Nat.cast_nonneg _) (negBinomWeight_nonneg hr₀.le hr₁ 0))
  | succ m =>
    have hpow : r ^ (m + 1) = r * r ^ m := by rw [pow_succ']
    have hsub : m + 1 + (K + 1) - 1 = m + 1 + K := by omega
    have hrew : ((K : ℝ) / ((1 - r) ^ (K + 1) * r)) *
        (((m + 1 + (K + 1) : ℕ) : ℝ) * negBinomWeight (K + 1) r (m + 1)) =
        (((m + 1 + (K + 1) : ℕ) : ℝ) * (K : ℝ) * (Nat.choose (m + 1 + K) K : ℝ)) * r ^ m := by
      rw [negBinomWeight_def, Nat.add_sub_cancel, hsub, hpow]
      field_simp [h1r.ne', hr₀.ne']
    rw [hrew, Nat.add_sub_cancel]
    have hch : (Nat.choose (m + 1 + K - 1) (K - 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        (K : ℝ) * (Nat.choose (m + K) K : ℝ) := by
      have heq : m + 1 + K - 1 = m + K := by omega
      rw [heq, mul_comm]
      exact choose_succ_mul_eq hK m
    have hch_le : (Nat.choose (m + K) K : ℝ) ≤ (Nat.choose (m + 1 + K) K : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose K (by omega))
    have hlin_le : ((m + 1 + 1 : ℕ) : ℝ) ≤ ((m + 1 + (K + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    calc (Nat.choose (m + 1 + K - 1) (K - 1) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) *
            ((m + 1 : ℕ) : ℝ) * r ^ m
        = ((m + 1 + 1 : ℕ) : ℝ) *
            ((Nat.choose (m + 1 + K - 1) (K - 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * r ^ m := by ring
      _ = ((m + 1 + 1 : ℕ) : ℝ) * ((K : ℝ) * (Nat.choose (m + K) K : ℝ)) * r ^ m := by rw [hch]
      _ ≤ ((m + 1 + (K + 1) : ℕ) : ℝ) * ((K : ℝ) * (Nat.choose (m + 1 + K) K : ℝ)) * r ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₀.le m)
            exact mul_le_mul hlin_le
              (mul_le_mul_of_nonneg_left hch_le (Nat.cast_nonneg K))
              (by positivity) (by positivity)
      _ = (((m + 1 + (K + 1) : ℕ) : ℝ) * (K : ℝ) * (Nat.choose (m + 1 + K) K : ℝ)) * r ^ m := by
            ring

/-! ### 2. Negative-Binomial Stochastic Dominance in $\epsilon$ and $K$ -/

/-- Strict stochastic dominance in the erasure probability $\epsilon \in [0, 1)$: for any strictly
decreasing, linearly bounded sequence $a : \mathbb{N} \to \mathbb{R}$, the negative-binomial
expectation $\epsilon \mapsto \sum_{n=0}^\infty p_{K, \epsilon}(n + K)\, a(n)$ is strictly
decreasing on $[0, 1)$. -/
theorem strictAntiOn_tsum_negBinomWeight_eps {K : ℕ} (hK : 1 ≤ K) {a : ℕ → ℝ}
    (hdec : ∀ n : ℕ, a (n + 1) < a n)
    (hbound : ∃ C ≥ 0, ∀ n : ℕ, |a n| ≤ C * ((n + 1 : ℕ) : ℝ)) :
    StrictAntiOn (fun ε : ℝ ↦ ∑' n : ℕ, negBinomWeight K ε n * a n) (Set.Ico 0 1) := by
  obtain ⟨C, hC, ha_le⟩ := hbound
  intro ε₁ hε₁ ε₂ hε₂ hlt
  let r : ℝ := (ε₂ + 1) / 2
  have hr₀ : 0 < r := by dsimp [r]; linarith [hε₁.1]
  have hr₁ : r < 1 := by dsimp [r]; linarith [hε₂.2]
  have hε₂_lt_r : ε₂ < r := by dsimp [r]; linarith [hε₂.2]
  let c : ℕ → ℝ := fun n ↦ (Nat.choose (n + K - 1) (K - 1) : ℝ) * a n
  let g : ℝ → ℝ := fun ε ↦ ∑' n : ℕ, c n * ε ^ n
  let F : ℝ → ℝ := fun ε ↦ (1 - ε) ^ K * g ε
  have hF_eq : ∀ ε ∈ Set.Icc (0 : ℝ) ε₂,
      (∑' n : ℕ, negBinomWeight K ε n * a n) = F ε := fun ε _ ↦ by
    dsimp [F, g, c]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [negBinomWeight_def]; ring
  have hsum_g : ∀ ε ∈ Set.Ioo (-r) r, Summable (fun n : ℕ ↦ c n * ε ^ n) := fun ε hε ↦ by
    refine Summable.of_norm_bounded (g := fun n ↦
      C * ((Nat.choose (n + K - 1) (K - 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n))
      ((summable_choose_mul_pow_linear hK hr₀.le hr₁).mul_left C) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hεr : |ε| ≤ r := le_of_lt (abs_lt.mpr hε)
    calc (Nat.choose (n + K - 1) (K - 1) : ℝ) * |a n| * |ε| ^ n
        ≤ (Nat.choose (n + K - 1) (K - 1) : ℝ) * (C * ((n + 1 : ℕ) : ℝ)) * r ^ n := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (ha_le n) (Nat.cast_nonneg _))
            (pow_le_pow_left₀ (abs_nonneg ε) hεr n) (pow_nonneg (abs_nonneg ε) n) (by positivity)
      _ = C * ((Nat.choose (n + K - 1) (K - 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
  have hderiv_g : ∀ ε ∈ Set.Ioo (-r) r,
      HasDerivAt g (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1))) ε := fun ε hε ↦ by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun n ↦ C * ((Nat.choose (n + K - 1) (K - 1) : ℝ) *
        ((n + 1 : ℕ) : ℝ) * (n : ℝ) * r ^ (n - 1)))
      (t := Set.Ioo (-r) r)
      (g := fun n y ↦ c n * y ^ n)
      (g' := fun n y ↦ c n * ((n : ℝ) * y ^ (n - 1)))
      (y₀ := 0) ((summable_choose_mul_pow_quad hK hr₀ hr₁).mul_left C)
      isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (c n))
      (fun n y hy ↦ by
        dsimp [c]
        rw [abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (a := (Nat.choose (n + K - 1) (K - 1) : ℝ)) (Nat.cast_nonneg _),
          abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
        have hyr : |y| ≤ r := le_of_lt (abs_lt.mpr hy)
        calc (Nat.choose (n + K - 1) (K - 1) : ℝ) * |a n| * ((n : ℝ) * |y| ^ (n - 1))
            ≤ (Nat.choose (n + K - 1) (K - 1) : ℝ) * (C * ((n + 1 : ℕ) : ℝ)) *
                ((n : ℝ) * r ^ (n - 1)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (ha_le n) (Nat.cast_nonneg _))
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyr (n - 1))
                  (Nat.cast_nonneg n)) (by positivity) (by positivity)
          _ = C * ((Nat.choose (n + K - 1) (K - 1) : ℝ) *
                ((n + 1 : ℕ) : ℝ) * (n : ℝ) * r ^ (n - 1)) := by ring)
      ⟨by linarith, hr₀⟩ (hsum_g 0 ⟨by linarith, hr₀⟩) hε
  have hderiv_F : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₂,
      HasDerivAt F (K * (1 - ε) ^ (K - 1) *
        ∑' n : ℕ, (Nat.choose (n + K) K : ℝ) * (a (n + 1) - a n) * ε ^ n) ε := fun ε hε ↦ by
    have hε_in : ε ∈ Set.Ioo (-r) r := ⟨by linarith [hε.1], lt_trans hε.2 hε₂_lt_r⟩
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ K) (-(K : ℝ) * (1 - ε) ^ (K - 1)) ε := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) ε := by
        simpa using (hasDerivAt_id' ε).const_sub (1 : ℝ)
      refine ((hasDerivAt_pow K (1 - ε)).comp ε hsub).congr_deriv ?_; ring
    have hprod := hpow.mul (hderiv_g ε hε_in)
    have hsum_d : Summable (fun n : ℕ ↦ c n * ((n : ℝ) * ε ^ (n - 1))) := by
      refine Summable.of_norm_bounded (g := fun n ↦
        C * ((Nat.choose (n + K - 1) (K - 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n : ℝ) * r ^ (n - 1)))
        ((summable_choose_mul_pow_quad hK hr₀ hr₁).mul_left C) fun n ↦ ?_
      dsimp [c]
      rw [abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (a := (Nat.choose (n + K - 1) (K - 1) : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
      have hεr : |ε| ≤ r := le_of_lt (abs_lt.mpr hε_in)
      calc (Nat.choose (n + K - 1) (K - 1) : ℝ) * |a n| * ((n : ℝ) * |ε| ^ (n - 1))
          ≤ (Nat.choose (n + K - 1) (K - 1) : ℝ) * (C * ((n + 1 : ℕ) : ℝ)) *
              ((n : ℝ) * r ^ (n - 1)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (ha_le n) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg ε) hεr (n - 1))
                (Nat.cast_nonneg n)) (by positivity) (by positivity)
        _ = C * ((Nat.choose (n + K - 1) (K - 1) : ℝ) *
              ((n + 1 : ℕ) : ℝ) * (n : ℝ) * r ^ (n - 1)) := by ring
    have hshift : (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1))) =
        ∑' n : ℕ, (K : ℝ) * (Nat.choose (n + K) K : ℝ) * a (n + 1) * ε ^ n := by
      rw [hsum_d.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      refine tsum_congr fun n ↦ ?_
      dsimp [c]
      have h1 : n + 1 + K - 1 = n + K := by omega
      rw [h1]
      have hch := choose_succ_mul_eq hK n
      calc (Nat.choose (n + K) (K - 1) : ℝ) * a (n + 1) * (((n + 1 : ℕ) : ℝ) * ε ^ n)
          = (((n + 1 : ℕ) : ℝ) * (Nat.choose (n + K) (K - 1) : ℝ)) * a (n + 1) * ε ^ n := by ring
        _ = (K : ℝ) * (Nat.choose (n + K) K : ℝ) * a (n + 1) * ε ^ n := by rw [hch]
    have hsum_shift :
        Summable (fun n : ℕ ↦ (K : ℝ) * (Nat.choose (n + K) K : ℝ) * a (n + 1) * ε ^ n) := by
      have h := (summable_nat_add_iff 1).mpr hsum_d
      refine h.congr fun n ↦ ?_
      dsimp [c]
      have h1 : n + 1 + K - 1 = n + K := by omega
      rw [h1]
      have hch := choose_succ_mul_eq hK n
      calc (Nat.choose (n + K) (K - 1) : ℝ) * a (n + 1) * (((n + 1 : ℕ) : ℝ) * ε ^ n)
          = (((n + 1 : ℕ) : ℝ) * (Nat.choose (n + K) (K - 1) : ℝ)) * a (n + 1) * ε ^ n := by ring
        _ = (K : ℝ) * (Nat.choose (n + K) K : ℝ) * a (n + 1) * ε ^ n := by rw [hch]
    have hterm_eps_d : ∀ n : ℕ, ε * (c n * ((n : ℝ) * ε ^ (n - 1))) =
        (K : ℝ) * (Nat.choose (n + K - 1) K : ℝ) * a n * ε ^ n := by
      intro n
      cases n with
      | zero =>
        have hch0 : Nat.choose (K - 1) K = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
      | succ m =>
        dsimp [c]
        have h1 : m + 1 + K - 1 = m + K := by omega
        rw [h1, pow_succ']
        have hch := choose_succ_mul_eq hK m
        calc ε * ((Nat.choose (m + K) (K - 1) : ℝ) * a (m + 1) * (((m + 1 : ℕ) : ℝ) * ε ^ m))
            = (((m + 1 : ℕ) : ℝ) * (Nat.choose (m + K) (K - 1) : ℝ)) * a (m + 1) *
                (ε * ε ^ m) := by ring
          _ = (K : ℝ) * (Nat.choose (m + K) K : ℝ) * a (m + 1) * (ε * ε ^ m) := by rw [hch]
    have hsum_eps_d :
        Summable (fun n : ℕ ↦ (K : ℝ) * (Nat.choose (n + K - 1) K : ℝ) * a n * ε ^ n) :=
      (hsum_d.mul_left ε).congr hterm_eps_d
    have heps_d_eq : ε * (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1))) =
        ∑' n : ℕ, (K : ℝ) * (Nat.choose (n + K - 1) K : ℝ) * a n * ε ^ n := by
      rw [← tsum_mul_left]
      exact tsum_congr hterm_eps_d
    have hsum_Kg : Summable (fun n : ℕ ↦ (K : ℝ) * (c n * ε ^ n)) :=
      (hsum_g ε hε_in).mul_left (K : ℝ)
    have hsum_comb :
        Summable (fun n : ℕ ↦ (K : ℝ) * (Nat.choose (n + K) K : ℝ) * a n * ε ^ n) := by
      refine (hsum_eps_d.add hsum_Kg).congr fun n ↦ ?_
      dsimp [c]
      have hp : (Nat.choose (n + K - 1) K : ℝ) + (Nat.choose (n + K - 1) (K - 1) : ℝ) =
          (Nat.choose (n + K) K : ℝ) := by exact_mod_cast choose_pascal_shift hK n
      calc (K : ℝ) * (Nat.choose (n + K - 1) K : ℝ) * a n * ε ^ n +
            (K : ℝ) * ((Nat.choose (n + K - 1) (K - 1) : ℝ) * a n * ε ^ n)
          = (K : ℝ) * ((Nat.choose (n + K - 1) K : ℝ) +
              (Nat.choose (n + K - 1) (K - 1) : ℝ)) * a n * ε ^ n := by ring
        _ = (K : ℝ) * (Nat.choose (n + K) K : ℝ) * a n * ε ^ n := by rw [hp]
    refine hprod.congr_deriv ?_
    have hpow_split : (1 - ε) ^ K = (1 - ε) ^ (K - 1) * (1 - ε) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
      simp [pow_succ]
    rw [hpow_split]
    have hinner : (1 - ε) * (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1))) - (K : ℝ) * g ε =
        (K : ℝ) * ∑' n : ℕ, (Nat.choose (n + K) K : ℝ) * (a (n + 1) - a n) * ε ^ n := by
      have h1 : (1 - ε) * (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1))) - (K : ℝ) * g ε =
          (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1))) -
            (ε * (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1))) + (K : ℝ) * g ε) := by ring
      rw [h1, heps_d_eq, hshift]
      have hKg : (K : ℝ) * g ε = ∑' n : ℕ, (K : ℝ) * (c n * ε ^ n) := by
        dsimp [g]; rw [tsum_mul_left]
      rw [hKg, ← hsum_eps_d.tsum_add hsum_Kg]
      have hcomb_eq : (∑' n : ℕ, ((K : ℝ) * (Nat.choose (n + K - 1) K : ℝ) * a n * ε ^ n +
          (K : ℝ) * (c n * ε ^ n))) =
          ∑' n : ℕ, (K : ℝ) * (Nat.choose (n + K) K : ℝ) * a n * ε ^ n := by
        refine tsum_congr fun n ↦ ?_
        dsimp [c]
        have hp : (Nat.choose (n + K - 1) K : ℝ) + (Nat.choose (n + K - 1) (K - 1) : ℝ) =
            (Nat.choose (n + K) K : ℝ) := by exact_mod_cast choose_pascal_shift hK n
        calc (K : ℝ) * (Nat.choose (n + K - 1) K : ℝ) * a n * ε ^ n +
              (K : ℝ) * ((Nat.choose (n + K - 1) (K - 1) : ℝ) * a n * ε ^ n)
            = (K : ℝ) * ((Nat.choose (n + K - 1) K : ℝ) +
                (Nat.choose (n + K - 1) (K - 1) : ℝ)) * a n * ε ^ n := by ring
          _ = (K : ℝ) * (Nat.choose (n + K) K : ℝ) * a n * ε ^ n := by rw [hp]
      rw [hcomb_eq, ← hsum_shift.tsum_sub hsum_comb, ← tsum_mul_left]
      refine tsum_congr fun n ↦ by ring
    calc -(K : ℝ) * (1 - ε) ^ (K - 1) * g ε +
          (1 - ε) ^ (K - 1) * (1 - ε) * (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1)))
        = (1 - ε) ^ (K - 1) *
            ((1 - ε) * (∑' n : ℕ, c n * ((n : ℝ) * ε ^ (n - 1))) - (K : ℝ) * g ε) := by ring
      _ = (1 - ε) ^ (K - 1) *
            ((K : ℝ) * ∑' n : ℕ, (Nat.choose (n + K) K : ℝ) * (a (n + 1) - a n) * ε ^ n) := by
          rw [hinner]
      _ = (K : ℝ) * (1 - ε) ^ (K - 1) *
            ∑' n : ℕ, (Nat.choose (n + K) K : ℝ) * (a (n + 1) - a n) * ε ^ n := by ring
  have hcont_F : ContinuousOn F (Set.Icc 0 ε₂) := by
    intro ε hε
    have hε_in : ε ∈ Set.Ioo (-r) r := ⟨by linarith [hε.1], lt_of_le_of_lt hε.2 hε₂_lt_r⟩
    have hdg := (hderiv_g ε hε_in).continuousAt
    exact (((continuous_const.sub continuous_id).pow K).continuousAt.mul hdg).continuousWithinAt
  have hanti : StrictAntiOn F (Set.Icc 0 ε₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε₂) hcont_F fun ε hε ↦ ?_
    rw [interior_Icc] at hε
    rw [(hderiv_F ε hε).deriv]
    have hpref : 0 < (K : ℝ) * (1 - ε) ^ (K - 1) :=
      mul_pos (Nat.cast_pos.mpr hK) (pow_pos (by linarith [hε.2, hε₂.2]) _)
    refine mul_neg_of_pos_of_neg hpref ?_
    have hsum_neg :
        Summable (fun n : ℕ ↦ (Nat.choose (n + K) K : ℝ) * (a (n + 1) - a n) * ε ^ n) := by
      have hK1 : 1 ≤ K + 1 := Nat.le_add_right_of_le hK
      have hε_lt1 : ε < 1 := lt_trans hε.2 hε₂.2
      refine Summable.of_norm_bounded (g := fun n ↦
        (3 * C) * ((Nat.choose (n + (K + 1) - 1) ((K + 1) - 1) : ℝ) *
          ((n + 1 : ℕ) : ℝ) * ε ^ n))
        ((summable_choose_mul_pow_linear hK1 hε.1.le hε_lt1).mul_left (3 * C)) fun n ↦ ?_
      have hsub : n + (K + 1) - 1 = n + K := by omega
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg hε.1.le n), hsub, Nat.add_sub_cancel]
      have hdiff : |a (n + 1) - a n| ≤ 3 * C * ((n + 1 : ℕ) : ℝ) := by
        have h1 := ha_le (n + 1); have h2 := ha_le n
        have htri : |a (n + 1) - a n| ≤ |a (n + 1)| + |a n| := abs_sub _ _
        have hn2 : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      calc (Nat.choose (n + K) K : ℝ) * |a (n + 1) - a n| * ε ^ n
          ≤ (Nat.choose (n + K) K : ℝ) * (3 * C * ((n + 1 : ℕ) : ℝ)) * ε ^ n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)) (pow_nonneg hε.1.le n)
        _ = 3 * C * ((Nat.choose (n + K) K : ℝ) * ((n + 1 : ℕ) : ℝ) * ε ^ n) := by ring
    have hlt_zero := hsum_neg.tsum_lt_tsum (i := 0)
      (g := fun _ : ℕ ↦ (0 : ℝ))
      (fun n ↦ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (hdec n).le))
        (pow_nonneg hε.1.le n))
      (by
        simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one]
        exact sub_neg.mpr (hdec 0))
      summable_zero
    simpa only [tsum_zero] using hlt_zero
  dsimp only
  rw [hF_eq ε₁ ⟨hε₁.1, hlt.le⟩, hF_eq ε₂ ⟨hε₂.1, le_rfl⟩]
  exact hanti ⟨hε₁.1, hlt.le⟩ ⟨hε₂.1, le_rfl⟩ hlt

/-- Strict stochastic dominance in $\epsilon \in [0, 1)$ for strictly increasing, linearly bounded
sequences: $\epsilon \mapsto \sum_{n=0}^\infty p_{K, \epsilon}(n + K)\, a(n)$ is strictly
increasing on $[0, 1)$. -/
theorem strictMonoOn_tsum_negBinomWeight_eps {K : ℕ} (hK : 1 ≤ K) {a : ℕ → ℝ}
    (hinc : ∀ n : ℕ, a n < a (n + 1))
    (hbound : ∃ C ≥ 0, ∀ n : ℕ, |a n| ≤ C * ((n + 1 : ℕ) : ℝ)) :
    StrictMonoOn (fun ε : ℝ ↦ ∑' n : ℕ, negBinomWeight K ε n * a n) (Set.Ico 0 1) := by
  obtain ⟨C, hC, ha⟩ := hbound
  have hanti := strictAntiOn_tsum_negBinomWeight_eps hK (a := fun n ↦ -a n)
    (fun n ↦ neg_lt_neg (hinc n))
    ⟨C, hC, fun n ↦ by simpa only [abs_neg] using ha n⟩
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have h := hanti hε₁ hε₂ hlt
  dsimp only at h ⊢
  simp_rw [mul_neg, tsum_neg] at h
  linarith

/-- Strict stochastic dominance in the number of processes $K \ge 1$: for any strictly decreasing,
linearly bounded sequence $I : \mathbb{N} \to \mathbb{R}$, increasing $K$ to $K + 1$ strictly
decreases the negative-binomial expectation $\sum_{n=0}^\infty p_{K, \epsilon}(n + K)\, I(n + K)$.
-/
theorem tsum_negBinomWeight_succ_lt {K : ℕ} {ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {I : ℕ → ℝ}
    (hdec : ∀ ρ : ℕ, K ≤ ρ → I (ρ + 1) < I ρ)
    (hbound : ∃ C ≥ 0, ∀ ρ : ℕ, |I ρ| ≤ C * ((ρ + 1 : ℕ) : ℝ)) :
    (∑' n : ℕ, negBinomWeight (K + 1) ε n * I (n + (K + 1))) <
      ∑' n : ℕ, negBinomWeight K ε n * I (n + K) := by
  obtain ⟨C, hC, hI_le⟩ := hbound
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hanti_I : ∀ j m : ℕ, I (j + m + (K + 1)) < I (j + K) := by
    intro j m
    induction m with
    | zero =>
      simpa only [add_zero, add_assoc] using hdec (j + K) (Nat.le_add_left K j)
    | succ m ih =>
      have hstep : I (j + (m + 1) + (K + 1)) < I (j + m + (K + 1)) := by
        have heq : j + (m + 1) + (K + 1) = (j + m + (K + 1)) + 1 := by omega
        rw [heq]
        exact hdec (j + m + (K + 1)) (by omega)
      exact lt_trans hstep ih
  let F : ℕ × ℕ → ℝ := fun p ↦
    negBinomWeight K ε p.1 * ((1 - ε) * ε ^ p.2) * I (p.1 + p.2 + (K + 1))
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦
      C * (negBinomWeight K ε p.1 * ((1 - ε) * ε ^ p.2) *
        (((p.1 + K : ℕ) : ℝ) + ((p.2 + 2 : ℕ) : ℝ)))) ?_ fun p ↦ ?_
    · have hsum_p1 : Summable (fun j : ℕ ↦ negBinomWeight K ε j * ((j + K : ℕ) : ℝ)) :=
        (summable_mul_negBinomWeight hK hε₀ hε₁).congr fun j ↦ mul_comm _ _
      have hsum_g0 : Summable (fun m : ℕ ↦ (1 - ε) * ε ^ m) :=
        (hasSum_geometric_of_lt_one hε₀ hε₁).summable.mul_left (1 - ε)
      have hsum_g1 : Summable (fun m : ℕ ↦ ((1 - ε) * ε ^ m) * ((m + 2 : ℕ) : ℝ)) := by
        have h1 := (summable_mul_negBinomWeight (K := 1) le_rfl hε₀ hε₁)
        have h0 := summable_negBinomWeight (K := 1) le_rfl hε₀ hε₁
        refine (h1.add h0).congr fun m ↦ ?_
        simp only [negBinomWeight_def, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
          one_mul, pow_one]
        push_cast; ring
      have hprod1 := hsum_p1.mul_of_nonneg hsum_g0
        (fun j ↦ mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ j) (Nat.cast_nonneg _))
        (fun m ↦ mul_nonneg h1ε.le (pow_nonneg hε₀ m))
      have hprod2 := (summable_negBinomWeight hK hε₀ hε₁).mul_of_nonneg hsum_g1
        (negBinomWeight_nonneg hε₀ hε₁)
        (fun m ↦ mul_nonneg (mul_nonneg h1ε.le (pow_nonneg hε₀ m)) (Nat.cast_nonneg _))
      refine ((hprod1.add hprod2).mul_left C).congr fun p ↦ by ring
    · dsimp [F]
      rw [abs_mul, abs_of_nonneg
        (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ p.1) (mul_nonneg h1ε.le (pow_nonneg hε₀ p.2)))]
      have hb := hI_le (p.1 + p.2 + (K + 1))
      have hcast : ((p.1 + p.2 + (K + 1) + 1 : ℕ) : ℝ) =
          ((p.1 + K : ℕ) : ℝ) + ((p.2 + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hb
      calc negBinomWeight K ε p.1 * ((1 - ε) * ε ^ p.2) * |I (p.1 + p.2 + (K + 1))|
          ≤ negBinomWeight K ε p.1 * ((1 - ε) * ε ^ p.2) *
              (C * (((p.1 + K : ℕ) : ℝ) + ((p.2 + 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hb
              (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ p.1)
                (mul_nonneg h1ε.le (pow_nonneg hε₀ p.2)))
        _ = C * (negBinomWeight K ε p.1 * ((1 - ε) * ε ^ p.2) *
              (((p.1 + K : ℕ) : ℝ) + ((p.2 + 2 : ℕ) : ℝ))) := by ring
  have hfiber : (∑' n : ℕ, negBinomWeight (K + 1) ε n * I (n + (K + 1))) = ∑' p : ℕ × ℕ, F p := by
    have hfib := (hF_sum.hasSum.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 + p.2)).tsum_eq
    rw [← hfib]
    refine tsum_congr fun n ↦ ?_
    let e : Fin (n + 1) ≃ (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n} :=
      { toFun := fun j ↦ ⟨(j.1, n - j.1), by
          change j.1 + (n - j.1) = n
          omega⟩
        invFun := fun p ↦ ⟨p.1.1, by
          have hp : p.1.1 + p.1.2 = n := p.2
          omega⟩
        left_inv := fun j ↦ by ext; rfl
        right_inv := fun p ↦ by
          ext
          · rfl
          · have hp : p.1.1 + p.1.2 = n := p.2
            dsimp; omega }
    rw [← e.tsum_eq, tsum_fintype]
    change _ = ∑ j : Fin (n + 1), F (j.1, n - j.1)
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ F (j, n - j))]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        F (j, n - j) =
          (Nat.choose (j + K - 1) (K - 1) : ℝ) *
            (ε ^ n * (1 - ε) ^ (K + 1) * I (n + (K + 1))) := by
      intro j hj
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [F]
      rw [Nat.add_sub_of_le hjle, negBinomWeight_def, pow_succ (1 - ε) K]
      have hpow : ε ^ j * ε ^ (n - j) = ε ^ n := by rw [← pow_add, Nat.add_sub_of_le hjle]
      calc (Nat.choose (j + K - 1) (K - 1) : ℝ) * ε ^ j * (1 - ε) ^ K *
              ((1 - ε) * ε ^ (n - j)) * I (n + (K + 1))
          = (Nat.choose (j + K - 1) (K - 1) : ℝ) *
              ((ε ^ j * ε ^ (n - j)) * ((1 - ε) ^ K * (1 - ε)) * I (n + (K + 1))) := by ring
        _ = (Nat.choose (j + K - 1) (K - 1) : ℝ) *
              (ε ^ n * ((1 - ε) ^ K * (1 - ε)) * I (n + (K + 1))) := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hhock : (∑ j ∈ Finset.range (n + 1), (Nat.choose (j + K - 1) (K - 1) : ℝ)) =
        (Nat.choose (n + K) K : ℝ) := by exact_mod_cast sum_range_choose_hockey hK n
    have hsubn : n + (K + 1) - 1 = n + K := by omega
    rw [hhock, negBinomWeight_def, hsubn, Nat.add_sub_cancel]
    ring
  have hhas_outer : HasSum (fun j : ℕ ↦ ∑' m : ℕ, F (j, m)) (∑' p : ℕ × ℕ, F p) :=
    hF_sum.hasSum.prod_fiberwise fun j ↦ (hF_sum.prod_factor j).hasSum
  rw [hfiber, ← hhas_outer.tsum_eq]
  have hsum_lhs : Summable (fun j : ℕ ↦ ∑' m : ℕ, F (j, m)) := hhas_outer.summable
  have hsum_rhs : Summable (fun j : ℕ ↦ negBinomWeight K ε j * I (j + K)) := by
    refine Summable.of_norm_bounded (g := fun j ↦
      C * (negBinomWeight K ε j * (((j + K : ℕ) : ℝ) + 1)))
      ((((summable_mul_negBinomWeight hK hε₀ hε₁).congr fun j ↦ mul_comm _ _).add
        (summable_negBinomWeight hK hε₀ hε₁)).congr (fun j ↦ by ring) |>.mul_left C) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negBinomWeight_nonneg hε₀ hε₁ j)]
    have hb := hI_le (j + K)
    push_cast at hb ⊢
    calc negBinomWeight K ε j * |I (j + K)|
        ≤ negBinomWeight K ε j * (C * (↑j + ↑K + 1)) :=
          mul_le_mul_of_nonneg_left hb (negBinomWeight_nonneg hε₀ hε₁ j)
      _ = C * (negBinomWeight K ε j * (↑j + ↑K + 1)) := by ring
  have hgeom_sum : HasSum (fun m : ℕ ↦ (1 - ε) * ε ^ m) 1 := by
    convert (hasSum_geometric_of_lt_one hε₀ hε₁).mul_left (1 - ε)
    exact (mul_inv_cancel₀ h1ε.ne').symm
  refine hsum_lhs.tsum_lt_tsum (i := 0) (fun j ↦ ?_) ?_ hsum_rhs
  · have hrow : Summable (fun m : ℕ ↦ F (j, m)) := hF_sum.prod_factor j
    have hconst : HasSum (fun m : ℕ ↦ negBinomWeight K ε j * ((1 - ε) * ε ^ m) * I (j + K))
        (negBinomWeight K ε j * I (j + K)) := by
      convert (hgeom_sum.mul_left (negBinomWeight K ε j)).mul_right (I (j + K)) using 1
      ring
    rw [← hconst.tsum_eq]
    refine hrow.tsum_le_tsum (fun m ↦ ?_) hconst.summable
    exact mul_le_mul_of_nonneg_left (hanti_I j m).le
      (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ j) (mul_nonneg h1ε.le (pow_nonneg hε₀ m)))
  · have hrow0 : Summable (fun m : ℕ ↦ F (0, m)) := hF_sum.prod_factor 0
    have hconst0 : HasSum (fun m : ℕ ↦ negBinomWeight K ε 0 * ((1 - ε) * ε ^ m) * I (0 + K))
        (negBinomWeight K ε 0 * I (0 + K)) := by
      convert (hgeom_sum.mul_left (negBinomWeight K ε 0)).mul_right (I (0 + K)) using 1
      ring
    rw [← hconst0.tsum_eq]
    refine hrow0.tsum_lt_tsum (i := 0) (fun m ↦ ?_) ?_ hconst0.summable
    · exact mul_le_mul_of_nonneg_left (hanti_I 0 m).le
        (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ 0) (mul_nonneg h1ε.le (pow_nonneg hε₀ m)))
    · refine mul_lt_mul_of_pos_left (hanti_I 0 0) ?_
      exact mul_pos (negBinomWeight_zero_pos hK hε₁) (by simpa using h1ε)

/-- Strict stochastic dominance in $K \ge 1$ for strictly increasing, linearly bounded sequences:
increasing $K$ to $K + 1$ strictly increases
$\sum_{n=0}^\infty p_{K, \epsilon}(n + K)\, I(n + K)$. -/
theorem tsum_negBinomWeight_lt_succ {K : ℕ} {ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {I : ℕ → ℝ}
    (hinc : ∀ ρ : ℕ, K ≤ ρ → I ρ < I (ρ + 1))
    (hbound : ∃ C ≥ 0, ∀ ρ : ℕ, |I ρ| ≤ C * ((ρ + 1 : ℕ) : ℝ)) :
    (∑' n : ℕ, negBinomWeight K ε n * I (n + K)) <
      ∑' n : ℕ, negBinomWeight (K + 1) ε n * I (n + (K + 1)) := by
  obtain ⟨C, hC, hI⟩ := hbound
  have h := tsum_negBinomWeight_succ_lt hK hε₀ hε₁ (I := fun ρ ↦ -I ρ)
    (fun ρ hρ ↦ neg_lt_neg (hinc ρ hρ))
    ⟨C, hC, fun ρ ↦ by simpa only [abs_neg] using hI ρ⟩
  simp_rw [mul_neg, tsum_neg] at h
  linarith

/-! ### 3. Parameter Monotonicity of $H(\tau)$, $H^{-1}(y)$, and $F_k(\tau)$ -/

/-- For fixed $\tau > 0$, the expected waiting function $\epsilon \mapsto H(\tau)$ is strictly
decreasing in the erasure probability $\epsilon \in [0, 1)$. -/
theorem strictAntiOn_epochWaitH_eps {K : ℕ} {μ τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hτ : 0 < τ) :
    StrictAntiOn (fun ε : ℝ ↦ epochWaitH K μ ε τ) (Set.Ico 0 1) := by
  simp_rw [epochWaitH_def]
  refine strictAntiOn_tsum_negBinomWeight_eps hK
    (fun n ↦ by
      simpa only [add_right_comm] using erlangWaitTerm_succ_lt (Nat.le_add_left_of_le hK) hμ hτ)
    ⟨τ, hτ.le, fun n ↦ ?_⟩
  rw [abs_of_nonneg (erlangWaitTerm_nonneg (Nat.le_add_left_of_le hK) hμ hτ.le)]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  calc erlangWaitTerm μ τ (n + K) ≤ τ := erlangWaitTerm_le hμ hτ.le
    _ = τ * 1 := (mul_one τ).symm
    _ ≤ τ * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 hτ.le

/-- For fixed $\tau > 0$, increasing the number of processes from $K$ to $K + 1$ strictly decreases
$H(\tau)$. -/
theorem epochWaitH_succ_lt {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 < τ) :
    epochWaitH (K + 1) μ ε τ < epochWaitH K μ ε τ := by
  rw [epochWaitH_def, epochWaitH_def]
  refine tsum_negBinomWeight_succ_lt hK hε₀ hε₁
    (I := fun ρ ↦ erlangWaitTerm μ τ ρ)
    (fun ρ hρ ↦ erlangWaitTerm_succ_lt (le_trans hK hρ) hμ hτ)
    ⟨τ + 1 / μ, by positivity, fun ρ ↦ ?_⟩
  cases ρ with
  | zero =>
    rw [erlangWaitTerm_def, Nat.cast_zero, zero_div, zero_mul, sub_zero]
    rw [abs_of_nonneg (mul_nonneg hτ.le (normIncompleteGamma_nonneg _ _))]
    have h1 := mul_le_mul_of_nonneg_left (normIncompleteGamma_le_one (μ * τ) 0) hτ.le
    simp only [mul_one] at h1 ⊢
    linarith [one_div_nonneg.mpr hμ.le]
  | succ m =>
    rw [abs_of_nonneg (erlangWaitTerm_nonneg (Nat.succ_pos m) hμ hτ.le)]
    have h1 : (1 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
    calc erlangWaitTerm μ τ (m + 1) ≤ τ := erlangWaitTerm_le hμ hτ.le
      _ ≤ (τ + 1 / μ) * 1 := by linarith [one_div_nonneg.mpr hμ.le]
      _ ≤ (τ + 1 / μ) * ((m + 1 + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-- For fixed $y > 0$, $\epsilon \mapsto H^{-1}(y)$ strictly increases with the erasure probability
$\epsilon \in [0, 1)$. -/
theorem strictMonoOn_epochWaitHInv_eps {K : ℕ} {μ y : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hy : 0 < y) :
    StrictMonoOn (fun ε : ℝ ↦ epochWaitHInv K μ ε y) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have hτ₁_pos : 0 < epochWaitHInv K μ ε₁ y := epochWaitHInv_pos hK hμ hε₁.1 hε₁.2 hy
  have hτ₂_nn : 0 ≤ epochWaitHInv K μ ε₂ y := epochWaitHInv_nonneg hK hμ hε₂.1 hε₂.2 y
  have hH_lt : epochWaitH K μ ε₂ (epochWaitHInv K μ ε₁ y) <
      epochWaitH K μ ε₂ (epochWaitHInv K μ ε₂ y) := by
    calc epochWaitH K μ ε₂ (epochWaitHInv K μ ε₁ y)
        < epochWaitH K μ ε₁ (epochWaitHInv K μ ε₁ y) :=
          strictAntiOn_epochWaitH_eps hK hμ hτ₁_pos hε₁ hε₂ hlt
      _ = y := epochWaitH_epochWaitHInv hK hμ hε₁.1 hε₁.2 hy.le
      _ = epochWaitH K μ ε₂ (epochWaitHInv K μ ε₂ y) :=
          (epochWaitH_epochWaitHInv hK hμ hε₂.1 hε₂.2 hy.le).symm
  exact (strictMonoOn_epochWaitH hK hμ hε₂.1 hε₂.2).lt_iff_lt hτ₁_pos.le hτ₂_nn |>.mp hH_lt

/-- For fixed $y > 0$, increasing the number of processes from $K$ to $K + 1$ strictly increases
$H^{-1}(y)$. -/
theorem epochWaitHInv_lt_succ {K : ℕ} {μ ε y : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hy : 0 < y) :
    epochWaitHInv K μ ε y < epochWaitHInv (K + 1) μ ε y := by
  have hK1 : 1 ≤ K + 1 := Nat.le_add_right_of_le hK
  have hτ₁_pos : 0 < epochWaitHInv K μ ε y := epochWaitHInv_pos hK hμ hε₀ hε₁ hy
  have hτ₂_nn : 0 ≤ epochWaitHInv (K + 1) μ ε y := epochWaitHInv_nonneg hK1 hμ hε₀ hε₁ y
  have hH_lt : epochWaitH (K + 1) μ ε (epochWaitHInv K μ ε y) <
      epochWaitH (K + 1) μ ε (epochWaitHInv (K + 1) μ ε y) := by
    calc epochWaitH (K + 1) μ ε (epochWaitHInv K μ ε y)
        < epochWaitH K μ ε (epochWaitHInv K μ ε y) :=
          epochWaitH_succ_lt hK hμ hε₀ hε₁ hτ₁_pos
      _ = y := epochWaitH_epochWaitHInv hK hμ hε₀ hε₁ hy.le
      _ = epochWaitH (K + 1) μ ε (epochWaitHInv (K + 1) μ ε y) :=
          (epochWaitH_epochWaitHInv hK1 hμ hε₀ hε₁ hy.le).symm
  exact (strictMonoOn_epochWaitH hK1 hμ hε₀ hε₁).lt_iff_lt hτ₁_pos.le hτ₂_nn |>.mp hH_lt

/-- Strict decrease of `erlangLaplaceTerm μ θ_k τ ρ` in the stage count $\rho \ge 1$ for
$\tau \ge 0$, $\mu > 0$, and $\theta_k > 0$. -/
theorem erlangLaplaceTerm_succ_lt {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    erlangLaplaceTerm μ θ_k τ (ρ + 1) < erlangLaplaceTerm μ θ_k τ ρ := by
  have h2θμ : 0 < 2 * θ_k + μ := by linarith
  have hratio_pos : 0 < μ / (2 * θ_k + μ) := div_pos hμ h2θμ
  have hratio_lt1 : μ / (2 * θ_k + μ) < 1 := (div_lt_one h2θμ).mpr (by linarith)
  rw [erlangLaplaceTerm_def, erlangLaplaceTerm_def,
    normIncompleteGamma_succ hρ (mul_nonneg hμ.le hτ),
    normIncompleteGamma_succ hρ (mul_nonneg h2θμ.le hτ),
    pow_succ (μ / (2 * θ_k + μ)) ρ]
  have hcancel :
      Real.exp (-2 * θ_k * τ) *
          ((μ * τ) ^ ρ * Real.exp (-(μ * τ)) / (ρ.factorial : ℝ)) =
        (μ / (2 * θ_k + μ)) ^ ρ *
          (((2 * θ_k + μ) * τ) ^ ρ * Real.exp (-((2 * θ_k + μ) * τ)) / (ρ.factorial : ℝ)) := by
    have hexp : Real.exp (-((2 * θ_k + μ) * τ)) =
        Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_pow, mul_pow, div_pow]
    have hpow_ne : (2 * θ_k + μ) ^ ρ ≠ 0 := (pow_pos h2θμ ρ).ne'
    have hfac_ne : (ρ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ρ)
    field_simp [hpow_ne, hfac_ne]
  have hrem_pos :
      0 < (μ / (2 * θ_k + μ)) ^ ρ * (1 - μ / (2 * θ_k + μ)) *
        (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) ρ) :=
    mul_pos (mul_pos (pow_pos hratio_pos ρ) (sub_pos.mpr hratio_lt1))
      (sub_pos.mpr (normIncompleteGamma_lt_one hρ))
  have htail_nonneg :
      0 ≤ (μ / (2 * θ_k + μ)) ^ ρ * (1 - μ / (2 * θ_k + μ)) *
        (((2 * θ_k + μ) * τ) ^ ρ * Real.exp (-((2 * θ_k + μ) * τ)) / (ρ.factorial : ℝ)) := by
    have h1 : 0 ≤ (μ / (2 * θ_k + μ)) ^ ρ * (1 - μ / (2 * θ_k + μ)) :=
      mul_nonneg (pow_nonneg hratio_pos.le ρ) (sub_nonneg.mpr hratio_lt1.le)
    have h2 : 0 ≤ ((2 * θ_k + μ) * τ) ^ ρ * Real.exp (-((2 * θ_k + μ) * τ)) / (ρ.factorial : ℝ) :=
      div_nonneg (mul_nonneg (pow_nonneg (mul_nonneg h2θμ.le hτ) ρ) (Real.exp_pos _).le)
        (Nat.cast_nonneg _)
    exact mul_nonneg h1 h2
  nlinarith [hcancel, hrem_pos, htail_nonneg]

/-- For fixed $\tau \ge 0$, $\epsilon \mapsto F_k(\tau)$ is strictly decreasing on $[0, 1)$. -/
theorem strictAntiOn_epochLaplaceF_eps {K : ℕ} {μ θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    StrictAntiOn (fun ε : ℝ ↦ epochLaplaceF K μ ε θ_k τ) (Set.Ico 0 1) := by
  simp_rw [epochLaplaceF_def]
  refine strictAntiOn_tsum_negBinomWeight_eps hK
    (fun n ↦ by
      simpa only [add_right_comm] using
        erlangLaplaceTerm_succ_lt (Nat.le_add_left_of_le hK) hμ hθ hτ)
    ⟨1, zero_le_one, fun n ↦ ?_⟩
  rw [abs_of_nonneg (erlangLaplaceTerm_pos (Nat.le_add_left_of_le hK) hμ hθ).le]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  calc erlangLaplaceTerm μ θ_k τ (n + K) ≤ 1 :=
        erlangLaplaceTerm_le_one (Nat.le_add_left_of_le hK) hμ hθ hτ
    _ = 1 * 1 := (mul_one 1).symm
    _ ≤ 1 * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 zero_le_one

/-- For fixed $\tau \ge 0$, increasing the number of processes from $K$ to $K + 1$ strictly
decreases $F_k(\tau)$. -/
theorem epochLaplaceF_succ_lt {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    epochLaplaceF (K + 1) μ ε θ_k τ < epochLaplaceF K μ ε θ_k τ := by
  rw [epochLaplaceF_def, epochLaplaceF_def]
  refine tsum_negBinomWeight_succ_lt hK hε₀ hε₁
    (I := fun ρ ↦ erlangLaplaceTerm μ θ_k τ ρ)
    (fun ρ hρ ↦ erlangLaplaceTerm_succ_lt (le_trans hK hρ) hμ hθ hτ)
    ⟨2, by positivity, fun ρ ↦ ?_⟩
  cases ρ with
  | zero =>
    rw [erlangLaplaceTerm_def, pow_zero, one_mul]
    have h1 : 0 ≤ Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) 0 :=
      mul_nonneg (Real.exp_pos _).le (normIncompleteGamma_nonneg _ _)
    have h2 : 0 ≤ 1 - normIncompleteGamma ((2 * θ_k + μ) * τ) 0 :=
      sub_nonneg.mpr (normIncompleteGamma_le_one _ _)
    have h3 : Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) 0 ≤ 1 := by
      have hexp : Real.exp (-2 * θ_k * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) 0
          ≤ 1 * 1 := mul_le_mul hexp (normIncompleteGamma_le_one _ _)
            (normIncompleteGamma_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    have h4 : 1 - normIncompleteGamma ((2 * θ_k + μ) * τ) 0 ≤ 1 := by
      linarith [normIncompleteGamma_nonneg ((2 * θ_k + μ) * τ) 0]
    rw [abs_of_nonneg (by linarith)]
    push_cast
    linarith
  | succ m =>
    rw [abs_of_nonneg (erlangLaplaceTerm_pos (Nat.succ_pos m) hμ hθ).le]
    have h1 : (1 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
    calc erlangLaplaceTerm μ θ_k τ (m + 1) ≤ 1 :=
          erlangLaplaceTerm_le_one (Nat.succ_pos m) hμ hθ hτ
      _ ≤ 2 * 1 := by linarith
      _ ≤ 2 * ((m + 1 + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)

end Papers.arxiv_2209_11213

end
