module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Ma, Ronghui Wu, "On a sum involving
   general arithmetic functions and the integral part function", arXiv:2205.08773,
   https://arxiv.org/abs/2205.08773. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08773.Defs
public import PaperLib.NumberTheory.ExponentialSum.Monomial.JetExponentPair
import PaperLib.NumberTheory.ExponentialSum.Monomial.VaalerSawtooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Key Dyadic Sawtooth Estimate for Ma--Wu (arXiv:2205.08773, Section 3)

This module formalizes Section 3 (`main.tex:381-448`) of Jing Ma and Ronghui Wu,
*On a sum involving general arithmetic functions and the integral part function*
(arXiv:2205.08773), using standard Lean axioms only:

* `dyadicSawtoothSum_eq_bilinear`: bilinear decomposition (3.2) (,
  `main.tex:396`) of $\mathfrak{S}_\delta^f(x, D)$ via $f = \mathrm{id} \ast g$.
* `proposition_3_1_bounded`: Proposition 3.1, estimate (3.3) (,
  `main.tex:406-410`), under $g(n) \ll 1$.
* `proposition_3_1_eps`: Proposition 3.1, estimate (3.4) (,
  `main.tex:411-415`), under the intended hypothesis $g(n) \ll_\varepsilon n^\varepsilon$ used in
  Section 5 (`main.tex:558`).
* `proposition_3_1_eps_of_bounded`: immediate specialization of (3.4) to the literal $g(n) \ll 1$
  hypothesis printed at `main.tex:415`.
* `proposition_3_1_nonvacuous`: non-vacuity witness on `idArith * primeIndicator` with
  $(\kappa, \lambda) = (1/2, 1/2)$ and $\delta = 1$.
-/

public section

namespace Papers.arxiv_2205_08773

open scoped ArithmeticFunction

/-! ### Bilinear decomposition of the dyadic sawtooth sum -/

/-- Bilinear decomposition of the dyadic sawtooth sum associated to a Dirichlet convolution
$f = \mathrm{id} \ast g$: for $D \ge 1$,
$$\mathfrak{S}_\delta^f(x, D) = \sum_{1 \le m \le 2D} \frac{g(m)}{m}
  \sum_{D / m < n \le 2D / m} \psi\!\left(\frac{x}{m n + \delta}\right).$$ -/
theorem dyadicSawtoothSum_eq_bilinear {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g) (δ x : ℝ) {D : ℝ} (hD : 1 ≤ D) :
    dyadicSawtoothSum f δ x D =
      ∑ m ∈ Finset.Icc 1 ⌊2 * D⌋₊,
        (g m / (m : ℂ)) *
          ∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
            (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ) := by
  have hD0 : 0 ≤ D := by linarith
  have h2D0 : 0 ≤ 2 * D := by linarith
  rw [dyadicSawtoothSum_def]
  have hstep :
      ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊,
        (f d / (d : ℂ)) * (CircleMethod.sawtooth (x / ((d : ℝ) + δ)) : ℂ) =
      ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, ∑ m ∈ d.divisors,
        (g m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((d : ℝ) + δ)) : ℂ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := by simp only [Finset.mem_Ioc] at hd; omega
    rw [div_self_eq_sum_divisors hfg hd1, Finset.sum_mul]
  rw [hstep, show (∑ m ∈ Finset.Icc 1 ⌊2 * D⌋₊,
      (g m / (m : ℂ)) * ∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
        (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)) =
      ∑ m ∈ Finset.Icc 1 ⌊2 * D⌋₊, ∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
        (g m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ) from
      Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..,
    Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ ↦ (⟨q.1 * q.2, q.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hD_lt, hd_le⟩, ⟨hm_dvd, hd0⟩⟩
    have hm_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hm_dvd (Nat.pos_of_ne_zero hd0)
    have hm_posR : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_le_d : p.2 ≤ p.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hm_dvd
    have hD_lt_d : D < (p.1 : ℝ) := (Nat.floor_lt hD0).mp hD_lt
    have hd_le_2D : (p.1 : ℝ) ≤ 2 * D := (Nat.le_floor_iff h2D0).mp hd_le
    have hmul : (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) = (p.1 : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hm_dvd
    refine ⟨⟨hm_pos, hm_le_d.trans hd_le⟩, ?_, ?_⟩
    · rw [Nat.floor_lt (div_nonneg hD0 hm_posR.le), div_lt_iff₀ hm_posR, mul_comm, hmul]
      exact hD_lt_d
    · rw [Nat.le_floor_iff (div_nonneg h2D0 hm_posR.le), le_div_iff₀ hm_posR, mul_comm, hmul]
      exact hd_le_2D
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hm1, _⟩, ⟨hn_gt, hn_le⟩⟩
    have hm_posR : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_lt_mul : D < (q.1 : ℝ) * (q.2 : ℝ) := by
      have h1 := (Nat.floor_lt (div_nonneg hD0 hm_posR.le)).mp hn_gt
      rwa [div_lt_iff₀ hm_posR, mul_comm] at h1
    have hmul_le_2D : (q.1 : ℝ) * (q.2 : ℝ) ≤ 2 * D := by
      have h1 := (Nat.le_floor_iff (div_nonneg h2D0 hm_posR.le)).mp hn_le
      rwa [le_div_iff₀ hm_posR, mul_comm] at h1
    have hmul_pos : 0 < q.1 * q.2 := by
      exact_mod_cast (show (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ) by push_cast; linarith)
    refine ⟨⟨?_, ?_⟩, dvd_mul_right q.1 q.2, hmul_pos.ne'⟩
    · rw [Nat.floor_lt hD0]; exact_mod_cast hD_lt_mul
    · rw [Nat.le_floor_iff h2D0]; exact_mod_cast hmul_le_2D
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (by omega)))
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hmul : (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) = (p.1 : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hp.2.1
    rw [hmul]

/-! ### Elementary summation and exponent-pair helpers -/

private lemma isFiniteJetExponentPair_lam_eq_one_of_zero {lam : ℝ}
    (hpair : CircleMethod.IsFiniteJetExponentPair 0 lam) : lam = 1 := by
  rcases CircleMethod.isFiniteJetExponentPair_iff.mp hpair with ⟨_, _, hlam0, hlam1, hjet⟩
  by_contra hne
  have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hne
  have h1ml : 0 < 1 - lam := sub_pos.mpr hlam_lt
  obtain ⟨P, ε, hε0, _, C, hC, hsum⟩ := hjet 2 two_pos
  set N : ℕ := ⌈max 2 ((2 * C) ^ (1 / (1 - lam)) + 1)⌉₊
  have hN_ge : max 2 ((2 * C) ^ (1 / (1 - lam)) + 1) ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [le_max_left 2 ((2 * C) ^ (1 / (1 - lam)) + 1)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have h2C_lt : 2 * C < (N : ℝ) ^ (1 - lam) := by
    have hgt : (2 * C) ^ (1 / (1 - lam)) < (N : ℝ) :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hN_ge)
    have hpow := Real.rpow_lt_rpow (by positivity) hgt h1ml
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ml.ne', Real.rpow_one] at hpow
  have hbound_lt : C * ((N : ℝ) ^ lam + 1) < (N : ℝ) := by
    have hlam_ge1 : 1 ≤ (N : ℝ) ^ lam := Real.one_le_rpow hN1 (by linarith)
    have hmul : 2 * C * (N : ℝ) ^ lam < (N : ℝ) := by
      calc 2 * C * (N : ℝ) ^ lam < (N : ℝ) ^ (1 - lam) * (N : ℝ) ^ lam :=
            mul_lt_mul_of_pos_right h2C_lt (Real.rpow_pos_of_pos hN_pos lam)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    nlinarith
  set M : ℕ := ⌈(N : ℝ) ^ 2 / ((Nat.factorial (2 * N) : ℕ) : ℝ)⌉₊ + 1
  set c : ℕ := M * Nat.factorial (2 * N)
  have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * N) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * N)
  have hc_ge : (N : ℝ) ^ 2 ≤ (c : ℝ) := by
    have hM : (N : ℝ) ^ 2 / ((Nat.factorial (2 * N) : ℕ) : ℝ) ≤ (M : ℝ) := by
      have h1 := Nat.le_ceil ((N : ℝ) ^ 2 / ((Nat.factorial (2 * N) : ℕ) : ℝ))
      dsimp [M]; push_cast; linarith
    have h1 := (div_le_iff₀ hfac_pos).mp hM
    dsimp [c]; push_cast; exact h1
  have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le (by positivity) hc_ge
  set A : ℝ := (c : ℝ) * (N : ℝ) ^ (-(2 : ℝ))
  have hA_ge1 : 1 ≤ A := by
    have hA_eq : A = (c : ℝ) / (N : ℝ) ^ 2 := by
      dsimp [A]; rw [Real.rpow_neg hN_pos.le, Real.rpow_two, div_eq_mul_inv]
    rw [hA_eq, one_le_div (by positivity)]; exact hc_ge
  have hg : CircleMethod.HasMonomialSmoothScaleUpTo P
      (fun x ↦ (c : ℝ) * x ^ (-(1 : ℝ))) (N : ℝ) (N : ℝ) 2 A ε := by
    have hraw := CircleMethod.hasMonomialSmoothScale_const_mul_rpow_neg
      (c := (c : ℝ)) (β := 1) (B := (N : ℝ)) (h := (N : ℝ)) (ε := ε)
      one_pos hc_pos.ne' hN_pos hε0.le
    rw [show (1 : ℝ) + 1 = 2 by norm_num, abs_of_pos hc_pos, mul_one] at hraw
    exact hraw.hasMonomialSmoothScaleUpTo P
  have hbd := hsum (N : ℝ) (N : ℝ) A (fun x ↦ (c : ℝ) * x ^ (-(1 : ℝ)))
    hN1 hN1 le_rfl (by linarith) hg
  have hfl2 : ⌊(N : ℝ) + (N : ℝ)⌋₊ = 2 * N := by
    rw [show (N : ℝ) + (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [Nat.floor_natCast, hfl2, Real.rpow_zero, one_mul] at hbd
  have hsum_eq :
      ∑ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp ((c : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) =
        (N : ℂ) := by
    have h1 : ∀ n ∈ Finset.Ioc N (2 * N),
        CircleMethod.stdExp ((c : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) = 1 := fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rcases dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hn.2) M with ⟨q, hq⟩
      have hval : (c : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) = (q : ℝ) := by
        rw [show (c : ℝ) = (n : ℝ) * (q : ℝ) by exact_mod_cast hq, Real.rpow_neg_one,
          mul_comm (n : ℝ), mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
      rw [hval, CircleMethod.stdExp_natCast]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    have hsub : 2 * N - N = N := by omega
    rw [hsub]
  rw [hsum_eq, Complex.norm_natCast] at hbd
  have hAinv : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA_ge1
  nlinarith

private lemma sum_Icc_rpow_sub_one_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∀ H : ℕ, 1 ≤ H →
      ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (κ - 1) ≤ κ⁻¹ * (H : ℝ) ^ κ
  | 0, hH => by omega
  | 1, _ => by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, mul_one]
      exact (one_le_inv₀ hκ0).mpr hκ1
  | H + 2, _ => by
      have ih := sum_Icc_rpow_sub_one_le hκ0 hκ1 (H + 1) (by omega)
      rw [show H + 2 = (H + 1) + 1 by rfl, Finset.sum_Icc_succ_top (by omega)]
      set a : ℝ := ((H + 1 : ℕ) : ℝ)
      set b : ℝ := ((H + 2 : ℕ) : ℝ)
      have ha_pos : 0 < a := by positivity
      have hab : a < b := by simp only [a, b]; exact_mod_cast Nat.lt_succ_self (H + 1)
      have hba : b - a = 1 := by simp only [a, b]; push_cast; ring
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ κ) (Set.Icc a b) := fun t ht ↦
        (continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun u : ℝ ↦ u ^ κ) (κ * t ^ (κ - 1)) t :=
        fun t ht ↦ by
          simpa using Real.hasDerivAt_rpow_const (x := t) (p := κ)
            (Or.inl (lt_trans ha_pos ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ κ)
        (fun t ↦ κ * t ^ (κ - 1)) hab hcont hderiv
      have hpow_le : b ^ (κ - 1) ≤ c ^ (κ - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by linarith)
      rw [hba, div_one] at hslope
      have hstep : b ^ (κ - 1) ≤ κ⁻¹ * (b ^ κ - a ^ κ) := by
        rw [← hslope, inv_mul_cancel_left₀ hκ0.ne']; exact hpow_le
      linarith

private lemma sum_Icc_rpow_neg_one_sub_le_aux {α : ℝ} (hα : 0 < α) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-1 - α) ≤ 1 + α⁻¹ - α⁻¹ * (N : ℝ) ^ (-α)
  | 0, hN => by omega
  | 1, _ => by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, mul_one,
        add_sub_cancel_right, le_refl]
  | N + 2, _ => by
      have ih := sum_Icc_rpow_neg_one_sub_le_aux hα (N + 1) (by omega)
      rw [show N + 2 = (N + 1) + 1 by rfl, Finset.sum_Icc_succ_top (by omega)]
      set a : ℝ := ((N + 1 : ℕ) : ℝ)
      set b : ℝ := ((N + 2 : ℕ) : ℝ)
      have ha_pos : 0 < a := by positivity
      have hab : a < b := by simp only [a, b]; exact_mod_cast Nat.lt_succ_self (N + 1)
      have hba : b - a = 1 := by simp only [a, b]; push_cast; ring
      have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ (-α))) (Set.Icc a b) := fun t ht ↦ by
        have h1 : ContinuousAt (fun u : ℝ ↦ u ^ (-α)) t :=
          continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
        exact h1.neg.continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo a b,
          HasDerivAt (fun u : ℝ ↦ -(u ^ (-α))) (α * t ^ (-1 - α)) t := fun t ht ↦ by
        have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := -α)
          (Or.inl (lt_trans ha_pos ht.1).ne')).neg
        convert h1 using 1
        rw [show -α - 1 = -1 - α by ring]; ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ -(t ^ (-α)))
        (fun t ↦ α * t ^ (-1 - α)) hab hcont hderiv
      have hpow_le : b ^ (-1 - α) ≤ c ^ (-1 - α) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by linarith)
      rw [hba, div_one] at hslope
      have hdiff : a ^ (-α) - b ^ (-α) = α * c ^ (-1 - α) := by linarith
      have hstep : b ^ (-1 - α) ≤ α⁻¹ * (a ^ (-α) - b ^ (-α)) := by
        rw [hdiff, inv_mul_cancel_left₀ hα.ne']; exact hpow_le
      linarith

private lemma sum_Icc_rpow_neg_one_sub_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-1 - α) ≤ 1 + α⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]; positivity
  · have h1 := sum_Icc_rpow_neg_one_sub_le_aux hα N hN
    have hnn : 0 ≤ α⁻¹ * (N : ℝ) ^ (-α) := by positivity
    linarith

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Icc_rpow_neg_one_sub_le one_pos N
  norm_num at h
  exact h

private lemma sum_Icc_inv_le_one_add_log :
    ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ)
  | 0, hN => by omega
  | 1, _ => by simp
  | N + 2, _ => by
      have ih := sum_Icc_inv_le_one_add_log (N + 1) (by omega)
      rw [show N + 2 = (N + 1) + 1 by rfl, Finset.sum_Icc_succ_top (by omega)]
      have ha_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne', inv_div] at hlog
      have halg : 1 - ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ)⁻¹ := by
        field_simp [hb_pos.ne']; push_cast; ring
      rw [halg] at hlog; linarith

/-! ### Shifted-reciprocal finite-jet derivative bound -/

private lemma prod_range_two_add (p : ℕ) :
    ∏ i ∈ Finset.range p, ((2 : ℝ) + (i : ℝ)) = ((p + 1).factorial : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Finset.prod_range_succ, ih, show p + 1 + 1 = (p + 1) + 1 by rfl,
        Nat.factorial_succ (p + 1)]
      push_cast; ring

private lemma iteratedDeriv_inv_linear (m δ : ℝ) :
    ∀ (j : ℕ) {t : ℝ}, 0 < m * t + δ →
      iteratedDeriv j (fun u : ℝ ↦ (m * u + δ)⁻¹) t =
        (-1 : ℝ) ^ j * (j.factorial : ℝ) * m ^ j * (m * t + δ) ^ (-((j + 1 : ℕ) : ℤ))
  | 0, t, _ => by simp [zpow_neg]
  | j + 1, t, ht => by
      rw [iteratedDeriv_succ]
      have hopen : IsOpen {u : ℝ | 0 < m * u + δ} := isOpen_lt continuous_const (by fun_prop)
      have hev : iteratedDeriv j (fun u : ℝ ↦ (m * u + δ)⁻¹) =ᶠ[nhds t]
          fun u : ℝ ↦ (-1 : ℝ) ^ j * (j.factorial : ℝ) * m ^ j *
            (m * u + δ) ^ (-((j + 1 : ℕ) : ℤ)) := by
        filter_upwards [hopen.mem_nhds ht] with u hu
        exact iteratedDeriv_inv_linear m δ j hu
      rw [hev.deriv_eq]
      have hlin : HasDerivAt (fun u : ℝ ↦ m * u + δ) m t := by
        simpa using ((hasDerivAt_id t).const_mul m).add_const δ
      have hzpow := (hasDerivAt_zpow (-((j + 1 : ℕ) : ℤ)) (m * t + δ) (Or.inl ht.ne')).comp t hlin
      have hmul := hzpow.const_mul ((-1 : ℝ) ^ j * (j.factorial : ℝ) * m ^ j)
      dsimp only [Function.comp_def] at hmul
      rw [hmul.deriv, show -((j + 1 : ℕ) : ℤ) - 1 = -((j + 2 : ℕ) : ℤ) by push_cast; ring,
        pow_succ, pow_succ, Nat.factorial_succ]
      push_cast; ring

private lemma hasMonomialSmoothScaleUpTo_div_linear_add
    {P : ℕ} {c m δ D ε₀ : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hsmall : ((P + 1 : ℕ) : ℝ) * δ / D ≤ ε₀) :
    CircleMethod.HasMonomialSmoothScaleUpTo P
      (fun t : ℝ ↦ c / (m * t + δ)) (D / m) (D / m) 2 (c * m / D ^ 2) ε₀ := by
  have hB_pos : 0 < D / m := div_pos hD hm
  have hcd : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ c / (m * t + δ))
      (Set.Icc (D / m) (D / m + D / m)) := fun t ht ↦ by
    have hden_pos : 0 < m * t + δ := by nlinarith [lt_of_lt_of_le hB_pos ht.1]
    have hlin : ContDiffAt ℝ ⊤ (fun u : ℝ ↦ m * u + δ) t := by fun_prop
    exact (contDiffAt_const.div hlin hden_pos.ne').contDiffWithinAt
  rw [CircleMethod.hasMonomialSmoothScaleUpTo_iff]
  refine ⟨two_pos, hcd, -1, Or.inr rfl, fun p hp t ht ↦ ?_⟩
  have ht1 : D / m ≤ t := ht.1
  have ht_pos : 0 < t := lt_of_lt_of_le hB_pos ht1
  have hmt_ge : D ≤ m * t := by rwa [div_le_iff₀ hm, mul_comm] at ht1
  have hmt_pos : 0 < m * t := mul_pos hm ht_pos
  have hden_pos : 0 < m * t + δ := by linarith
  have hiter : iteratedDeriv (p + 1) (fun u : ℝ ↦ c / (m * u + δ)) t =
      c * ((-1 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) * m ^ (p + 1) *
        (m * t + δ) ^ (-((p + 2 : ℕ) : ℤ))) := by
    rw [show (fun u : ℝ ↦ c / (m * u + δ)) = fun u : ℝ ↦ c * (m * u + δ)⁻¹ by
          ext u; rw [div_eq_mul_inv],
      iteratedDeriv_const_mul_field, iteratedDeriv_inv_linear m δ (p + 1) hden_pos]
  set u : ℝ := δ / (m * t)
  have hu0 : 0 ≤ u := div_nonneg hδ hmt_pos.le
  have h1u_pos : 0 < 1 + u := by linarith
  have hden_eq : m * t + δ = (m * t) * (1 + u) := by simp only [u]; field_simp [hmt_pos.ne']
  have hprod : ∏ i ∈ Finset.range p, ((2 : ℝ) + (i : ℝ)) = ((p + 1).factorial : ℝ) :=
    prod_range_two_add p
  have hAB2 : c * m / D ^ 2 * (D / m) ^ (2 : ℝ) = c / m := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hm.ne', hD.ne']
  have htrpow : t ^ (-((2 : ℝ) + (p : ℝ))) = (t ^ (p + 2))⁻¹ := by
    rw [show -((2 : ℝ) + (p : ℝ)) = -((p + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg ht_pos.le, Real.rpow_natCast]
  set M : ℝ := ((p + 1).factorial : ℝ) * (c / m) * (t ^ (p + 2))⁻¹
  have hM_nn : 0 ≤ M := by positivity
  have htarget :
      (-1 : ℝ) * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, ((2 : ℝ) + (i : ℝ))) *
          (c * m / D ^ 2 * (D / m) ^ (2 : ℝ)) * t ^ (-((2 : ℝ) + (p : ℝ))) =
        (-1 : ℝ) ^ (p + 1) * M := by
    rw [hprod, hAB2, htrpow, pow_succ]; simp only [M]; ring
  have hiter_eq : iteratedDeriv (p + 1) (fun v : ℝ ↦ c / (m * v + δ)) t =
      (-1 : ℝ) ^ (p + 1) * M * ((1 + u)⁻¹ ^ (p + 2)) := by
    rw [hiter, hden_eq, zpow_neg, zpow_natCast, mul_pow, mul_pow, mul_inv, mul_inv, inv_pow,
      pow_succ m (p + 1)]
    simp only [M]; field_simp [hm.ne', ht_pos.ne', h1u_pos.ne']
  rw [hiter_eq, htarget, hprod, hAB2, htrpow]
  have hsub :
      |(-1 : ℝ) ^ (p + 1) * M * (1 + u)⁻¹ ^ (p + 2) - (-1 : ℝ) ^ (p + 1) * M| =
        M * (1 - (1 + u)⁻¹ ^ (p + 2)) := by
    rw [show (-1 : ℝ) ^ (p + 1) * M * (1 + u)⁻¹ ^ (p + 2) - (-1 : ℝ) ^ (p + 1) * M =
          (-1 : ℝ) ^ (p + 1) * (M * ((1 + u)⁻¹ ^ (p + 2) - 1)) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg hM_nn]
    have hle1 : (1 + u)⁻¹ ^ (p + 2) ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr h1u_pos.le) (inv_le_one_of_one_le₀ (by linarith))
    rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  rw [hsub, show ε₀ * ((p + 1).factorial : ℝ) * (c / m) * (t ^ (p + 2))⁻¹ = M * ε₀ by
    simp only [M]; ring]
  refine mul_le_mul_of_nonneg_left ?_ hM_nn
  have hbern : 1 - (1 + u)⁻¹ ^ (p + 2) ≤ ((p + 2 : ℕ) : ℝ) * u := by
    have hrew : (1 + u)⁻¹ = 1 + (-u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
    have hge_neg2 : (-2 : ℝ) ≤ -u / (1 + u) := by
      have hge1 : (-1 : ℝ) ≤ -u / (1 + u) := by rw [le_div_iff₀ h1u_pos]; linarith
      linarith
    have hb := one_add_mul_le_pow hge_neg2 (p + 2)
    rw [← hrew, neg_div] at hb
    exact (show 1 - (1 + u)⁻¹ ^ (p + 2) ≤ ((p + 2 : ℕ) : ℝ) * (u / (1 + u)) by linarith).trans
      (mul_le_mul_of_nonneg_left (div_le_self hu0 (by linarith)) (by positivity))
  have hp2_le : ((p + 2 : ℕ) : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show p + 2 ≤ P + 1 by omega)
  exact hbern.trans ((mul_le_mul hp2_le (div_le_div_of_nonneg_left hδ hD hmt_ge) hu0
    (by positivity)).trans (by simpa [mul_div_assoc] using hsmall))

/-! ### Target bound monotonicity and trivial upper bound -/

private lemma one_le_target_first_term {κ lam x D : ℝ}
    (hκ0 : 0 ≤ κ) (hlam0 : 1 / 2 ≤ lam) (hD : 1 ≤ D) (hDx : D ≤ x) :
    1 ≤ (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) := by
  have hD_pos : 0 < D := by linarith
  have hbase : 1 ≤ x ^ κ * D ^ (-κ + lam) := by
    calc (1 : ℝ) ≤ D ^ lam := Real.one_le_rpow hD (by linarith)
      _ = D ^ κ * D ^ (-κ + lam) := by rw [← Real.rpow_add hD_pos]; congr 1; ring
      _ ≤ x ^ κ * D ^ (-κ + lam) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD_pos.le hDx hκ0)
            (Real.rpow_nonneg hD_pos.le _)
  exact Real.one_le_rpow hbase (by positivity)

private lemma norm_dyadicSawtoothSum_le_two_mul {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g) {δ x D M₀ : ℝ} (hD : 1 ≤ D) (hM₀ : 0 ≤ M₀)
    (hg : ∀ m ∈ Finset.Icc 1 ⌊2 * D⌋₊, ‖g m‖ ≤ M₀) :
    ‖dyadicSawtoothSum f δ x D‖ ≤ 2 * M₀ * D := by
  rw [dyadicSawtoothSum_eq_bilinear hfg δ x hD]
  have hD0 : 0 ≤ D := by linarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Finset.Icc 1 ⌊2 * D⌋₊,
        ‖(g m / (m : ℂ)) * ∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
          (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)‖
      ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * D⌋₊, M₀ * D * ((m : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
        have hgm : ‖g m / (m : ℂ)‖ ≤ M₀ / (m : ℝ) := by
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right (hg m hm) hm_pos.le
        have hinner :
            ‖∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
              (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)‖ ≤ D / (m : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have hle : ∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
              ‖(CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)‖ ≤
              ∑ _n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact CircleMethod.abs_sawtooth_le_half _
          refine hle.trans ?_
          simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          have hcard : ((⌊2 * D / (m : ℝ)⌋₊ - ⌊D / (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ 2 * D / (m : ℝ) :=
            (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
          calc ((⌊2 * D / (m : ℝ)⌋₊ - ⌊D / (m : ℝ)⌋₊ : ℕ) : ℝ) * (1 / 2)
              ≤ (2 * D / (m : ℝ)) * (1 / 2) := by linarith
            _ = D / (m : ℝ) := by ring
        rw [norm_mul]
        calc ‖g m / (m : ℂ)‖ * _ ≤ (M₀ / (m : ℝ)) * (D / (m : ℝ)) :=
              mul_le_mul hgm hinner (norm_nonneg _) (div_nonneg hM₀ hm_pos.le)
          _ = M₀ * D * ((m : ℝ) ^ 2)⁻¹ := by field_simp [hm_pos.ne']
    _ = M₀ * D * ∑ m ∈ Finset.Icc 1 ⌊2 * D⌋₊, ((m : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ M₀ * D * 2 := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two _) (mul_nonneg hM₀ hD0)
    _ = 2 * M₀ * D := by ring

/-! ### Inner sawtooth estimate via Vaaler approximation and exponent pairs -/

private lemma inner_sawtooth_bound_of_jet
    {P : ℕ} {ε₀ C_ep δ κ lam x D : ℝ} {m : ℕ}
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC_ep : 0 < C_ep)
    (hδ : 0 ≤ δ) (hD : 1 ≤ D) (hDx : D ≤ x) (hm1 : 1 ≤ m) (hmD : (m : ℝ) ≤ D)
    (hsmall : ((P + 1 : ℕ) : ℝ) * δ / D ≤ ε₀)
    (h_ep : ∀ (B h A : ℝ) (g : ℝ → ℝ),
      1 ≤ B → 1 ≤ h → h ≤ B → 0 < A →
        CircleMethod.HasMonomialSmoothScaleUpTo P g B h 2 A ε₀ →
          ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
            C_ep * (A ^ κ * B ^ lam + A⁻¹)) :
    ‖∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
      (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)‖ ≤
      (1 + 2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) *
        (m : ℝ) ^ (-lam * (1 + κ)⁻¹) +
      (2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-2 * κ + lam)) * (m : ℝ) ^ (κ - lam) +
      (4 * C_ep) * (x⁻¹ * D ^ 2) * (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hD_pos : 0 < D := by linarith
  have hx_pos : 0 < x := by linarith
  have h1k_pos : 0 < 1 + κ := by linarith
  set B : ℝ := D / (m : ℝ)
  have hB1 : 1 ≤ B := (one_le_div hm_pos).mpr hmD
  have hB2 : B + B = 2 * D / (m : ℝ) := by simp only [B]; ring
  set q : ℝ := (1 + κ)⁻¹
  set Hstar : ℝ := (x ^ (-κ) * D ^ (1 + 2 * κ - lam) * (m : ℝ) ^ (-1 - κ + lam)) ^ q
  have hHstar_pos : 0 < Hstar := by positivity
  set H : ℕ := max 1 ⌊Hstar⌋₊
  have hH_gt : Hstar < (H : ℝ) + 1 :=
    lt_of_lt_of_le (Nat.lt_floor_add_one Hstar)
      (by exact_mod_cast Nat.add_le_add_right (le_max_right 1 ⌊Hstar⌋₊) 1)
  rw [show ‖∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
        (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)‖ =
      |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊,
        (1 : ℝ) * CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ))| by
    rw [hB2, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    simp only [B, one_mul]]
  have hvaaler := CircleMethod.abs_sum_mul_sawtooth_le_vaaler
    (Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊) (fun _ ↦ (1 : ℝ))
    (fun n ↦ x / ((m : ℝ) * (n : ℝ) + δ)) (fun _ _ ↦ zero_le_one) H
  -- Step 1: Vaaler truncation error
  have htr_le :
      (2 * ((H : ℝ) + 1))⁻¹ * (∑ _n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊, (1 : ℝ)) ≤
        (x ^ κ * D ^ (-κ + lam)) ^ q * (m : ℝ) ^ (-lam * q) := by
    have hcard : (∑ _n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊, (1 : ℝ)) ≤ 2 * B := by
      simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      have h1 : ((⌊B + B⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) ≤ B + B :=
        (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
      linarith
    have hdiv :
        (2 * ((H : ℝ) + 1))⁻¹ * (∑ _n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊, (1 : ℝ)) ≤ B * Hstar⁻¹ := by
      calc _ ≤ (2 * ((H : ℝ) + 1))⁻¹ * (2 * B) := mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = B * ((H : ℝ) + 1)⁻¹ := by field_simp [(show (H : ℝ) + 1 ≠ 0 by positivity)]
        _ ≤ B * Hstar⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hHstar_pos hH_gt.le) (by positivity)
    refine hdiv.trans_eq ?_
    have hHstar_inv : Hstar⁻¹ = x ^ (κ * q) * D ^ (-(1 + 2 * κ - lam) * q) *
        (m : ℝ) ^ (-(-1 - κ + lam) * q) := by
      simp only [Hstar]
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hm_pos.le]
      congr 1 <;> [congr 1; skip] <;> congr 1 <;> ring
    rw [show B = D ^ (1 : ℝ) * (m : ℝ) ^ (-1 : ℝ) by
          simp [B, div_eq_mul_inv, Real.rpow_neg_one], hHstar_inv,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hD_pos.le]
    have hD_exp : (1 : ℝ) + -(1 + 2 * κ - lam) * q = (-κ + lam) * q := by
      simp only [q]; field_simp [h1k_pos.ne']; ring
    have hm_exp : (-1 : ℝ) + -(-1 - κ + lam) * q = -lam * q := by
      simp only [q]; field_simp [h1k_pos.ne']; ring
    calc D ^ (1 : ℝ) * (m : ℝ) ^ (-1 : ℝ) *
          (x ^ (κ * q) * D ^ (-(1 + 2 * κ - lam) * q) * (m : ℝ) ^ (-(-1 - κ + lam) * q))
        = x ^ (κ * q) * (D ^ (1 : ℝ) * D ^ (-(1 + 2 * κ - lam) * q)) *
            ((m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ (-(-1 - κ + lam) * q)) := by ring
      _ = x ^ (κ * q) * D ^ ((-κ + lam) * q) * (m : ℝ) ^ (-lam * q) := by
          rw [← Real.rpow_add hD_pos, ← Real.rpow_add hm_pos, hD_exp, hm_exp]
  -- Step 2: exponential sum over h ∈ Icc 1 H
  have hexp_sum :
      ∑ h ∈ Finset.Icc 1 H, (h : ℝ)⁻¹ *
          ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊,
            ((1 : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * (x / ((m : ℝ) * (n : ℝ) + δ)))‖ ≤
        C_ep * (κ⁻¹ * (H : ℝ) ^ κ * (x ^ κ * D ^ (-2 * κ + lam) * (m : ℝ) ^ (κ - lam)) +
          2 * (x⁻¹ * D ^ 2 * (m : ℝ)⁻¹)) := by
    have hterm : ∀ h ∈ Finset.Icc 1 H,
        (h : ℝ)⁻¹ * ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊,
            ((1 : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * (x / ((m : ℝ) * (n : ℝ) + δ)))‖ ≤
        C_ep * ((h : ℝ) ^ (κ - 1) * (x ^ κ * D ^ (-2 * κ + lam) * (m : ℝ) ^ (κ - lam)) +
          ((h : ℝ) ^ 2)⁻¹ * (x⁻¹ * D ^ 2 * (m : ℝ)⁻¹)) := fun h hh ↦ by
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hh).1
      set c : ℝ := (h : ℝ) * x
      set A : ℝ := c * (m : ℝ) / D ^ 2
      have hbd := h_ep B B A (fun t ↦ c / (m * t + δ)) hB1 hB1 le_rfl (by positivity)
        (hasMonomialSmoothScaleUpTo_div_linear_add (mul_pos hh_pos hx_pos) hm_pos hδ hD_pos hsmall)
      rw [show (∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊,
            ((1 : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * (x / ((m : ℝ) * (n : ℝ) + δ)))) =
          ∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + B⌋₊, CircleMethod.stdExp (c / ((m : ℝ) * (n : ℝ) + δ)) from
        Finset.sum_congr rfl fun _ _ ↦ by simp only [Complex.ofReal_one, one_mul, c, mul_div_assoc]]
      refine (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh_pos.le)).trans_eq ?_
      have hAB : (h : ℝ)⁻¹ * (A ^ κ * B ^ lam) =
          (h : ℝ) ^ (κ - 1) * (x ^ κ * D ^ (-2 * κ + lam) * (m : ℝ) ^ (κ - lam)) := by
        simp only [A, B, c]
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hm_pos.le, Real.mul_rpow hh_pos.le hx_pos.le,
          Real.div_rpow hD_pos.le hm_pos.le,
          show (D ^ 2) ^ κ = D ^ (2 * κ) by
            rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD_pos.le]; norm_num,
          show (h : ℝ) ^ (κ - 1) = (h : ℝ)⁻¹ * (h : ℝ) ^ κ by
            rw [sub_eq_add_neg, Real.rpow_add hh_pos, Real.rpow_neg_one, mul_comm],
          show D ^ (-2 * κ + lam) = (D ^ (2 * κ))⁻¹ * D ^ lam by
            rw [Real.rpow_add hD_pos, show -2 * κ = -(2 * κ) by ring, Real.rpow_neg hD_pos.le],
          show (m : ℝ) ^ (κ - lam) = (m : ℝ) ^ κ * ((m : ℝ) ^ lam)⁻¹ by
            rw [sub_eq_add_neg, Real.rpow_add hm_pos, Real.rpow_neg hm_pos.le]]
        ring
      have hAinv : (h : ℝ)⁻¹ * A⁻¹ = ((h : ℝ) ^ 2)⁻¹ * (x⁻¹ * D ^ 2 * (m : ℝ)⁻¹) := by
        simp only [A, c]; field_simp [hh_pos.ne', hx_pos.ne', hm_pos.ne', hD_pos.ne']
      calc (h : ℝ)⁻¹ * (C_ep * (A ^ κ * B ^ lam + A⁻¹))
          = C_ep * ((h : ℝ)⁻¹ * (A ^ κ * B ^ lam) + (h : ℝ)⁻¹ * A⁻¹) := by ring
        _ = _ := by rw [hAB, hAinv]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_ep.le
    · exact mul_le_mul_of_nonneg_right
        (sum_Icc_rpow_sub_one_le hκ0 (by linarith) H (le_max_left _ _)) (by positivity)
    · exact mul_le_mul_of_nonneg_right (sum_Icc_inv_sq_le_two H) (by positivity)
  -- Step 3: optimize H^κ
  have hH_pow_le :
      (H : ℝ) ^ κ * (x ^ κ * D ^ (-2 * κ + lam) * (m : ℝ) ^ (κ - lam)) ≤
        (x ^ κ * D ^ (-κ + lam)) ^ q * (m : ℝ) ^ (-lam * q) +
          x ^ κ * D ^ (-2 * κ + lam) * (m : ℝ) ^ (κ - lam) := by
    by_cases hHstar1 : 1 ≤ Hstar
    · have hH_le : (H : ℝ) ≤ Hstar := by
        have hfl1 : 1 ≤ ⌊Hstar⌋₊ := Nat.le_floor (by simpa using hHstar1)
        rw [show H = ⌊Hstar⌋₊ from max_eq_right hfl1]
        exact Nat.floor_le hHstar_pos.le
      have hHstar_k : Hstar ^ κ * (x ^ κ * D ^ (-2 * κ + lam) * (m : ℝ) ^ (κ - lam)) =
          (x ^ κ * D ^ (-κ + lam)) ^ q * (m : ℝ) ^ (-lam * q) := by
        simp only [Hstar]
        rw [← Real.rpow_mul (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hm_pos.le,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hD_pos.le]
        have hx_exp : -κ * (q * κ) + κ = κ * q := by
          simp only [q]; field_simp [h1k_pos.ne']; ring
        have hD_exp : (1 + 2 * κ - lam) * (q * κ) + (-2 * κ + lam) = (-κ + lam) * q := by
          simp only [q]; field_simp [h1k_pos.ne']; ring
        have hm_exp : (-1 - κ + lam) * (q * κ) + (κ - lam) = -lam * q := by
          simp only [q]; field_simp [h1k_pos.ne']; ring
        calc x ^ (-κ * (q * κ)) * D ^ ((1 + 2 * κ - lam) * (q * κ)) *
              (m : ℝ) ^ ((-1 - κ + lam) * (q * κ)) *
              (x ^ κ * D ^ (-2 * κ + lam) * (m : ℝ) ^ (κ - lam))
            = (x ^ (-κ * (q * κ)) * x ^ κ) *
                (D ^ ((1 + 2 * κ - lam) * (q * κ)) * D ^ (-2 * κ + lam)) *
                ((m : ℝ) ^ ((-1 - κ + lam) * (q * κ)) * (m : ℝ) ^ (κ - lam)) := by ring
          _ = x ^ (κ * q) * D ^ ((-κ + lam) * q) * (m : ℝ) ^ (-lam * q) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hD_pos, ← Real.rpow_add hm_pos,
                hx_exp, hD_exp, hm_exp]
      have hle1 := (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hH_le hκ0.le) (by positivity)).trans_eq hHstar_k
      have hnn : 0 ≤ x ^ κ * D ^ (-2 * κ + lam) * (m : ℝ) ^ (κ - lam) := by positivity
      linarith
    · push Not at hHstar1
      rw [show H = 1 by simp [H, Nat.floor_eq_zero.mpr hHstar1], Nat.cast_one, Real.one_rpow,
        one_mul]
      have hnn : 0 ≤ (x ^ κ * D ^ (-κ + lam)) ^ q * (m : ℝ) ^ (-lam * q) := by positivity
      linarith
  have hmul := mul_le_mul_of_nonneg_left hH_pow_le (show 0 ≤ 2 * C_ep * κ⁻¹ by positivity)
  linarith

/-! ### Unified uniform bound for Proposition 3.1 -/

private lemma dyadicSawtoothSum_bound_of_uniform
    {δ κ lam : ℝ} (hδ : 0 ≤ δ) (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : ArithmeticFunction ℂ} {x D M₀ : ℝ},
      f = idArith * g → 1 ≤ D → D ≤ x → 0 ≤ M₀ →
        (∀ m ∈ Finset.Icc 1 ⌊2 * D⌋₊, ‖g m‖ ≤ M₀) →
          ‖dyadicSawtoothSum f δ x D‖ ≤
            C * M₀ * ((x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
              x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2) := by
  rcases CircleMethod.isFiniteJetExponentPair_iff.mp hpair with
    ⟨hκ0, hκ1, hlam0, _, hjet⟩
  rcases hκ0.eq_or_lt with rfl | hκ_pos
  · -- Case 1: κ = 0 (so lam = 1)
    obtain rfl : lam = 1 := isFiniteJetExponentPair_lam_eq_one_of_zero hpair
    refine ⟨2, two_pos, fun {f g x D M₀} hfg hD hDx hM₀ hg ↦ ?_⟩
    have htriv := norm_dyadicSawtoothSum_le_two_mul (δ := δ) (x := x) hfg hD hM₀ hg
    have hx_pos : 0 < x := by linarith
    have hD_pos : 0 < D := by linarith
    simp only [Real.rpow_zero, one_mul, mul_zero, add_zero, zero_add, neg_zero, inv_one,
      Real.rpow_one]
    have ht2 : 0 ≤ D * Real.log x := mul_nonneg hD_pos.le (Real.log_nonneg (by linarith))
    have ht3 : 0 ≤ x⁻¹ * D ^ 2 := by positivity
    exact htriv.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · -- Case 2: 0 < κ
    obtain ⟨P, ε₀, hε₀, _, C_ep, hC_ep, h_ep⟩ := hjet 2 two_pos
    set D₀ : ℝ := max 2 (((P + 1 : ℕ) : ℝ) * δ / ε₀ + 1)
    set α : ℝ := lam * (1 + κ)⁻¹
    have hα_pos : 0 < α := mul_pos (by linarith) (inv_pos.mpr (by linarith))
    set C₁ : ℝ := 1 + (1 + 2 * C_ep * κ⁻¹) * (1 + α⁻¹)
    set C₂ : ℝ := 6 * C_ep * κ⁻¹
    set C₃ : ℝ := 8 * C_ep
    set C : ℝ := max (2 * D₀) (max C₁ (max C₂ C₃))
    have hD₀_ge2 : 2 ≤ D₀ := le_max_left _ _
    have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨C, hC_pos, fun {f g x D M₀} hfg hD hDx hM₀ hg ↦ ?_⟩
    have hD_pos : 0 < D := by linarith
    have hx_pos : 0 < x := by linarith
    set R : ℝ := (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
      x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2
    have ht1_ge1 : 1 ≤ (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) :=
      one_le_target_first_term hκ0 hlam0 hD hDx
    have ht2_nn : 0 ≤ x ^ κ * D ^ (-2 * κ + lam) * Real.log x :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have ht3_nn : 0 ≤ x⁻¹ * D ^ 2 := by positivity
    by_cases hD_small : D < D₀
    · have htriv := norm_dyadicSawtoothSum_le_two_mul (δ := δ) (x := x) hfg hD hM₀ hg
      have hR1 : 1 ≤ R := by simp only [R]; linarith
      calc ‖dyadicSawtoothSum f δ x D‖
          ≤ 2 * M₀ * D := htriv
        _ ≤ (2 * D₀) * M₀ := by nlinarith
        _ ≤ C * M₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀
        _ ≤ C * M₀ * R := le_mul_of_one_le_right (mul_nonneg hC_pos.le hM₀) hR1
    · push Not at hD_small
      have hx_ge2 : 2 ≤ x := (hD₀_ge2.trans hD_small).trans hDx
      have hsmall : ((P + 1 : ℕ) : ℝ) * δ / D ≤ ε₀ := by
        have hgt : ((P + 1 : ℕ) : ℝ) * δ / ε₀ < D :=
          lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hD_small)
        rw [div_le_iff₀ hD_pos]
        linarith [(div_lt_iff₀ hε₀).mp hgt]
      rw [dyadicSawtoothSum_eq_bilinear hfg δ x hD]
      set F : ℕ → ℂ := fun m ↦ (g m / (m : ℂ)) *
        ∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
          (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)
      have hdisj : Disjoint (Finset.Icc 1 ⌊D⌋₊) (Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have hunion : Finset.Icc 1 ⌊D⌋₊ ∪ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊ = Finset.Icc 1 ⌊2 * D⌋₊ := by
        have hfl_le : ⌊D⌋₊ ≤ ⌊2 * D⌋₊ := Nat.floor_mono (by linarith)
        ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [← hunion, Finset.sum_union hdisj]
      -- High m ∈ Ioc ⌊D⌋₊ ⌊2 * D⌋₊
      have hhigh : ‖∑ m ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, F m‖ ≤ M₀ := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ m ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, ‖F m‖ ≤ M₀ / (2 * D) := fun m hm ↦ by
          have hm_mem : m ∈ Finset.Icc 1 ⌊2 * D⌋₊ := hunion ▸ Finset.mem_union_right _ hm
          have hm_gt : D < (m : ℝ) := (Nat.floor_lt hD_pos.le).mp (Finset.mem_Ioc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
          have hfl0 : ⌊D / (m : ℝ)⌋₊ = 0 :=
            Nat.floor_eq_zero.mpr ((div_lt_one hm_pos).mpr hm_gt)
          have hfl1 : ⌊2 * D / (m : ℝ)⌋₊ ≤ 1 := by
            have hlt2 : 2 * D / (m : ℝ) < ((2 : ℕ) : ℝ) := by
              rw [div_lt_iff₀ hm_pos]; norm_num; linarith
            have hlt : ⌊2 * D / (m : ℝ)⌋₊ < 2 := (Nat.floor_lt (by positivity)).mpr hlt2
            omega
          have hinner :
              ‖∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
                (CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)‖ ≤ 1 / 2 := by
            refine (norm_sum_le _ _).trans ?_
            have h1 : ∑ n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊,
                ‖(CircleMethod.sawtooth (x / ((m : ℝ) * (n : ℝ) + δ)) : ℂ)‖ ≤
                ∑ _n ∈ Finset.Ioc ⌊D / (m : ℝ)⌋₊ ⌊2 * D / (m : ℝ)⌋₊, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun n _ ↦ by
                rw [Complex.norm_real, Real.norm_eq_abs]; exact CircleMethod.abs_sawtooth_le_half _
            refine h1.trans ?_
            simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, hfl0, Nat.sub_zero]
            have hle1 : (⌊2 * D / (m : ℝ)⌋₊ : ℝ) ≤ 1 := by exact_mod_cast hfl1
            linarith
          simp only [F, norm_mul, norm_div, Complex.norm_natCast]
          calc ‖g m‖ / (m : ℝ) * _ ≤ (M₀ / D) * (1 / 2) :=
                mul_le_mul ((div_le_div_of_nonneg_right (hg m hm_mem) hm_pos.le).trans
                  (div_le_div_of_nonneg_left hM₀ hD_pos hm_gt.le)) hinner (norm_nonneg _)
                  (div_nonneg hM₀ hD_pos.le)
            _ = M₀ / (2 * D) := by ring
        calc ∑ m ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, ‖F m‖
            ≤ ∑ _m ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, M₀ / (2 * D) := Finset.sum_le_sum hterm
          _ = ((⌊2 * D⌋₊ - ⌊D⌋₊ : ℕ) : ℝ) * (M₀ / (2 * D)) := by simp [Nat.card_Ioc]
          _ ≤ (2 * D) * (M₀ / (2 * D)) := mul_le_mul_of_nonneg_right
              ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity)))
              (by positivity)
          _ = M₀ := by field_simp [hD_pos.ne']
      -- Low m ∈ Icc 1 ⌊D⌋₊
      have hlow :
          ‖∑ m ∈ Finset.Icc 1 ⌊D⌋₊, F m‖ ≤
            M₀ * ((1 + 2 * C_ep * κ⁻¹) * (1 + α⁻¹) * (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
              C₂ * (x ^ κ * D ^ (-2 * κ + lam) * Real.log x) + C₃ * (x⁻¹ * D ^ 2)) := by
        have hflD1 : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by simpa using hD)
        have hterm : ∀ m ∈ Finset.Icc 1 ⌊D⌋₊, ‖F m‖ ≤
            M₀ * ((1 + 2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) *
                (m : ℝ) ^ (-1 - α) +
              (2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-2 * κ + lam)) * (m : ℝ)⁻¹ +
              (4 * C_ep) * (x⁻¹ * D ^ 2) * ((m : ℝ) ^ 2)⁻¹) := fun m hm ↦ by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_mem : m ∈ Finset.Icc 1 ⌊2 * D⌋₊ := hunion ▸ Finset.mem_union_left _ hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hmD : (m : ℝ) ≤ D := (Nat.le_floor_iff hD_pos.le).mp (Finset.mem_Icc.mp hm).2
          have hinner := inner_sawtooth_bound_of_jet hκ_pos hκ1 hC_ep hδ hD hDx
            hm1 hmD hsmall h_ep
          simp only [F, norm_mul, norm_div, Complex.norm_natCast]
          have hgm : ‖g m‖ / (m : ℝ) ≤ M₀ * (m : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hg m hm_mem) (inv_nonneg.mpr hm_pos.le)
          refine (mul_le_mul hgm hinner (norm_nonneg _) (by positivity)).trans ?_
          have hm1_eq : (m : ℝ)⁻¹ * (m : ℝ) ^ (-lam * (1 + κ)⁻¹) = (m : ℝ) ^ (-1 - α) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; simp only [α]; ring
          have hm2_le : (m : ℝ)⁻¹ * (m : ℝ) ^ (κ - lam) ≤ (m : ℝ)⁻¹ :=
            mul_le_of_le_one_right (inv_nonneg.mpr hm_pos.le)
              (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by linarith))
          have hm3_eq : (m : ℝ)⁻¹ * (m : ℝ)⁻¹ = ((m : ℝ) ^ 2)⁻¹ := by field_simp [hm_pos.ne']
          have hstep2 : (m : ℝ)⁻¹ * ((2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-2 * κ + lam)) *
              (m : ℝ) ^ (κ - lam)) ≤
              (2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-2 * κ + lam)) * (m : ℝ)⁻¹ := by
            calc _ = (2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-2 * κ + lam)) *
                  ((m : ℝ)⁻¹ * (m : ℝ) ^ (κ - lam)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hm2_le (by positivity)
          have hrew : M₀ * (m : ℝ)⁻¹ *
              ((1 + 2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) *
                (m : ℝ) ^ (-lam * (1 + κ)⁻¹) +
              (2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-2 * κ + lam)) * (m : ℝ) ^ (κ - lam) +
              (4 * C_ep) * (x⁻¹ * D ^ 2) * (m : ℝ)⁻¹) =
            M₀ * ((1 + 2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) *
                ((m : ℝ)⁻¹ * (m : ℝ) ^ (-lam * (1 + κ)⁻¹)) +
              (m : ℝ)⁻¹ * ((2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-2 * κ + lam)) *
                (m : ℝ) ^ (κ - lam)) +
              (4 * C_ep) * (x⁻¹ * D ^ 2) * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹)) := by ring
          rw [hrew, hm1_eq, hm3_eq]
          exact mul_le_mul_of_nonneg_left (by linarith) hM₀
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hM₀
        have hs1 := sum_Icc_rpow_neg_one_sub_le hα_pos ⌊D⌋₊
        have hs2 : ∑ m ∈ Finset.Icc 1 ⌊D⌋₊, (m : ℝ)⁻¹ ≤ 3 * Real.log x := by
          have h1 := sum_Icc_inv_le_one_add_log ⌊D⌋₊ hflD1
          have hlog_le : Real.log (⌊D⌋₊ : ℝ) ≤ Real.log x :=
            Real.log_le_log (Nat.cast_pos.mpr hflD1) ((Nat.floor_le hD_pos.le).trans hDx)
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            linarith [Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))]
          have hlogx : (1 / 2 : ℝ) ≤ Real.log x :=
            hlog2.trans (Real.log_le_log two_pos hx_ge2)
          linarith
        have hs3 := sum_Icc_inv_sq_le_two ⌊D⌋₊
        have hb1 := mul_le_mul_of_nonneg_left hs1
          (show 0 ≤ (1 + 2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) by positivity)
        have hb2 := mul_le_mul_of_nonneg_left hs2
          (show 0 ≤ (2 * C_ep * κ⁻¹) * (x ^ κ * D ^ (-2 * κ + lam)) by positivity)
        have hb3 := mul_le_mul_of_nonneg_left hs3
          (show 0 ≤ (4 * C_ep) * (x⁻¹ * D ^ 2) by positivity)
        simp only [C₂, C₃]
        linarith
      -- Combine low and high m bounds
      have hC1_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have hC2_le : C₂ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hC3_le : C₃ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hadd : M₀ ≤ M₀ * (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) :=
        le_mul_of_one_le_right hM₀ ht1_ge1
      have h1 := mul_le_mul_of_nonneg_right hC1_le (show 0 ≤
        (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) by
        positivity)
      have h2 := mul_le_mul_of_nonneg_right hC2_le ht2_nn
      have h3 := mul_le_mul_of_nonneg_right hC3_le ht3_nn
      calc ‖(∑ m ∈ Finset.Icc 1 ⌊D⌋₊, F m) + ∑ m ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, F m‖
          ≤ ‖∑ m ∈ Finset.Icc 1 ⌊D⌋₊, F m‖ + ‖∑ m ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, F m‖ :=
            norm_add_le _ _
        _ ≤ M₀ * (C₁ * (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
              C₂ * (x ^ κ * D ^ (-2 * κ + lam) * Real.log x) + C₃ * (x⁻¹ * D ^ 2)) := by
            simp only [C₁]; linarith
        _ ≤ M₀ * (C * R) := by
            refine mul_le_mul_of_nonneg_left ?_ hM₀
            simp only [R]; linarith
        _ = C * M₀ * R := by ring

/-! ### Proposition 3.1 and witnesses -/

/-- Key dyadic sawtooth estimate for bounded $g$: if $f = \mathrm{id} \ast g$ with $g(n) \ll 1$,
$\delta \ge 0$, and $(\kappa, \lambda)$ is a finite-jet exponent pair, then uniformly for
$1 \le D \le x$,
$$\mathfrak{S}_\delta^f(x, D) \ll (x^\kappa D^{-\kappa + \lambda})^{1 / (1 + \kappa)} +
  x^\kappa D^{-2\kappa + \lambda} \log x + x^{-1} D^2.$$ -/
theorem proposition_3_1_bounded {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g)
    (hg : ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀)
    {δ κ lam : ℝ} (hδ : 0 ≤ δ)
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x D : ℝ}, 1 ≤ D → D ≤ x →
      ‖dyadicSawtoothSum f δ x D‖ ≤
        C * ((x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
          x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := hg
  obtain ⟨C₁, hC₁, hbd⟩ := dyadicSawtoothSum_bound_of_uniform hδ hpair
  set M₀ : ℝ := max C₀ 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C₁ * M₀, mul_pos hC₁ hM₀_pos, fun {x D} hD hDx ↦ ?_⟩
  exact hbd hfg hD hDx hM₀_pos.le fun m hm ↦
    (hC₀ m (Finset.mem_Icc.mp hm).1).trans (le_max_left _ _)

/-- Key dyadic sawtooth estimate under polynomial growth $g(n) \ll_\varepsilon n^\varepsilon$:
if $f = \mathrm{id} \ast g$, $\delta \ge 0$, $(\kappa, \lambda)$ is a finite-jet exponent pair,
and $\varepsilon > 0$, then uniformly for $1 \le D \le x$,
$$\mathfrak{S}_\delta^f(x, D) \ll D^\varepsilon
  \bigl((x^\kappa D^{-\kappa + \lambda})^{1 / (1 + \kappa)} +
  x^\kappa D^{-2\kappa + \lambda} \log x + x^{-1} D^2\bigr).$$ -/
theorem proposition_3_1_eps {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ ε)
    {δ κ lam ε : ℝ} (hδ : 0 ≤ δ)
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x D : ℝ}, 1 ≤ D → D ≤ x →
      ‖dyadicSawtoothSum f δ x D‖ ≤
        C * D ^ ε * ((x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
          x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := hg ε hε
  obtain ⟨C₁, hC₁, hbd⟩ := dyadicSawtoothSum_bound_of_uniform hδ hpair
  set M₁ : ℝ := max C₀ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C₁ * M₁ * (2 : ℝ) ^ ε, by positivity, fun {x D} hD hDx ↦ ?_⟩
  have hD_pos : 0 < D := by linarith
  have hres := hbd hfg hD hDx (show 0 ≤ M₁ * (2 : ℝ) ^ ε * D ^ ε by positivity) fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : (m : ℝ) ≤ 2 * D :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm).2
    have hpow_le : (m : ℝ) ^ ε ≤ (2 : ℝ) ^ ε * D ^ ε := by
      rw [← Real.mul_rpow two_pos.le hD_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le hε.le
    calc ‖g m‖ ≤ C₀ * (m : ℝ) ^ ε := hC₀ m hm1
      _ ≤ M₁ * (m : ℝ) ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ M₁ * ((2 : ℝ) ^ ε * D ^ ε) := mul_le_mul_of_nonneg_left hpow_le hM₁_pos.le
      _ = M₁ * (2 : ℝ) ^ ε * D ^ ε := by ring
  simpa [mul_assoc] using hres

/-- Specialization of the $D^\varepsilon$-weighted dyadic sawtooth estimate to bounded $g$. -/
theorem proposition_3_1_eps_of_bounded {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g)
    (hg : ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀)
    {δ κ lam ε : ℝ} (hδ : 0 ≤ δ)
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x D : ℝ}, 1 ≤ D → D ≤ x →
      ‖dyadicSawtoothSum f δ x D‖ ≤
        C * D ^ ε * ((x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
          x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := proposition_3_1_bounded hfg hg hδ hpair
  refine ⟨C, hC, fun {x D} hD hDx ↦ (hbd hD hDx).trans ?_⟩
  have hD_pos : 0 < D := by linarith
  have hx_pos : 0 < x := by linarith
  have hDe : 1 ≤ D ^ ε := Real.one_le_rpow hD hε.le
  have hR_nn : 0 ≤ (x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
      x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2 := by
    have ⟨hκ0, _, hlam0, _, _⟩ := CircleMethod.isFiniteJetExponentPair_iff.mp hpair
    have h1 := one_le_target_first_term hκ0 hlam0 hD hDx
    have h2 : 0 ≤ x ^ κ * D ^ (-2 * κ + lam) * Real.log x :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have h3 : 0 ≤ x⁻¹ * D ^ 2 := by positivity
    linarith
  calc C * ((x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
          x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2)
      = C * 1 * ((x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
          x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2) := by ring
    _ ≤ C * D ^ ε * ((x ^ κ * D ^ (-κ + lam)) ^ ((1 + κ)⁻¹) +
          x ^ κ * D ^ (-2 * κ + lam) * Real.log x + x⁻¹ * D ^ 2) := by gcongr

/-- Non-vacuity witness showing that the hypotheses of the dyadic sawtooth estimates are jointly
inhabited on the canonical convolution $f = \mathrm{id} \ast \mathbb{1}_{\mathbb{P}}$ with
$\delta = 1$, $(\kappa, \lambda) = (1/2, 1/2)$, and $\varepsilon = 1/4$. -/
theorem proposition_3_1_nonvacuous :
    ∃ (f g : ArithmeticFunction ℂ) (δ κ lam ε : ℝ),
      f = idArith * g ∧
      (∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀) ∧
      (∀ ε' : ℝ, 0 < ε' → ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ ε') ∧
      0 ≤ δ ∧
      CircleMethod.IsFiniteJetExponentPair κ lam ∧
      0 < ε := by
  refine ⟨idArith * primeIndicator, primeIndicator, 1, 1 / 2, 1 / 2, 1 / 4, rfl,
    ⟨1, fun n _ ↦ norm_primeIndicator_le_one n⟩, ?_, zero_le_one,
    CircleMethod.isFiniteJetExponentPair_half_half, by norm_num⟩
  intro ε' hε'
  refine ⟨1, fun n hn ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε' := Real.one_le_rpow (by exact_mod_cast hn) hε'.le
  linarith [norm_primeIndicator_le_one n]

end Papers.arxiv_2205_08773
