module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_07580.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2212_07580.BehrendLemma
import Papers.arxiv_2212_07580.TriColorSumFreeGraph

/-!
# Tri-Color Sum-Free Binary Tuples and Stronger Fixed-Size Hypergraph Matchings

Lean 4 formalizations (under standard Lean axioms) of Proposition `prop-t-color-sum-free` and
Theorem `thm-fixed-t-F-stronger` from Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov,
*Sharp bounds for rainbow matchings in hypergraphs* (`main.tex`,
Section 4.1).

## Main declarations

* `Papers.arxiv_2212_07580.exists_tColor_sumFree_binary_tuples` (`prop-t-color-sum-free`,
  lines 292–301): for `t ≥ 3`, produces `C_t ≥ 0` and for positive `t ∣ n` a family of
  `N ≥ (t^t / (t - 1)^(t - 1))^(n/t - C_t √n)` weight-`n/t` binary `t`-tuples summing to `1` iff
  all `t` indices agree.
* `Papers.arxiv_2212_07580.exists_matchings_fixed_t_stronger` (`thm-fixed-t-F-stronger`,
  lines 311–331): for `t ≥ 2`, produces `D_t ≥ 0` and for `r ≥ 2` matchings of size `t` on
  `t * r` vertices with `N ≥ (t^t / (t - 1)^(t - 1))^(r - D_t √r)` and unique-color disjointness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph Finset
open scoped BigOperators

/-! ### Main theorems (`prop-t-color-sum-free` and `thm-fixed-t-F-stronger`) -/

section MainTheorems

private lemma exists_tColor_sumFree_binary_tuples_r1 {t : ℕ} (ht : 3 ≤ t) (C_t : ℝ)
    (hCt : 1 ≤ C_t) :
    ∃ (N : ℕ) (x : Fin t → Fin N → Fin t → Fin 2),
      ((t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1)) ^
          ((t : ℝ) / (t : ℝ) - C_t * Real.sqrt (t : ℝ)) ≤ (N : ℝ) ∧
      (∀ j : Fin t → Fin N,
        (∀ s : Fin t, ∑ i : Fin t, (x i (j i) s).val = 1) ↔ ∀ a b : Fin t, j a = j b) ∧
      (∀ (i : Fin t) (h : Fin N),
        (Finset.univ.filter fun s : Fin t ↦ x i h s = 1).card = t / t) := by
  refine ⟨1, fun i _ s ↦ if s = i then 1 else 0, ?_, ?_, ?_⟩
  · have hbase1 : (1 : ℝ) ≤ (t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1) :=
      le_trans (by exact_mod_cast (by omega : 1 ≤ t)) (base_gt_nat ht).le
    have hsqrt : 1 ≤ Real.sqrt (t : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ t))
    have hexp : (t : ℝ) / (t : ℝ) - C_t * Real.sqrt (t : ℝ) ≤ 0 := by
      rw [div_self (by positivity)]; nlinarith
    exact_mod_cast Real.rpow_le_one_of_one_le_of_nonpos hbase1 hexp
  · intro j; refine ⟨fun _ a b ↦ Subsingleton.elim _ _, fun _ s ↦ ?_⟩
    rw [Finset.sum_eq_single s (fun i _ his ↦ by simp [Ne.symm his]) (by simp)]; simp
  · intro i _; rw [show (Finset.univ.filter fun s : Fin t ↦
      (if s = i then (1 : Fin 2) else 0) = 1) = {i} by ext s; simp,
      Finset.card_singleton, Nat.div_self (by omega)]

private lemma real_N_lower_bound {t m n A K P R N : ℕ} (ht : 3 ≤ t) (hm : 1 ≤ m)
    (hn : n = t * (m + 1)) (hA1 : 1 ≤ A) (hR1 : 1 ≤ R) (hP_pos : 0 < P)
    (hP_pow : P ≤ t ^ (2 * n)) (hP_ub : P ≤ 4 * t ^ (t + 1) * K)
    (hK_ub : K ^ (t - 2) ≤ 2 ^ (t - 2) * A) (hR_lb :
      (P : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ))) ≤ (R : ℝ))
    (hf₀ : (t * m).choose m * A * R ≤ 2 * P ^ (t - 1) * N) :
    ((t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1)) ^
      ((n : ℝ) / (t : ℝ) - ((t ^ 2 + t + 27 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) ≤ (N : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn]; positivity
  have hP_le_R : (P : ℝ) ≤ (R : ℝ) * (t : ℝ) ^ (24 * Real.sqrt (n : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
    have hlogP : Real.log (P : ℝ) ≤ (2 * (n : ℝ)) * Real.log (t : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast hP_pos)
        (by exact_mod_cast hP_pow : (P : ℝ) ≤ ((t ^ (2 * n) : ℕ) : ℝ))
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt_le : Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ)) ≤
        2 * Real.sqrt (n : ℝ) * Real.log (t : ℝ) := by
      have hsq : Real.sqrt (2 * (n : ℝ) * Real.log (t : ℝ) * Real.log (t : ℝ)) =
          Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.log (t : ℝ) := by
        rw [mul_assoc (2 * (n : ℝ)), ← sq, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hlog_nn, Real.sqrt_mul (by norm_num)]
      exact ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlogP hlog_nn)).trans_eq hsq).trans
        (by gcongr)
    calc (P : ℝ) = (P : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ))) *
          Real.exp (12 * Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (R : ℝ) * Real.exp (24 * Real.sqrt (n : ℝ) * Real.log (t : ℝ)) :=
          mul_le_mul hR_lb (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = (R : ℝ) * (t : ℝ) ^ (24 * Real.sqrt (n : ℝ)) := by
          rw [Real.rpow_def_of_pos ht_pos]; ring_nf
  have h2P_tm2 : 2 * P ^ (t - 2) ≤ t ^ (t ^ 2 + t) * A := by
    have hP_tm2 : P ^ (t - 2) ≤ (8 * t ^ (t + 1)) ^ (t - 2) * A := calc
      P ^ (t - 2) ≤ (4 * t ^ (t + 1)) ^ (t - 2) * K ^ (t - 2) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hP_ub _
      _ ≤ (4 * t ^ (t + 1)) ^ (t - 2) * (2 ^ (t - 2) * A) := Nat.mul_le_mul_left _ hK_ub
      _ = (8 * t ^ (t + 1)) ^ (t - 2) * A := by rw [← mul_assoc, ← mul_pow]; ring_nf
    have h8_le : 8 * t ^ (t + 1) ≤ t ^ (t + 3) := by
      conv_rhs => rw [show t + 3 = 2 + (t + 1) by omega, pow_add]
      exact Nat.mul_le_mul_right (t ^ (t + 1)) (show 8 ≤ t ^ 2 by nlinarith)
    have hexp2 : (t + 3) * (t - 2) + 1 ≤ t ^ 2 + t := by zify [show 2 ≤ t by omega]; nlinarith
    calc 2 * P ^ (t - 2) ≤ 2 * ((t ^ (t + 3)) ^ (t - 2) * A) := Nat.mul_le_mul_left _
          (hP_tm2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h8_le _)))
      _ ≤ t * t ^ ((t + 3) * (t - 2)) * A := by
          rw [← mul_assoc, ← pow_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ t ^ (t ^ 2 + t) * A := by
          rw [← pow_succ']; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hexp2)
  have hN_nat : (t * m).choose m * R ≤ t ^ (t ^ 2 + t) * P * N := Nat.le_of_mul_le_mul_right (calc
    (t * m).choose m * R * A = (t * m).choose m * A * R := by ring
    _ ≤ 2 * P ^ (t - 1) * N := hf₀
    _ = (2 * P ^ (t - 2)) * P * N := by rw [show t - 1 = (t - 2) + 1 by omega, pow_succ]; ring
    _ ≤ (t ^ (t ^ 2 + t) * A) * P * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2P_tm2)
    _ = t ^ (t ^ 2 + t) * P * N * A := by ring) hA1
  have hpow_nat : t ^ (t * m) * R ≤
      (t * m + 1) * (t - 1) ^ ((t - 1) * m) * (t ^ (t ^ 2 + t) * P * N) :=
    (Nat.mul_le_mul_right R (nat_pow_le_choose_mul (by omega))).trans_eq (by ring) |>.trans
      (Nat.mul_le_mul_left _ hN_nat)
  have h1 : ((t * m + 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ (2 * Real.sqrt (n : ℝ)) :=
    (by exact_mod_cast (by rw [hn]; nlinarith : t * m + 1 ≤ n + 1) : ((t * m + 1 : ℕ) : ℝ) ≤
      (n : ℝ) + 1).trans (two_mul_le_pow_sqrt ht (by rw [hn]; nlinarith))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
  have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by rw [hn]; nlinarith : 1 ≤ n))
  let base : ℝ := (t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1)
  have hbase_gt : (t : ℝ) < base := base_gt_nat ht
  have hcancelR : (t : ℝ) ^ (t * m) ≤ ((t - 1 : ℕ) : ℝ) ^ ((t - 1) * m) *
      ((t : ℝ) ^ ((t ^ 2 + t : ℕ) : ℝ) * (t : ℝ) ^ (26 * Real.sqrt (n : ℝ)) * (N : ℝ)) := by
    refine le_of_mul_le_mul_right ?_ hR_pos
    calc (t : ℝ) ^ (t * m) * (R : ℝ)
        ≤ ((t * m + 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) ^ ((t - 1) * m) *
            ((t : ℝ) ^ (t ^ 2 + t) * (P : ℝ) * (N : ℝ)) := by exact_mod_cast hpow_nat
      _ ≤ (t : ℝ) ^ (2 * Real.sqrt (n : ℝ)) * ((t - 1 : ℕ) : ℝ) ^ ((t - 1) * m) *
            ((t : ℝ) ^ (t ^ 2 + t) * ((R : ℝ) * (t : ℝ) ^ (24 * Real.sqrt (n : ℝ))) *
              (N : ℝ)) := by gcongr
      _ = ((t - 1 : ℕ) : ℝ) ^ ((t - 1) * m) * ((t : ℝ) ^ ((t ^ 2 + t : ℕ) : ℝ) *
            (t : ℝ) ^ (26 * Real.sqrt (n : ℝ)) * (N : ℝ)) * (R : ℝ) := by
          rw [Real.rpow_natCast, show (26 : ℝ) * Real.sqrt (n : ℝ) =
            2 * Real.sqrt (n : ℝ) + 24 * Real.sqrt (n : ℝ) by ring, Real.rpow_add ht_pos]; ring
  have hdiv_tm1 : base ^ (m : ℝ) ≤
      (t : ℝ) ^ (((t ^ 2 + t + 26 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) * (N : ℝ) := by
    rw [Real.rpow_natCast, div_pow, ← pow_mul, ← pow_mul, div_le_iff₀ (pow_pos htm1_pos _),
      mul_comm _ (((t - 1 : ℕ) : ℝ) ^ ((t - 1) * m))]
    refine hcancelR.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N)) (pow_nonneg htm1_pos.le _))
    rw [← Real.rpow_add ht_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ t))
      (by push_cast; nlinarith)
  have hdiv_base :
      base ^ ((m : ℝ) - ((t ^ 2 + t + 26 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) ≤ (N : ℝ) := by
    rw [Real.rpow_sub (by positivity), div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
      mul_comm (N : ℝ)]
    exact hdiv_tm1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht_pos.le hbase_gt.le (by positivity)) (Nat.cast_nonneg N))
  have hexp_le : (n : ℝ) / (t : ℝ) - ((t ^ 2 + t + 27 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤
      (m : ℝ) - ((t ^ 2 + t + 26 : ℕ) : ℝ) * Real.sqrt (n : ℝ) := by
    have hnt : (n : ℝ) / (t : ℝ) = (m : ℝ) + 1 := by rw [hn]; push_cast; field_simp
    rw [hnt]; push_cast; nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le
    (le_trans (by exact_mod_cast (by omega : 1 ≤ t)) hbase_gt.le) hexp_le).trans hdiv_base

private lemma exists_tColor_sumFree_binary_tuples_main {t m n : ℕ} (ht : 3 ≤ t) (hm : 1 ≤ m)
    (hn : n = t * (m + 1)) :
    ∃ (N : ℕ) (x : Fin t → Fin N → Fin n → Fin 2),
      ((t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1)) ^
        ((n : ℝ) / (t : ℝ) - ((t ^ 2 + t + 27 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) ≤ (N : ℝ) ∧
      (∀ j : Fin t → Fin N,
        (∀ s : Fin n, ∑ i : Fin t, (x i (j i) s).val = 1) ↔ ∀ a b : Fin t, j a = j b) ∧
      (∀ (i : Fin t) (h : Fin N),
        (Finset.univ.filter fun s : Fin n ↦ x i h s = 1).card = n / t) := by
  classical
  let e : Fin n ≃ Fin t ⊕ Fin (t * m) :=
    (finCongr (by rw [hn]; ring : n = t + t * m)).trans finSumFinEquiv.symm
  let A : ℕ := balancedCount m (t - 1); have hA1 : 1 ≤ A := balancedCount_pos m (t - 1)
  let hKEx : ∃ k, A ≤ k ^ (t - 2) := ⟨A, Nat.le_self_pow (by omega : t - 2 ≠ 0) A⟩
  let K : ℕ := Nat.find hKEx; have hAK : A ≤ K ^ (t - 2) := Nat.find_spec hKEx
  have hK1 : 1 ≤ K := by by_contra h; rw [show K = 0 by omega, zero_pow (by omega)] at hAK; omega
  have hK_ub : K ^ (t - 2) ≤ 2 ^ (t - 2) * A := by
    by_cases hK2 : 2 ≤ K
    · have hltA := lt_of_not_ge (Nat.find_min hKEx (by omega : K - 1 < K))
      calc K ^ (t - 2) ≤ (2 * (K - 1)) ^ (t - 2) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (t - 2) * (K - 1) ^ (t - 2) := mul_pow ..
        _ ≤ 2 ^ (t - 2) * A := Nat.mul_le_mul_left _ hltA.le
    · rw [show K = 1 by omega, one_pow]; exact Nat.mul_pos (pow_pos (by omega) _) hA1
  have hbal : ∀ a, 1 ≤ a → a ≤ t - 1 → balancedCount m a ≤ K ^ (a - 1) := fun a ha1 hat ↦
    le_of_pow_le_pow_left₀ (by omega : t - 2 ≠ 0) (Nat.zero_le _) <| calc
      balancedCount m a ^ (t - 2) ≤ A ^ (a - 1) := balancedCount_logConvex ha1 hat
      _ ≤ (K ^ (t - 2)) ^ (a - 1) := Nat.pow_le_pow_left hAK _
      _ = (K ^ (a - 1)) ^ (t - 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hA_le : A ≤ t ^ (t * m) := by
    have hbal_eq := balancedFuns_card m (Finset.univ : Finset (Fin (t - 1)))
      (Finset.univ : Finset (Fin ((t - 1) * m))) (by simp)
    rw [Finset.card_fin] at hbal_eq
    have hinj : (balancedFuns (Finset.univ : Finset (Fin ((t - 1) * m)))
        (Finset.univ : Finset (Fin (t - 1))) m).card ≤ (t - 1) ^ ((t - 1) * m) := by
      refine (Finset.card_le_card_of_injOn (fun f u ↦ (f u).getD ⟨0, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) fun f₁ hf₁ f₂ hf₂ heq ↦ funext fun u ↦ ?_).trans_eq
        (by simp)
      obtain ⟨_, _, h₁⟩ := (mem_balancedFuns.mp hf₁).1 u (Finset.mem_univ _)
      obtain ⟨_, _, h₂⟩ := (mem_balancedFuns.mp hf₂).1 u (Finset.mem_univ _)
      simpa [h₁, h₂] using congr_fun heq u
    exact hbal_eq.symm.trans_le (hinj.trans <| (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))))
  have hK_le : K ≤ t ^ (t * m + 1) := by
    have hKm1 : K - 1 ≤ A := if hK2 : 2 ≤ K then (Nat.le_self_pow (by omega : t - 2 ≠ 0)
      (K - 1)).trans (lt_of_not_ge (Nat.find_min hKEx (by omega : K - 1 < K))).le else by omega
    calc K ≤ t ^ (t * m) + 1 := by omega
      _ ≤ t * t ^ (t * m) := by have := Nat.one_le_pow (t * m) t (by omega); nlinarith
      _ = t ^ (t * m + 1) := (pow_succ' t (t * m)).symm
  obtain ⟨P, hP_prime, hPK, hP_ub⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * t ^ (t + 1) * K) (by positivity)
  have : Fact (Nat.Prime P) := ⟨hP_prime⟩; have : NeZero P := ⟨hP_prime.ne_zero⟩
  have htP : t ≤ P := Nat.le_trans ((Nat.le_self_pow (by omega) t).trans
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hK1))) hPK.le
  have hP_pow : P ≤ t ^ (2 * n) := calc
    P ≤ 4 * t ^ (t + 1) * K := by linarith
    _ ≤ t ^ 2 * t ^ (t + 1) * t ^ (t * m + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith) le_rfl) hK_le
    _ = t ^ (t * m + t + 4) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ t ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by rw [hn]; nlinarith)
  obtain ⟨R, y, hR1, hR_lb, hy, hy_inj⟩ :=
    exists_behrend_sumFree_tuples_injective t P ht hP_prime htP
  obtain ⟨f₀, hf₀⟩ :=
    exists_good_linear_map ht hm (by omega : 2 < P) e hn hy hy_inj hK1 hbal hPK
  let GoodSet := (tupleSet t m).filter fun z ↦ isCand e y z f₀ ∧
    ∀ z' ∈ tupleSet t m, isCand e y z' f₀ → (∃ i₀ : Fin t, z' i₀ = z i₀) → z' = z
  let N := GoodSet.card; let eG : Fin N ≃ GoodSet := (Finset.equivFin GoodSet).symm
  let x : Fin t → Fin N → Fin n → Fin 2 := fun i h s ↦ (eG h).1 i (e s)
  have hf₀' : (t * m).choose m * A * R ≤ 2 * P ^ (t - 1) * N := by
    change _ ≤ 2 * P ^ (t - 1) * GoodSet.card
    rw [← show (tupleSet t m).card = (t * m).choose m * A by
      rw [card_tupleSet, show t = (t - 1) + 1 by omega, balancedCount_succ]]
    simpa only [mul_assoc] using hf₀
  refine ⟨N, x, real_N_lower_bound ht hm hn hA1 hR1 (by omega) hP_pow (by linarith) hK_ub hR_lb
      hf₀', ?_, ?_⟩
  · intro j; refine ⟨fun hsum ↦ ?_, fun hconst s ↦ ?_⟩
    · let z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2 := fun i u ↦ (eG (j i)).1 i u
      have hz'_mem : z' ∈ tupleSet t m := mem_tupleSet.mpr ⟨fun i a ↦ (mem_tupleSet.mp
          (Finset.mem_filter.mp (eG (j i)).2).1).1 i a,
        fun u ↦ by simpa [z', x] using hsum (e.symm (Sum.inr u)),
        fun i ↦ (mem_tupleSet.mp (Finset.mem_filter.mp (eG (j i)).2).1).2.2 i⟩
      have huniq : ∀ a : Fin t, z' = (eG (j a)).1 := fun a ↦
        (Finset.mem_filter.mp (eG (j a)).2).2.2 z' hz'_mem
          (fun i ↦ by
            have hi := (Finset.mem_filter.mp (eG (j i)).2).2.1 i
            have hv : toVec (P := P) e z' i = toVec (P := P) e (eG (j i)).1 i := by
              ext s; simp [z']
            rwa [hv]) ⟨a, rfl⟩
      intro a b; exact eG.injective (Subtype.ext ((huniq a).symm.trans (huniq b)))
    · have hj_eq : ∀ i : Fin t, j i = j ⟨0, by omega⟩ := fun i ↦ hconst i ⟨0, by omega⟩
      simp_rw [x, hj_eq]
      exact mem_tupleSet_sum_val (Finset.mem_filter.mp (eG (j ⟨0, by omega⟩)).2).1 (e s)
  · intro i h; have hz := (Finset.mem_filter.mp (eG h).2).1
    have hbij : (Finset.univ.filter fun s : Fin n ↦ x i h s = 1).card =
        (Finset.univ.filter fun u : Fin t ⊕ Fin (t * m) ↦ (eG h).1 i u = 1).card :=
      Finset.card_bij (fun s _ ↦ e s) (fun _ hs ↦ by simpa [x] using hs)
        (fun _ _ _ _ h ↦ e.injective h) (fun u hu ↦ ⟨e.symm u, by simpa [x] using hu, by simp⟩)
    have hcard_inl : (Finset.univ.filter fun a : Fin t ↦ (eG h).1 i (Sum.inl a) = 1).card = 1 := by
      rw [show (Finset.univ.filter fun a : Fin t ↦ (eG h).1 i (Sum.inl a) = 1) = {i} by
        ext a; simp [(mem_tupleSet.mp hz).1 i a, eq_comm], Finset.card_singleton]
    have hcard_sum : (Finset.univ.filter fun u : Fin t ⊕ Fin (t * m) ↦ (eG h).1 i u = 1).card =
        (Finset.univ.filter fun a : Fin t ↦ (eG h).1 i (Sum.inl a) = 1).card +
        (Finset.univ.filter fun u : Fin (t * m) ↦ (eG h).1 i (Sum.inr u) = 1).card := by
      rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩
          (s := Finset.univ.filter fun a : Fin t ↦ (eG h).1 i (Sum.inl a) = 1),
        ← Finset.card_map ⟨Sum.inr, Sum.inr_injective⟩
          (s := Finset.univ.filter fun u : Fin (t * m) ↦ (eG h).1 i (Sum.inr u) = 1),
        ← Finset.card_union_of_disjoint]
      · congr 1; ext (a | u) <;> simp
      · exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩; cases h
    rw [hbij, hcard_sum, hcard_inl, mem_tupleSet_card_inr hz i, hn,
      Nat.mul_div_right _ (by omega)]; ring

/-- Proposition `prop-t-color-sum-free` of Pohoata–Sauermann–Zakharov (`arXiv:2212.07580`):
for every fixed `t ≥ 3`, there exists `C_t ≥ 0` such that for every positive `n` divisible by `t`,
there exist `N ≥ (t^t / (t - 1)^(t - 1))^(n / t - C_t * √n)` and a collection of `t`-tuples of
binary vectors `x i h : Fin n → Fin 2` of Hamming weight `n / t` whose coordinatewise sum equals
the all-ones vector if and only if all `t` chosen indices agree. -/
theorem exists_tColor_sumFree_binary_tuples (t : ℕ) (ht : 3 ≤ t) :
    ∃ C_t : ℝ, 0 ≤ C_t ∧ ∀ n : ℕ, 0 < n → t ∣ n →
      ∃ (N : ℕ) (x : Fin t → Fin N → Fin n → Fin 2),
        ((t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1)) ^
            ((n : ℝ) / (t : ℝ) - C_t * Real.sqrt (n : ℝ)) ≤ (N : ℝ) ∧
        (∀ j : Fin t → Fin N,
          (∀ s : Fin n, ∑ i : Fin t, (x i (j i) s).val = 1) ↔ ∀ a b : Fin t, j a = j b) ∧
        (∀ (i : Fin t) (h : Fin N),
          (Finset.univ.filter fun s : Fin n ↦ x i h s = 1).card = n / t) := by
  refine ⟨((t ^ 2 + t + 27 : ℕ) : ℝ), by positivity, fun n hn ⟨r, hr⟩ ↦ ?_⟩
  subst hr; have hr1 : 1 ≤ r := Nat.pos_of_mul_pos_left hn
  by_cases h : r = 1
  · subst h; rw [mul_one]
    exact exists_tColor_sumFree_binary_tuples_r1 ht _
      (by exact_mod_cast (by omega : 1 ≤ t ^ 2 + t + 27))
  · exact exists_tColor_sumFree_binary_tuples_main (m := r - 1) ht (by omega)
      (by rw [Nat.sub_add_cancel hr1])

private lemma exists_matchings_fixed_t_stronger_two (r : ℕ) (hr : 2 ≤ r) :
    ∃ (N : ℕ) (M : Fin N → Finset (Finset (Fin (2 * r)))),
      ((2 : ℝ) ^ 2 / ((2 - 1 : ℕ) : ℝ) ^ (2 - 1)) ^ ((r : ℝ) - 4 * Real.sqrt (r : ℝ)) ≤ (N : ℝ) ∧
      (∀ j : Fin N, IsSizedMatching (complete r (Fin (2 * r))) 2 (M j)) ∧
      (∀ (j : Fin 2 → Fin N) (e : Fin 2 → Finset (Fin (2 * r))),
        (∀ i : Fin 2, e i ∈ M (j i)) → Pairwise (fun a b ↦ Disjoint (e a) (e b)) →
          ∀ a b : Fin 2, j a = j b) := by
  let v₀ : Fin (2 * r) := ⟨0, by omega⟩
  let S := (complete r (Fin (2 * r))).edges.filter (v₀ ∈ ·)
  let N := S.card; let eS : Fin N ≃ S := (Finset.equivFin S).symm
  let M : Fin N → Finset (Finset (Fin (2 * r))) := fun j ↦ {(eS j).1, (eS j).1ᶜ}
  have hS_neg : S.card = ((complete r (Fin (2 * r))).edges.filter (v₀ ∉ ·)).card :=
    Finset.card_bij (fun e _ ↦ eᶜ)
      (fun e he ↦ by
        rw [Finset.mem_filter, mem_edges_complete] at he ⊢
        exact ⟨by rw [Finset.card_compl, Fintype.card_fin, he.1]; omega, by simpa using he.2⟩)
      (fun _ _ _ _ h ↦ compl_injective h)
      (fun e he ↦ by
        rw [Finset.mem_filter, mem_edges_complete] at he
        exact ⟨eᶜ, Finset.mem_filter.mpr ⟨mem_edges_complete.mpr (by
          rw [Finset.card_compl, Fintype.card_fin, he.1]; omega),
          Finset.mem_compl.mpr he.2⟩, compl_compl e⟩)
  have hchoose_eq : (2 * r).choose r = 2 * N := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (complete r (Fin (2 * r))).edges) (p := fun e ↦ v₀ ∈ e)
    rw [card_edges_complete, Fintype.card_fin] at hcard; change S.card + _ = _ at hcard
    rw [← hS_neg] at hcard; omega
  refine ⟨N, M, ?_, ?_, ?_⟩
  · have hnat : 2 ^ (2 * r) ≤ (2 * r + 1) * (2 * N) := by
      simpa [hchoose_eq] using nat_pow_le_choose_mul (t := 2) (m := r) (le_refl 2)
    have h4r : (4 : ℝ) ^ r ≤ 8 * (r : ℝ) * (N : ℝ) := by
      have h1 : (2 : ℝ) ^ (2 * r) ≤ ((2 * r + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) := by exact_mod_cast hnat
      have h2 : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by rw [pow_mul]; norm_num
      have h3 : ((2 * r + 1 : ℕ) : ℝ) * 2 ≤ 8 * (r : ℝ) := by
        push_cast; linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hexp : 8 * (r : ℝ) ≤ (4 : ℝ) ^ (4 * Real.sqrt (r : ℝ)) := by
      have hx : 0 ≤ 4 * Real.sqrt (r : ℝ) := by positivity
      have hquad : 8 * (r : ℝ) ≤ Real.exp (4 * Real.sqrt (r : ℝ)) := by
        have hq := Real.quadratic_le_exp_of_nonneg hx
        have hsq : (4 * Real.sqrt (r : ℝ)) ^ 2 / 2 = 8 * (r : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        linarith [Real.sqrt_nonneg (r : ℝ)]
      exact (hquad.trans_eq (Real.exp_one_rpow _).symm).trans
        (Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) hx)
    rw [show ((2 : ℝ) ^ 2 / ((2 - 1 : ℕ) : ℝ) ^ (2 - 1)) = 4 by norm_num,
      Real.rpow_sub (by norm_num), div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _),
      Real.rpow_natCast, mul_comm (N : ℝ)]
    exact h4r.trans (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg N))
  · intro j; have hj_mem := Finset.mem_filter.mp (eS j).2
    have hj_card : (eS j).1.card = r := mem_edges_complete.mp hj_mem.1
    have hjc : (eS j).1ᶜ.card = r := by rw [Finset.card_compl, Fintype.card_fin, hj_card]; omega
    have hne : (eS j).1 ≠ (eS j).1ᶜ := fun h ↦ (Finset.mem_compl.mp (h ▸ hj_mem.2)) hj_mem.2
    refine isSizedMatching_iff.mpr ⟨fun x hx ↦ ?_, fun u hu v hv huv ↦ ?_, Finset.card_pair hne⟩
    · simp only [M, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_edges_complete.mpr (by assumption)
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl huv | exact disjoint_compl_right | exact disjoint_compl_left
  · intro j e he hdisj
    have hdisj01 : Disjoint (e 0) (e 1) := hdisj (by decide)
    have hcard : ∀ k : Fin 2, (e k).card = r := fun k ↦ by
      rcases Finset.mem_insert.mp (he k) with hk | hk
      · rw [hk]; exact mem_edges_complete.mp (Finset.mem_filter.mp (eS (j k)).2).1
      · rw [Finset.mem_singleton.mp hk, Finset.card_compl, Fintype.card_fin,
          mem_edges_complete.mp (Finset.mem_filter.mp (eS (j k)).2).1]; omega
    have huniv : e 0 ∪ e 1 = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_union_of_disjoint hdisj01, hcard 0, hcard 1, Fintype.card_fin]; ring)
    have hcomp : e 1 = (e 0)ᶜ := by
      ext x; simp only [Finset.mem_compl]
      exact ⟨fun hx1 hx0 ↦ Finset.disjoint_left.mp hdisj01 hx0 hx1,
        fun hx0 ↦ (Finset.mem_union.mp (huniv ▸ Finset.mem_univ x)).resolve_left hx0⟩
    have hv0 : v₀ ∈ (eS (j 0)).1 := (Finset.mem_filter.mp (eS (j 0)).2).2
    have hv1 : v₀ ∈ (eS (j 1)).1 := (Finset.mem_filter.mp (eS (j 1)).2).2
    have hj01 : j 0 = j 1 := by
      rcases Finset.mem_insert.mp (he 0) with h0 | h0 <;>
        rcases Finset.mem_insert.mp (he 1) with h1 | h1
      · exact absurd (h0 ▸ h1 ▸ hdisj01) fun hd ↦ Finset.disjoint_left.mp hd hv0 hv1
      · rw [Finset.mem_singleton.mp h1, h0] at hcomp
        exact eS.injective (Subtype.ext (compl_injective hcomp.symm))
      · rw [Finset.mem_singleton.mp h0, h1, compl_compl] at hcomp
        exact eS.injective (Subtype.ext hcomp.symm)
      · have hu := huniv ▸ Finset.mem_univ v₀
        rw [Finset.mem_singleton.mp h0, Finset.mem_singleton.mp h1,
          Finset.mem_union, Finset.mem_compl, Finset.mem_compl] at hu; tauto
    intro a b; fin_cases a <;> fin_cases b <;> first | rfl | exact hj01 | exact hj01.symm

private lemma matchings_of_tColor_sumFree {t r N : ℕ} (hr : 2 ≤ r)
    (x : Fin t → Fin N → Fin (t * (r - 1)) → Fin 2)
    (hx_sum : ∀ j : Fin t → Fin N,
      (∀ s, ∑ i : Fin t, (x i (j i) s).val = 1) ↔ ∀ a b : Fin t, j a = j b)
    (hx_wt : ∀ i j, (Finset.univ.filter fun s ↦ x i j s = 1).card = r - 1) :
    ∃ M : Fin N → Finset (Finset (Fin (t * r))),
      (∀ j : Fin N, IsSizedMatching (complete r (Fin (t * r))) t (M j)) ∧
      (∀ (j : Fin t → Fin N) (e : Fin t → Finset (Fin (t * r))),
        (∀ i : Fin t, e i ∈ M (j i)) → Pairwise (fun a b ↦ Disjoint (e a) (e b)) →
          ∀ a b : Fin t, j a = j b) := by
  have hsum_eq : t * (r - 1) + t = t * r := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right t (by omega))]
  obtain ⟨eV⟩ : Nonempty (Fin (t * (r - 1)) ⊕ Fin t ≃ Fin (t * r)) :=
    ⟨finSumFinEquiv.trans (finCongr hsum_eq)⟩
  let edge : Fin N → Fin t → Finset (Fin (t * r)) := fun j i ↦
    insert (eV (Sum.inr i)) ((Finset.univ.filter fun s ↦ x i j s = 1).image (eV ∘ Sum.inl))
  let M : Fin N → Finset (Finset (Fin (t * r))) := fun j ↦ Finset.univ.image (edge j)
  have hmem_inr : ∀ {j i i'}, eV (Sum.inr i) ∈ edge j i' ↔ i = i' := fun {j i i'} ↦ by
    simp only [edge, Finset.mem_insert, Finset.mem_image, Function.comp_apply,
      eV.injective.eq_iff, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false]
  have hmem_inl : ∀ {j i s}, eV (Sum.inl s) ∈ edge j i ↔ x i j s = 1 := fun {j i s} ↦ by
    simp only [edge, Finset.mem_insert, Finset.mem_image, Function.comp_apply,
      eV.injective.eq_iff, reduceCtorEq, false_or, Sum.inl.injEq, exists_eq_right,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hedge_card : ∀ j i, (edge j i).card = r := fun j i ↦ by
    have hnot : eV (Sum.inr i) ∉
        (Finset.univ.filter fun s ↦ x i j s = 1).image (eV ∘ Sum.inl) := by
      simp only [Finset.mem_image, Function.comp_apply, eV.injective.eq_iff,
        reduceCtorEq, and_false, exists_false, not_false_eq_true]
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (eV.injective.comp Sum.inl_injective), hx_wt i j]; omega
  have hedge_inj : ∀ j, Function.Injective (edge j) := fun j i₁ i₂ heq ↦ by
    have h : eV (Sum.inr i₁) ∈ edge j i₁ := hmem_inr.mpr rfl; rw [heq] at h; exact hmem_inr.mp h
  refine ⟨M, fun j ↦ isSizedMatching_iff.mpr ⟨fun e he ↦ ?_, fun u hu v hv huv ↦ ?_, ?_⟩,
    fun j e he hdisj ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact mem_edges_complete.mpr (hedge_card j i)
  · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv
    have hne : i₁ ≠ i₂ := fun h ↦ huv (h ▸ rfl)
    rw [Finset.disjoint_left]; intro v hv₁ hv₂; obtain ⟨s₁ | a₁, rfl⟩ := eV.surjective v
    · have hsum1 : ∑ i : Fin t, (x i j s₁).val = 1 := (hx_sum (fun _ ↦ j)).mpr (fun _ _ ↦ rfl) s₁
      have hge2 : 2 ≤ ∑ i : Fin t, (x i j s₁).val := calc
        2 = ∑ i ∈ ({i₁, i₂} : Finset (Fin t)), (x i j s₁).val := by
            rw [Finset.sum_pair hne, hmem_inl.mp hv₁, hmem_inl.mp hv₂]; rfl
        _ ≤ ∑ i : Fin t, (x i j s₁).val := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    · exact hne ((hmem_inr.mp hv₁).symm.trans (hmem_inr.mp hv₂))
  · rw [Finset.card_image_of_injective _ (hedge_inj j), Finset.card_fin]
  · choose idx hidx using fun k ↦ Finset.mem_image.mp (he k)
    have hidx_eq : ∀ k, e k = edge (j k) (idx k) := fun k ↦ (hidx k).2.symm
    have hidx_inj : Function.Injective idx := fun a b hab ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne)
        (by rw [hidx_eq a]; exact Finset.mem_insert_self _ _)
        (by rw [hidx_eq b, hab]; exact Finset.mem_insert_self _ _)
    let σ : Fin t ≃ Fin t :=
      Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, rfl⟩)
    have hσ : ∀ a, idx (σ.symm a) = a := fun a ↦ σ.apply_symm_apply a
    let j' : Fin t → Fin N := fun a ↦ j (σ.symm a)
    have huniv : Finset.univ.biUnion (fun a : Fin t ↦ e (σ.symm a)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_biUnion fun a₁ _ a₂ _ hne ↦ hdisj (σ.symm.injective.ne hne),
        Finset.sum_congr rfl fun a _ ↦ by rw [hidx_eq (σ.symm a), hedge_card]]
      simp [Fintype.card_fin]
    have hj'_const : ∀ a b : Fin t, j' a = j' b := (hx_sum j').mp fun s ↦ by
      obtain ⟨a₀, _, ha₀⟩ := Finset.mem_biUnion.mp (huniv ▸ Finset.mem_univ (eV (Sum.inl s)))
      have ha₀_eq : x a₀ (j' a₀) s = 1 :=
        hmem_inl.mp (by rwa [hidx_eq (σ.symm a₀), hσ a₀] at ha₀)
      have hother : ∀ a : Fin t, a ≠ a₀ → x a (j' a) s = 0 := fun a ha ↦ by
        have hne1 : x a (j' a) s ≠ 1 := fun hx1 ↦ Finset.disjoint_left.mp
          (hdisj (σ.symm.injective.ne ha))
          (by rw [hidx_eq (σ.symm a), hσ a]; exact hmem_inl.mpr hx1)
          (by rw [hidx_eq (σ.symm a₀), hσ a₀]; exact hmem_inl.mpr ha₀_eq)
        have hval := (x a (j' a) s).isLt
        exact Fin.ext (by have : (x a (j' a) s).val ≠ 1 := fun hv ↦ hne1 (Fin.ext hv); omega)
      rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [hother a ha]) (by simp)]; simp [ha₀_eq]
    intro a b; simpa [j'] using hj'_const (σ a) (σ b)

/-- Theorem `thm-fixed-t-F-stronger` of Pohoata–Sauermann–Zakharov (`arXiv:2212.07580`):
for every fixed `t ≥ 2`, there exists `D_t ≥ 0` such that for every `r ≥ 2`, the complete
`r`-uniform hypergraph on `t * r` vertices admits `N ≥ (t^t / (t - 1)^(t - 1))^(r - D_t * √r)`
matchings `M 0, ..., M (N - 1)` of size `t` such that any `t` pairwise disjoint edges
`e i ∈ M (j i)` force `j` to be constant. -/
theorem exists_matchings_fixed_t_stronger (t : ℕ) (ht : 2 ≤ t) :
    ∃ D_t : ℝ, 0 ≤ D_t ∧ ∀ r : ℕ, 2 ≤ r →
      ∃ (N : ℕ) (M : Fin N → Finset (Finset (Fin (t * r)))),
        ((t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1)) ^ ((r : ℝ) - D_t * Real.sqrt r) ≤ (N : ℝ) ∧
        (∀ j : Fin N, IsSizedMatching (complete r (Fin (t * r))) t (M j)) ∧
        (∀ (j : Fin t → Fin N) (e : Fin t → Finset (Fin (t * r))),
          (∀ i : Fin t, e i ∈ M (j i)) → Pairwise (fun a b ↦ Disjoint (e a) (e b)) →
            ∀ a b : Fin t, j a = j b) := by
  by_cases ht2 : t = 2
  · subst ht2; exact ⟨4, by norm_num, exists_matchings_fixed_t_stronger_two⟩
  have ht3 : 3 ≤ t := by omega
  obtain ⟨C_t, hC_nonneg, hprop⟩ := exists_tColor_sumFree_binary_tuples t ht3
  refine ⟨C_t * Real.sqrt (t : ℝ) + 1, by positivity, fun r hr ↦ ?_⟩
  let n := t * (r - 1)
  obtain ⟨N, x, hN_lb, hx_sum, hx_wt⟩ :=
    hprop n (Nat.mul_pos (by omega) (by omega)) (dvd_mul_right t (r - 1))
  have hwt : n / t = r - 1 := Nat.mul_div_right _ (by omega)
  obtain ⟨M, hM, huniq⟩ := matchings_of_tColor_sumFree hr x hx_sum (fun i j ↦ (hx_wt i j).trans hwt)
  refine ⟨N, M, ?_, hM, huniq⟩
  have hbase_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1) :=
    le_trans (by exact_mod_cast (by omega : 1 ≤ t)) (base_gt_nat ht3).le
  have hsr : 1 ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ r))
  have hsqrt_n : Real.sqrt (n : ℝ) ≤ Real.sqrt (t : ℝ) * Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (Nat.mul_le_mul_left t (by omega : r - 1 ≤ r)))
  have hnt : (n : ℝ) / (t : ℝ) = (r : ℝ) - 1 := by
    dsimp [n]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; field_simp
  exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by rw [hnt]; nlinarith)).trans hN_lb

end MainTheorems
end Papers.arxiv_2212_07580

end
