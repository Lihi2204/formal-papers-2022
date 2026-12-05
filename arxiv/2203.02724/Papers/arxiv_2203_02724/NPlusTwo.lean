module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuto Mitsunobu, Reiji Suda, Vorapong
   Suppakitpaisarn, "Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical
   Processors", arXiv:2203.02724, https://arxiv.org/abs/2203.02724. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02724.NPlusTwoStructure

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Minimality of `(m, m + 2)` Instances

This module completes Section 4 of Mitsunobu–Suda–Suppakitpaisarn (`arXiv:2203.02724`), proving:

* `lemma_lem13`: in a minimal normalized `(m, m + 2)` instance with `m ≥ 3`,
  `τ_ℓ ≥ p_O + 1`.
* `theorem_thm2`: no instance `I = (m, m + 2, s, t)` is minimal.
-/

public section

namespace Papers.arxiv_2203_02724

section AlgebraicHelpers

private lemma mul_sum_range_eq_sum_Ico (ρ : ℝ) (d : ℕ) :
    ρ * (∑ j ∈ Finset.range d, ρ ^ j) = ∑ j ∈ Finset.Ico 1 (d + 1), ρ ^ j := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
  · intro a _ b _ h; omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; ring

private lemma chain_compose {ρ x y z : ℝ} (hρ : 0 ≤ ρ) {d₁ d₂ : ℕ}
    (h1 : ρ ^ d₁ * y - ∑ j ∈ Finset.range d₁, ρ ^ j ≤ z)
    (h2 : ρ ^ d₂ * x - ∑ j ∈ Finset.range d₂, ρ ^ j ≤ y) :
    ρ ^ (d₁ + d₂) * x - ∑ j ∈ Finset.range (d₁ + d₂), ρ ^ j ≤ z := by
  have hmul := mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ d₁)
  have hsum : ρ ^ d₁ * (∑ j ∈ Finset.range d₂, ρ ^ j) + ∑ j ∈ Finset.range d₁, ρ ^ j =
      ∑ j ∈ Finset.range (d₁ + d₂), ρ ^ j := by
    rw [Finset.sum_range_add, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
  have hpow : ρ ^ d₁ * (ρ ^ d₂ * x) = ρ ^ (d₁ + d₂) * x := by rw [← mul_assoc, ← pow_add]
  linarith

private lemma chain_step_one {ρ x y z : ℝ} (hρ : 0 ≤ ρ) {d : ℕ}
    (h1 : ρ ^ d * y - ∑ j ∈ Finset.range d, ρ ^ j ≤ z)
    (h2 : ρ * x - 1 ≤ y) :
    ρ ^ (d + 1) * x - ∑ j ∈ Finset.range (d + 1), ρ ^ j ≤ z :=
  chain_compose hρ h1 (by simpa using h2 : ρ ^ 1 * x - ∑ j ∈ Finset.range 1, ρ ^ j ≤ y)

private lemma chain_lift_Ico {ρ x y z : ℝ} (hρ : 0 ≤ ρ) {a d : ℕ}
    (ha : 1 ≤ a)
    (h1 : ρ ^ d * x - ∑ j ∈ Finset.range d, ρ ^ j ≤ y)
    (h2 : ρ ^ a * y - ∑ j ∈ Finset.Ico 1 a, ρ ^ j ≤ z) :
    ρ ^ (a + d) * x - ∑ j ∈ Finset.Ico 1 (a + d), ρ ^ j ≤ z := by
  have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ a)
  have hpow : ρ ^ a * (ρ ^ d * x) = ρ ^ (a + d) * x := by rw [← mul_assoc, ← pow_add]
  have hsum_shift : ρ ^ a * (∑ j ∈ Finset.range d, ρ ^ j) = ∑ j ∈ Finset.Ico a (a + d), ρ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ a + j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro u _ v _ h; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨k - a, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rw [pow_add]
  have hsum_split : ∑ j ∈ Finset.Ico 1 a, ρ ^ j + ∑ j ∈ Finset.Ico a (a + d), ρ ^ j =
      ∑ j ∈ Finset.Ico 1 (a + d), ρ ^ j :=
    Finset.sum_Ico_consecutive (f := fun j ↦ ρ ^ j) ha (Nat.le_add_right a d)
  linarith

private lemma charPoly_le_of_speed_ge_two {ρ s : ℝ} {k : ℕ}
    (hρ : 1 ≤ ρ) (hs : 2 ≤ s) :
    charPoly k ρ ≤ s * (ρ ^ k - 1) - ∑ j ∈ Finset.Ico 1 k, ρ ^ j := by
  rw [charPoly_eq]
  have hpow : 0 ≤ ρ ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ hρ)
  nlinarith

private lemma charPoly_add_charPoly_add_linear_le {ρ s s' : ℝ} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hρ : 1 ≤ ρ) (hs : 2 ≤ s) (hs' : s * ρ - 1 ≤ s') :
    charPoly a ρ + charPoly (b + 1) ρ + (3 - 2 * ρ) ≤
      (s * (ρ ^ a - 1) - ∑ j ∈ Finset.Ico 1 a, ρ ^ j) +
      (s' * (ρ ^ b - 1) - ∑ j ∈ Finset.Ico 1 b, ρ ^ j) := by
  have hpow_b : 0 ≤ ρ ^ b - 1 := sub_nonneg.mpr (one_le_pow₀ hρ)
  have h1 : (s * ρ - 1) * (ρ ^ b - 1) ≤ s' * (ρ ^ b - 1) :=
    mul_le_mul_of_nonneg_right hs' hpow_b
  have hpow_a : ρ ≤ ρ ^ a := by
    calc ρ = ρ ^ 1 := (pow_one ρ).symm
      _ ≤ ρ ^ a := pow_le_pow_right₀ hρ ha
  have hpow_b1 : 1 ≤ ρ ^ (b + 1) := one_le_pow₀ hρ
  have hcoef : 0 ≤ ρ ^ a + ρ ^ (b + 1) - ρ - 1 := by linarith
  have h2 : 2 * (ρ ^ a + ρ ^ (b + 1) - ρ - 1) ≤ s * (ρ ^ a + ρ ^ (b + 1) - ρ - 1) :=
    mul_le_mul_of_nonneg_right hs hcoef
  have hIco : ∑ j ∈ Finset.Ico 1 (b + 1), ρ ^ j = (∑ j ∈ Finset.Ico 1 b, ρ ^ j) + ρ ^ b := by
    rw [Finset.sum_Ico_succ_top hb]
  have hident : s * (ρ ^ a - 1) + (s * ρ - 1) * (ρ ^ b - 1) =
      s * (ρ ^ a + ρ ^ (b + 1) - ρ - 1) - ρ ^ b + 1 := by
    rw [pow_succ]; ring
  rw [charPoly_eq, charPoly_eq, hIco]
  linarith

/-- Helper: in a minimal normalized `(m, m + 2)` instance, `t(m) + 1 ≤ s(pO)` when
`T*_I(pO) = {m, m + 1}`. -/
private lemma size_m_add_one_le_speed_pO {m : ℕ} {I : Instance m (m + 2)}
    {A_opt : Fin (m + 2) → Fin m} (hnorm : IsNormalized I) (hoptA : IsOptimal I A_opt)
    {pO : ℕ} (hpO : pO < m)
    (hopt_pO : taskSet A_opt ⟨pO, hpO⟩ = {⟨m, by omega⟩, ⟨m + 1, by omega⟩}) :
    I.size ⟨m, by omega⟩ + 1 ≤ I.speed ⟨pO, hpO⟩ := by
  obtain ⟨_, _, _, _, _, hlast⟩ := (isNormalized_iff I).mp hnorm
  have hw := workload_le_speed_of_optimal hnorm hoptA ⟨pO, hpO⟩
  rw [workload_eq_sum, hopt_pO,
    Finset.sum_pair (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)] at hw
  have hlast' : I.size ⟨m + 1, by omega⟩ = 1 := hlast
  linarith

/-- Helper: `2 ≤ s(pO)` when `T*_I(pO) = {m, m + 1}`. -/
private lemma two_le_speed_pO {m : ℕ} {I : Instance m (m + 2)}
    {A_opt : Fin (m + 2) → Fin m} (hnorm : IsNormalized I) (hoptA : IsOptimal I A_opt)
    {pO : ℕ} (hpO : pO < m)
    (hopt_pO : taskSet A_opt ⟨pO, hpO⟩ = {⟨m, by omega⟩, ⟨m + 1, by omega⟩}) :
    2 ≤ I.speed ⟨pO, hpO⟩ := by
  have h1 := size_m_add_one_le_speed_pO hnorm hoptA hpO hopt_pO
  have h2 := one_le_size_of_normalized hnorm ⟨m, by omega⟩
  linarith

/-- Helper: if `T'_I(p) = {p}`, then `s(p) * ρ - 1 ≤ t(p)`. -/
private lemma speed_mul_rho_sub_one_le_size {m : ℕ} {I : Instance m (m + 2)}
    {A : Fin (m + 2) → Fin m} (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    {p : Fin m} (hlpt : lptWithoutLast A p = {⟨p.val, by have := p.isLt; omega⟩}) :
    I.speed p * approxRatio I - 1 ≤ I.size ⟨p.val, by have := p.isLt; omega⟩ := by
  have h := (le_div_iff₀ (I.speed_pos p)).mp (lemma_sec21 hmin hnorm hord hmax p)
  rw [workloadWithoutLast_eq_sum, hlpt, Finset.sum_singleton] at h
  linarith

end AlgebraicHelpers

section Lemma13

/-- **Lemma 13** (, Section 4 of `arXiv:2203.02724`):
In a minimal normalized `(m, m + 2)` instance with `m ≥ 3`, `τ_ℓ ≥ p_O + 1`. -/
theorem lemma_lem13 {m : ℕ} {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hm3 : 3 ≤ m)
    {pL tauL pO tauEll tauS : ℕ} (hpL : pL < m) (htauL : tauL ≤ m) (hpO : pO < m)
    (htauEll : tauEll < m + 2) (htauS : tauS < m + 2)
    (hpL_lt_pO : pL < pO) (hpO_lt_tauL : pO < tauL)
    (htauEll_ge : pO - 1 ≤ tauEll) (htauEll_le : tauEll + 2 ≤ tauL) (htauS_eq : tauS = tauL - 1)
    (hlpt_pL : lptWithoutLast A ⟨pL, hpL⟩ = {⟨pL, by omega⟩, ⟨tauL, by omega⟩})
    (hlpt_lt : ∀ p : Fin m, p.val < tauL → p.val ≠ pL →
      lptWithoutLast A p = {⟨p.val, by have := p.isLt; omega⟩})
    (hlpt_ge : ∀ p : Fin m, tauL ≤ p.val →
      lptWithoutLast A p = {⟨p.val + 1, by have := p.isLt; omega⟩})
    (hopt0 : taskSet A_opt ⟨0, by omega⟩ = {⟨tauEll, htauEll⟩, ⟨tauS, htauS⟩})
    (hopt_pO : taskSet A_opt ⟨pO, hpO⟩ = {⟨m, by omega⟩, ⟨m + 1, by omega⟩})
    (hcard_rest : ∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1) :
    pO + 1 ≤ tauEll := by
  obtain ⟨_, _, _, hspeed, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  set ρ := approxRatio I with hρ_def
  obtain ⟨hρ_gt_m, _, hρ_gt_138⟩ := rho_bounds_of_minimal_nPlusTwo hmin hm3
  have hρ_gt1 : 1 < ρ := by linarith
  have hρ_nonneg : 0 ≤ ρ := by linarith
  have hρ_lt32 : ρ < 3 / 2 :=
    lemma_lem122 hmin hnorm hord hmax hoptA hpO hpL_lt_pO hpO_lt_tauL hlpt_lt hopt_pO
  have hs_pO_ge2 : 2 ≤ I.speed ⟨pO, hpO⟩ := two_le_speed_pO hnorm hoptA hpO hopt_pO
  have htm1_le : I.size ⟨m, by omega⟩ + 1 ≤ I.speed ⟨pO, hpO⟩ :=
    size_m_add_one_le_speed_pO hnorm hoptA hpO hopt_pO
  have hw0_eq : workload I A_opt ⟨0, by omega⟩ =
      I.size ⟨tauEll, htauEll⟩ + I.size ⟨tauS, htauS⟩ := by
    rw [workload_eq_sum, hopt0,
      Finset.sum_pair (by intro h; have h' : tauEll = tauS := congrArg Fin.val h; omega)]
  by_contra hlt_contra
  push Not at hlt_contra
  -- Since `tauEll ≤ pO`, `2 * ρ ≤ w*(0) ≤ s(0)`.
  have hw0_ge_tpO1 : I.size ⟨pO, by omega⟩ + 1 ≤ workload I A_opt ⟨0, by omega⟩ := by
    rw [hw0_eq]
    have h1 : I.size ⟨pO, by omega⟩ ≤ I.size ⟨tauEll, htauEll⟩ :=
      hsize (Fin.le_iff_val_le_val.mpr (by change tauEll ≤ pO; omega))
    have h2 : 1 ≤ I.size ⟨tauS, htauS⟩ := one_le_size_of_normalized hnorm ⟨tauS, htauS⟩
    linarith
  have htwo_rho_le : 2 * ρ ≤ I.speed ⟨0, by omega⟩ := by
    have hstep_pO := speed_mul_rho_sub_one_le_size hmin hnorm hord hmax
      (hlpt_lt ⟨pO, hpO⟩ hpO_lt_tauL (by change pO ≠ pL; omega))
    have h1 : 2 * ρ ≤ I.speed ⟨pO, hpO⟩ * ρ := mul_le_mul_of_nonneg_right hs_pO_ge2 hρ_nonneg
    have hw0_le : workload I A_opt ⟨0, by omega⟩ ≤ I.speed ⟨0, by omega⟩ :=
      workload_le_speed_of_optimal hnorm hoptA ⟨0, by omega⟩
    linarith
  -- From `1.38 < ρ`, `1 / (ρ - 1) < 2 * ρ ≤ s(0)`, so `w'(0) > s(0)` by Lemma `sec41`.
  have hs0_gt : 1 / (ρ - 1) < I.speed ⟨0, by omega⟩ := by
    have h1 : 1 / (ρ - 1) < 2 * ρ := by
      rw [div_lt_iff₀ (by linarith : 0 < ρ - 1)]
      nlinarith only [hρ_gt_138]
    linarith
  have hw'0_gt : I.speed ⟨0, by omega⟩ < workloadWithoutLast I A ⟨0, by omega⟩ :=
    lemma_sec41_strict hmin hnorm hord hmax hρ_gt1 hs0_gt
  -- Deduce `pL = 0`, else `0` dominates itself.
  have hpL0 : pL = 0 := by
    by_contra hne
    have hcard0 : (lptWithoutLast A ⟨0, by omega⟩).card = 1 := by
      rw [hlpt_lt ⟨0, by omega⟩ (by change 0 < tauL; omega) (by change 0 ≠ pL; omega)]
      simp
    exact principle_of_domination hmin hnorm hord hmax hoptA ⟨0, by omega⟩ ⟨0, by omega⟩
      (dominates_self_of_card_one_of_le hcard0
        (le_trans (workload_le_speed_of_optimal hnorm hoptA ⟨0, by omega⟩) hw'0_gt.le))
  subst pL
  -- Deduce `tauL = m`, else Lemma `lem12` contradicts `s(0) < w'(0)`.
  have htauLm : tauL = m := by
    by_contra hne
    have hle := lemma_lem12 hmin hnorm hord hmax hoptA hpL (by omega) hpL_lt_pO hpO_lt_tauL
      hlpt_pL hlpt_ge hcard_rest
    linarith
  subst tauL
  -- Equation (1): `s(0) * ρ ≤ t(0) + t(m) + 1` and `s(p) * ρ - 1 ≤ t(p)` for all `1 ≤ p < m`.
  have hEq1_0 : I.speed ⟨0, by omega⟩ * ρ ≤ I.size ⟨0, by omega⟩ + I.size ⟨m, by omega⟩ + 1 := by
    have h := (le_div_iff₀ (I.speed_pos ⟨0, by omega⟩)).mp
      (lemma_sec21 hmin hnorm hord hmax ⟨0, by omega⟩)
    rw [workloadWithoutLast_eq_sum, hlpt_pL,
      Finset.sum_pair (by intro h'; have h'' : 0 = m := congrArg Fin.val h'; omega)] at h
    linarith
  have hEq1_pos : ∀ (k : ℕ) (hk : k < m), 1 ≤ k →
      I.speed ⟨k, hk⟩ * ρ - 1 ≤ I.size ⟨k, by omega⟩ := fun k hk hk1 ↦
    speed_mul_rho_sub_one_le_size hmin hnorm hord hmax
      (hlpt_lt ⟨k, hk⟩ hk (by change k ≠ 0; omega))
  -- Also `T*_I(p) = {p - 1}` for all `1 ≤ p < pO`.
  have hopt_pred := opt_eq_pred_of_range hmin hnorm hord hmax hoptA (b := pO)
    (fun p hp1 hpt ↦ by rw [hlpt_lt p (by omega) (by omega)]; simp)
    (fun p hp1 hpt ↦ hcard_rest p (by omega) (by omega))
  have hs_ge_pred : ∀ (k : ℕ) (hk : k < m), 1 ≤ k → k < pO →
      I.size ⟨k - 1, by omega⟩ ≤ I.speed ⟨k, hk⟩ := by
    intro k hk hk1 hkpO
    have hw := workload_le_speed_of_optimal hnorm hoptA ⟨k, hk⟩
    rw [workload_eq_sum, hopt_pred ⟨k, hk⟩ hk1 hkpO, Finset.sum_singleton] at hw
    exact hw
  -- Auxiliary function extending `I.speed` to `ℕ`.
  let sp : ℕ → ℝ := fun k ↦ if h : k < m then I.speed ⟨k, h⟩ else 0
  have hsp_eq : ∀ (k : ℕ) (hk : k < m), sp k = I.speed ⟨k, hk⟩ := fun k hk ↦ by
    simp only [sp, hk, ↓reduceDIte]
  -- Chain along `1..pO - 1`: `t(pO - 1) ≥ ρ^(pO - 1) * s(1) - ∑_{j < pO - 1} ρ^j` when `2 ≤ pO`.
  have hchain_left : 2 ≤ pO →
      ρ ^ (pO - 1) * I.speed ⟨1, by omega⟩ - ∑ j ∈ Finset.range (pO - 1), ρ ^ j ≤
        I.size ⟨pO - 1, by omega⟩ := by
    intro hpO2
    have hch := linear_chain_bound (u := sp) hρ_nonneg (a := 1) (b := pO - 1) (by omega)
      (fun k hk1 hkl ↦ by
        rw [hsp_eq k (by omega), hsp_eq (k + 1) (by omega)]
        have h1 := hEq1_pos k (by omega) hk1
        have h2 := hs_ge_pred (k + 1) (by omega) (by omega) (by omega)
        have hsz : I.size ⟨k + 1 - 1, by omega⟩ = I.size ⟨k, by omega⟩ := rfl
        rw [hsz] at h2
        linarith)
    rw [hsp_eq 1 (by omega), hsp_eq (pO - 1) (by omega)] at hch
    have hlast := hEq1_pos (pO - 1) (by omega) (by omega)
    have hcomp := chain_compose hρ_nonneg
      (show ρ ^ 1 * I.speed ⟨pO - 1, by omega⟩ - ∑ j ∈ Finset.range 1, ρ ^ j ≤
          I.size ⟨pO - 1, by omega⟩ by simpa [mul_comm] using hlast) hch
    have hdeg : 1 + (pO - 1 - 1) = pO - 1 := by omega
    rwa [hdeg] at hcomp
  -- Chain along `b..m - 1` whenever `tauEll + 1 ≤ b < m`:
  -- `t(m - 1) ≥ ρ^(m - b) * s(b) - ∑_{j < m - b} ρ^j`.
  have hchain_right : ∀ (b : ℕ) (hb : b < m), tauEll + 1 ≤ b → 1 ≤ b →
      ρ ^ (m - b) * I.speed ⟨b, hb⟩ - ∑ j ∈ Finset.range (m - b), ρ ^ j ≤
        I.size ⟨m - 1, by omega⟩ := by
    intro b hb hbtau hb1
    have hch := linear_chain_bound (u := sp) hρ_nonneg (a := b) (b := m - 1) (by omega)
      (fun k hkb hkl ↦ by
        rw [hsp_eq k (by omega), hsp_eq (k + 1) (by omega)]
        have h1 := hEq1_pos k (by omega) (by omega)
        have h2 := speed_ge_size_sub_one hnorm hoptA hpO htauEll htauS (by omega) htauEll_ge
          hopt0 hopt_pO hcard_rest (p := ⟨k + 1, by omega⟩) (by change tauEll + 2 ≤ k + 1; omega)
          (by change k + 1 ≤ tauS; omega)
        have hsz : I.size ⟨(⟨k + 1, by omega⟩ : Fin m).val - 1, by omega⟩ =
            I.size ⟨k, by omega⟩ := rfl
        rw [hsz] at h2
        linarith)
    rw [hsp_eq b hb, hsp_eq (m - 1) (by omega)] at hch
    have hlast := hEq1_pos (m - 1) (by omega) (by omega)
    have hcomp := chain_compose hρ_nonneg
      (show ρ ^ 1 * I.speed ⟨m - 1, by omega⟩ - ∑ j ∈ Finset.range 1, ρ ^ j ≤
          I.size ⟨m - 1, by omega⟩ by simpa [mul_comm] using hlast) hch
    have hdeg : 1 + (m - 1 - b) = m - b := by omega
    rwa [hdeg] at hcomp
  -- Now split into `tauEll = pO - 1` vs `tauEll = pO`.
  rcases (by omega : tauEll = pO - 1 ∨ tauEll = pO) with hcase | hcase
  · -- `tauEll = pO - 1`. Split on `pO = m - 1`, `pO = 1`, `2 ≤ pO < m - 1`.
    rcases (by omega : pO = m - 1 ∨ pO = 1 ∨ (2 ≤ pO ∧ pO < m - 1)) with
      hpO_top | hpO1 | ⟨hpO2, hpO_lt⟩
    · -- Case 1: `tauEll = pO - 1`, `pO = m - 1`.
      have ht0_le : I.size ⟨0, by omega⟩ ≤ I.speed ⟨1, by omega⟩ :=
        hs_ge_pred 1 (by omega) le_rfl (by omega)
      have hleft := hchain_left (by omega)
      have hright := hEq1_pos (m - 1) (by omega) (by omega)
      have hw0_le : I.size ⟨m - 2, by omega⟩ + I.size ⟨m - 1, by omega⟩ ≤
          I.speed ⟨0, by omega⟩ := by
        have hw := workload_le_speed_of_optimal hnorm hoptA ⟨0, by omega⟩
        rw [hw0_eq] at hw
        have h1 : I.size ⟨tauEll, htauEll⟩ = I.size ⟨m - 2, by omega⟩ := by
          congr 1; ext; dsimp; omega
        have h2 : I.size ⟨tauS, htauS⟩ = I.size ⟨m - 1, by omega⟩ := by
          congr 1; ext; dsimp; omega
        linarith
      have hcomb : (I.size ⟨m - 2, by omega⟩ + I.size ⟨m - 1, by omega⟩) * ρ ≤
          I.speed ⟨1, by omega⟩ + I.speed ⟨m - 1, by omega⟩ := by
        have hpO_eq : (⟨pO, hpO⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hpO_top
        rw [hpO_eq] at htm1_le
        have hmul := mul_le_mul_of_nonneg_right hw0_le hρ_nonneg
        linarith
      have hmul_left : ρ ^ (m - 1) * I.speed ⟨1, by omega⟩ -
          ∑ j ∈ Finset.Ico 1 (m - 1), ρ ^ j ≤ I.size ⟨m - 2, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left hleft hρ_nonneg
        have hsz : I.size ⟨pO - 1, by omega⟩ = I.size ⟨m - 2, by omega⟩ := by
          congr 1; ext; dsimp; omega
        have hdeg : pO - 1 = m - 2 := by omega
        rw [hsz, hdeg] at h
        rw [mul_sub, ← mul_assoc, ← pow_succ', mul_sum_range_eq_sum_Ico] at h
        have hdeg2 : m - 2 + 1 = m - 1 := by omega
        rw [hdeg2] at h
        linarith
      have hmul_right : ρ ^ 2 * I.speed ⟨m - 1, by omega⟩ -
          ∑ j ∈ Finset.Ico 1 2, ρ ^ j ≤ I.size ⟨m - 1, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left hright hρ_nonneg
        have hIco2 : ∑ j ∈ Finset.Ico 1 2, ρ ^ j = ρ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_Ico_succ_top le_rfl,
            Finset.Ico_self, Finset.sum_empty, zero_add, pow_one]
        rw [hIco2, pow_two]
        linarith
      have hs1_ge2 : 2 ≤ I.speed ⟨1, by omega⟩ :=
        le_trans hs_pO_ge2 (hspeed (Fin.le_iff_val_le_val.mpr (by change 1 ≤ pO; omega)))
      have hsm_ge2 : 2 ≤ I.speed ⟨m - 1, by omega⟩ := by
        have : (⟨pO, hpO⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hpO_top
        rwa [← this]
      have hP1 := charPoly_le_of_speed_ge_two (k := m - 1) hρ_gt1.le hs1_ge2
      have hP2 := charPoly_le_of_speed_ge_two (k := 2) hρ_gt1.le hsm_ge2
      have hle_zero : charPoly (m - 1) ρ + charPoly 2 ρ ≤ 0 := by linarith
      have hle_m := le_rho_of_add_charPoly_le_zero (m := m) (by omega) (by omega)
        (by omega) (by omega) hle_zero
      linarith
    · -- Case 2a: `tauEll = 0`, `pO = 1`.
      have hs1_ge2 : 2 ≤ I.speed ⟨1, by omega⟩ := by
        have : (⟨pO, hpO⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext hpO1
        rwa [← this]
      have htm1_le' : I.size ⟨m, by omega⟩ + 1 ≤ I.speed ⟨1, by omega⟩ := by
        have : (⟨pO, hpO⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext hpO1
        rwa [← this]
      have hs2_ge : I.size ⟨1, by omega⟩ ≤ I.speed ⟨2, by omega⟩ := by
        have h := speed_ge_size_sub_one hnorm hoptA hpO htauEll htauS (by omega) htauEll_ge
          hopt0 hopt_pO hcard_rest (p := ⟨2, by omega⟩) (by change tauEll + 2 ≤ 2; omega)
          (by change 2 ≤ tauS; omega)
        have hsz : I.size ⟨(⟨2, by omega⟩ : Fin m).val - 1, by omega⟩ =
            I.size ⟨1, by omega⟩ := rfl
        rwa [hsz] at h
      have hstep12 : ρ * I.speed ⟨1, by omega⟩ - 1 ≤ I.speed ⟨2, by omega⟩ := by
        have := hEq1_pos 1 (by omega) le_rfl; linarith
      have hch_r := hchain_right 2 (by omega) (by omega) (by omega)
      have htm_bound : ρ ^ (m - 1) * I.speed ⟨1, by omega⟩ -
          ∑ j ∈ Finset.range (m - 1), ρ ^ j ≤ I.size ⟨m - 1, by omega⟩ := by
        have hc := chain_step_one hρ_nonneg hch_r hstep12
        have hdeg : m - 2 + 1 = m - 1 := by omega
        rwa [hdeg] at hc
      have hmul_tm : ρ ^ m * I.speed ⟨1, by omega⟩ - ∑ j ∈ Finset.Ico 1 m, ρ ^ j ≤
          I.size ⟨m - 1, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left htm_bound hρ_nonneg
        rw [mul_sub, ← mul_assoc, ← pow_succ', mul_sum_range_eq_sum_Ico] at h
        have hdeg : m - 1 + 1 = m := by omega
        rw [hdeg] at h
        linarith
      have ht0_ge : I.speed ⟨1, by omega⟩ * ρ - 1 ≤ I.size ⟨0, by omega⟩ := by
        have h1 : I.size ⟨1, by omega⟩ ≤ I.size ⟨0, by omega⟩ :=
          hsize (Fin.le_iff_val_le_val.mpr (by change 0 ≤ 1; omega))
        have h2 := hEq1_pos 1 (by omega) le_rfl
        linarith
      have hw0_le : I.size ⟨0, by omega⟩ + I.size ⟨m - 1, by omega⟩ ≤
          I.speed ⟨0, by omega⟩ := by
        have hw := workload_le_speed_of_optimal hnorm hoptA ⟨0, by omega⟩
        rw [hw0_eq] at hw
        have h1 : I.size ⟨tauEll, htauEll⟩ = I.size ⟨0, by omega⟩ := by congr 1; ext; dsimp; omega
        have h2 : I.size ⟨tauS, htauS⟩ = I.size ⟨m - 1, by omega⟩ := by congr 1; ext; dsimp; omega
        linarith
      have hmain : (I.size ⟨0, by omega⟩ + I.size ⟨m - 1, by omega⟩) * ρ ≤
          I.size ⟨0, by omega⟩ + I.speed ⟨1, by omega⟩ := by
        have hmul := mul_le_mul_of_nonneg_right hw0_le hρ_nonneg
        linarith
      have hterm1 : 0 < charPoly m ρ := charPoly_pos_of_rho_lt (by omega) hρ_gt_m
      have hP := charPoly_le_of_speed_ge_two (k := m) hρ_gt1.le hs1_ge2
      have hterm2 : 0 < (I.speed ⟨1, by omega⟩ * ρ - 1) * (ρ - 1) :=
        mul_pos (by nlinarith only [hs1_ge2, hρ_gt1]) (by linarith)
      have ht0_mul : (I.speed ⟨1, by omega⟩ * ρ - 1) * (ρ - 1) ≤
          I.size ⟨0, by omega⟩ * (ρ - 1) :=
        mul_le_mul_of_nonneg_right ht0_ge (by linarith)
      linarith
    · -- Case 2b: `tauEll = pO - 1`, `2 ≤ pO < m - 1`.
      have ht0_le : I.size ⟨0, by omega⟩ ≤ I.speed ⟨1, by omega⟩ :=
        hs_ge_pred 1 (by omega) le_rfl (by omega)
      have hleft := hchain_left hpO2
      have hs_pO1_ge : I.size ⟨pO, by omega⟩ ≤ I.speed ⟨pO + 1, by omega⟩ := by
        have h := speed_ge_size_sub_one hnorm hoptA hpO htauEll htauS (by omega) htauEll_ge
          hopt0 hopt_pO hcard_rest (p := ⟨pO + 1, by omega⟩)
          (by change tauEll + 2 ≤ pO + 1; omega) (by change pO + 1 ≤ tauS; omega)
        have hsz : I.size ⟨(⟨pO + 1, by omega⟩ : Fin m).val - 1, by omega⟩ =
            I.size ⟨pO, by omega⟩ := rfl
        rwa [hsz] at h
      have hstep_pO : ρ * I.speed ⟨pO, hpO⟩ - 1 ≤ I.speed ⟨pO + 1, by omega⟩ := by
        have := hEq1_pos pO hpO (by omega); linarith
      have hch_r := hchain_right (pO + 1) (by omega) (by omega) (by omega)
      have hright : ρ ^ (m - pO) * I.speed ⟨pO, hpO⟩ - ∑ j ∈ Finset.range (m - pO), ρ ^ j ≤
          I.size ⟨m - 1, by omega⟩ := by
        have hc := chain_step_one hρ_nonneg hch_r hstep_pO
        have hdeg : m - (pO + 1) + 1 = m - pO := by omega
        rwa [hdeg] at hc
      have hmul_left : ρ ^ pO * I.speed ⟨1, by omega⟩ - ∑ j ∈ Finset.Ico 1 pO, ρ ^ j ≤
          I.size ⟨pO - 1, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left hleft hρ_nonneg
        rw [mul_sub, ← mul_assoc, ← pow_succ', mul_sum_range_eq_sum_Ico] at h
        have hdeg : pO - 1 + 1 = pO := by omega
        rw [hdeg] at h
        linarith
      have hmul_right : ρ ^ (m - pO + 1) * I.speed ⟨pO, hpO⟩ -
          ∑ j ∈ Finset.Ico 1 (m - pO + 1), ρ ^ j ≤ I.size ⟨m - 1, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left hright hρ_nonneg
        rw [mul_sub, ← mul_assoc, ← pow_succ', mul_sum_range_eq_sum_Ico] at h
        linarith
      have hw0_le : I.size ⟨pO - 1, by omega⟩ + I.size ⟨m - 1, by omega⟩ ≤
          I.speed ⟨0, by omega⟩ := by
        have hw := workload_le_speed_of_optimal hnorm hoptA ⟨0, by omega⟩
        rw [hw0_eq] at hw
        have h1 : I.size ⟨tauEll, htauEll⟩ = I.size ⟨pO - 1, by omega⟩ := by
          congr 1; ext; dsimp; omega
        have h2 : I.size ⟨tauS, htauS⟩ = I.size ⟨m - 1, by omega⟩ := by
          congr 1; ext; dsimp; omega
        linarith
      have hcomb : (I.size ⟨pO - 1, by omega⟩ + I.size ⟨m - 1, by omega⟩) * ρ ≤
          I.speed ⟨1, by omega⟩ + I.speed ⟨pO, hpO⟩ := by
        have hmul := mul_le_mul_of_nonneg_right hw0_le hρ_nonneg
        linarith
      have hs1_ge2 : 2 ≤ I.speed ⟨1, by omega⟩ :=
        le_trans hs_pO_ge2 (hspeed (Fin.le_iff_val_le_val.mpr (by change 1 ≤ pO; omega)))
      have hP1 := charPoly_le_of_speed_ge_two (k := pO) hρ_gt1.le hs1_ge2
      have hP2 := charPoly_le_of_speed_ge_two (k := m - pO + 1) hρ_gt1.le hs_pO_ge2
      have hle_zero : charPoly pO ρ + charPoly (m - pO + 1) ρ ≤ 0 := by linarith
      have hle_m := le_rho_of_add_charPoly_le_zero (m := m) (by omega) (by omega)
        (by omega) (by omega) hle_zero
      linarith
  · -- `tauEll = pO`. Split on `pO = 1` vs `2 ≤ pO`.
    rcases (by omega : pO = 1 ∨ 2 ≤ pO) with hpO1 | hpO2
    · -- Case 3: `tauEll = pO = 1`.
      have hs1_ge2 : 2 ≤ I.speed ⟨1, by omega⟩ := by
        have : (⟨pO, hpO⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext hpO1
        rwa [← this]
      have htm1_le' : I.size ⟨m, by omega⟩ + 1 ≤ I.speed ⟨1, by omega⟩ := by
        have : (⟨pO, hpO⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext hpO1
        rwa [← this]
      -- `t(0) ≤ s(2)` by `speed_ge_size_sub_two` at `p = 2`.
      have ht0_le_s2 : I.size ⟨0, by omega⟩ ≤ I.speed ⟨2, by omega⟩ := by
        have h := speed_ge_size_sub_two hnorm hoptA hpO htauEll htauS (by omega) (by omega)
          hopt0 hopt_pO hcard_rest (p := ⟨2, by omega⟩) (by change pO < 2; omega)
          (by change 2 ≤ tauEll + 1; omega)
        have hsz : I.size ⟨(⟨2, by omega⟩ : Fin m).val - 2, by omega⟩ =
            I.size ⟨0, by omega⟩ := rfl
        rwa [hsz] at h
      have hs2_step : I.speed ⟨1, by omega⟩ * ρ - 1 ≤ I.speed ⟨2, by omega⟩ := by
        have h1 : I.size ⟨1, by omega⟩ ≤ I.size ⟨0, by omega⟩ :=
          hsize (Fin.le_iff_val_le_val.mpr (by change 0 ≤ 1; omega))
        have h2 := hEq1_pos 1 (by omega) le_rfl
        linarith
      have hch_r := hchain_right 2 (by omega) (by omega) (by omega)
      have hmul_r : ρ ^ (m - 1) * I.speed ⟨2, by omega⟩ -
          ∑ j ∈ Finset.Ico 1 (m - 1), ρ ^ j ≤ I.size ⟨m - 1, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left hch_r hρ_nonneg
        rw [mul_sub, ← mul_assoc, ← pow_succ', mul_sum_range_eq_sum_Ico] at h
        have hdeg : m - 2 + 1 = m - 1 := by omega
        rw [hdeg] at h
        linarith
      have hmul_1 : ρ ^ 2 * I.speed ⟨1, by omega⟩ - ∑ j ∈ Finset.Ico 1 2, ρ ^ j ≤
          I.size ⟨1, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left (hEq1_pos 1 (by omega) le_rfl) hρ_nonneg
        have hIco2 : ∑ j ∈ Finset.Ico 1 2, ρ ^ j = ρ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_Ico_succ_top le_rfl,
            Finset.Ico_self, Finset.sum_empty, zero_add, pow_one]
        rw [hIco2, pow_two]
        linarith
      have hw0_le : I.size ⟨1, by omega⟩ + I.size ⟨m - 1, by omega⟩ ≤
          I.speed ⟨0, by omega⟩ := by
        have hw := workload_le_speed_of_optimal hnorm hoptA ⟨0, by omega⟩
        rw [hw0_eq] at hw
        have h1 : I.size ⟨tauEll, htauEll⟩ = I.size ⟨1, by omega⟩ := by
          congr 1; apply Fin.ext; change tauEll = 1; omega
        have h2 : I.size ⟨tauS, htauS⟩ = I.size ⟨m - 1, by omega⟩ := by congr 1; ext; dsimp; omega
        linarith
      have hcomb : (I.size ⟨1, by omega⟩ + I.size ⟨m - 1, by omega⟩) * ρ ≤
          I.speed ⟨1, by omega⟩ + I.speed ⟨2, by omega⟩ := by
        have hmul := mul_le_mul_of_nonneg_right hw0_le hρ_nonneg
        linarith
      have hP := charPoly_add_charPoly_add_linear_le (a := 2) (b := m - 1)
        (by omega) (by omega) hρ_gt1.le hs1_ge2 hs2_step
      have hdeg : m - 1 + 1 = m := by omega
      rw [hdeg] at hP
      have hle_zero : charPoly 2 ρ + charPoly m ρ + (3 - 2 * ρ) ≤ 0 := by linarith
      have hle_m := le_rho_of_add_charPoly_add_linear_le_zero (m := m) (by omega) (by omega)
        (by omega) le_rfl hρ_lt32 hle_zero
      linarith
    · -- Case 4: `tauEll = pO`, `2 ≤ pO` (hence `pO ≤ m - 2` and `m ≥ 4`).
      have ht0_le : I.size ⟨0, by omega⟩ ≤ I.speed ⟨1, by omega⟩ :=
        hs_ge_pred 1 (by omega) le_rfl (by omega)
      have hleft := hchain_left hpO2
      have htpO_le_s : I.size ⟨pO - 1, by omega⟩ ≤ I.speed ⟨pO + 1, by omega⟩ := by
        have h := speed_ge_size_sub_two hnorm hoptA hpO htauEll htauS (by omega) (by omega)
          hopt0 hopt_pO hcard_rest (p := ⟨pO + 1, by omega⟩)
          (by change pO < pO + 1; omega) (by change pO + 1 ≤ tauEll + 1; omega)
        have hsz : I.size ⟨(⟨pO + 1, by omega⟩ : Fin m).val - 2, by omega⟩ =
            I.size ⟨pO - 1, by omega⟩ := rfl
        rwa [hsz] at h
      have hch_r := hchain_right (pO + 1) (by omega) (by omega) (by omega)
      have htm_bound : ρ ^ (m - 2) * I.speed ⟨1, by omega⟩ -
          ∑ j ∈ Finset.range (m - 2), ρ ^ j ≤ I.size ⟨m - 1, by omega⟩ := by
        have hc := chain_compose hρ_nonneg hch_r (le_trans hleft htpO_le_s)
        have hdeg : m - (pO + 1) + (pO - 1) = m - 2 := by omega
        rwa [hdeg] at hc
      have hmul_tm : ρ ^ (m - 1) * I.speed ⟨1, by omega⟩ -
          ∑ j ∈ Finset.Ico 1 (m - 1), ρ ^ j ≤ I.size ⟨m - 1, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left htm_bound hρ_nonneg
        rw [mul_sub, ← mul_assoc, ← pow_succ', mul_sum_range_eq_sum_Ico] at h
        have hdeg : m - 2 + 1 = m - 1 := by omega
        rw [hdeg] at h
        linarith
      have hmul_pO : ρ ^ 2 * I.speed ⟨pO, hpO⟩ - ∑ j ∈ Finset.Ico 1 2, ρ ^ j ≤
          I.size ⟨pO, by omega⟩ * ρ := by
        have h := mul_le_mul_of_nonneg_left (hEq1_pos pO hpO (by omega)) hρ_nonneg
        have hIco2 : ∑ j ∈ Finset.Ico 1 2, ρ ^ j = ρ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_Ico_succ_top le_rfl,
            Finset.Ico_self, Finset.sum_empty, zero_add, pow_one]
        rw [hIco2, pow_two]
        linarith
      have hw0_le : I.size ⟨pO, by omega⟩ + I.size ⟨m - 1, by omega⟩ ≤
          I.speed ⟨0, by omega⟩ := by
        have hw := workload_le_speed_of_optimal hnorm hoptA ⟨0, by omega⟩
        rw [hw0_eq] at hw
        have h1 : I.size ⟨tauEll, htauEll⟩ = I.size ⟨pO, by omega⟩ := by congr 1; ext; dsimp; omega
        have h2 : I.size ⟨tauS, htauS⟩ = I.size ⟨m - 1, by omega⟩ := by congr 1; ext; dsimp; omega
        linarith
      have hcomb : (I.size ⟨pO, by omega⟩ + I.size ⟨m - 1, by omega⟩) * ρ ≤
          I.speed ⟨1, by omega⟩ + I.speed ⟨pO, hpO⟩ := by
        have hmul := mul_le_mul_of_nonneg_right hw0_le hρ_nonneg
        linarith
      have hs1_ge2 : 2 ≤ I.speed ⟨1, by omega⟩ :=
        le_trans hs_pO_ge2 (hspeed (Fin.le_iff_val_le_val.mpr (by change 1 ≤ pO; omega)))
      have hP1 := charPoly_le_of_speed_ge_two (k := m - 1) hρ_gt1.le hs1_ge2
      have hP2 := charPoly_le_of_speed_ge_two (k := 2) hρ_gt1.le hs_pO_ge2
      have hle_zero : charPoly (m - 1) ρ + charPoly 2 ρ ≤ 0 := by linarith
      have hle_m := le_rho_of_add_charPoly_le_zero (m := m) (by omega) (by omega)
        (by omega) (by omega) hle_zero
      linarith

end Lemma13

section Theorem2

/-- **Theorem 2** (, Section 4 of `arXiv:2203.02724`):
Any instance `I = (m, m + 2, s, t)` is not minimal. -/
theorem theorem_thm2 {m : ℕ} (I : Instance m (m + 2)) : ¬ IsMinimal I := by
  intro hmin
  have hm_pos : 0 < m := ((isMinimal_iff I).mp hmin).1
  -- Handle `m = 1` and `m = 2` directly.
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
  · -- `m = 1`: every schedule assigns all tasks to processor `0`, so `ρ_I = 1`.
    have hopt_pos : 0 < optMakespan I := ((isMinimal_iff I).mp hmin).2.2.1
    have hlt := ((isMinimal_iff I).mp hmin).2.2.2 1 1 le_rfl (by omega) (by simp)
      unitInstance Nat.one_pos Nat.one_pos (by rw [optMakespan_unitInstance]; norm_num)
    rw [approxRatio_unitInstance] at hlt
    obtain ⟨A₀, _, hA₀⟩ := exists_lptSchedule_eq_lptMakespan I Nat.one_pos
    obtain ⟨B, hB⟩ := exists_optAssignment I Nat.one_pos
    have hAB : A₀ = B := funext fun i ↦ Subsingleton.elim (A₀ i) (B i)
    have hlpt_eq : lptMakespan I = optMakespan I := by
      rw [← hA₀, hAB, (isOptimal_iff I B).mp hB]
    rw [approxRatio_eq_div, hlpt_eq, div_self hopt_pos.ne'] at hlt
    linarith
  · -- `m = 2`: `ρ_I ≤ ρ_2 = ρ(gisInstance 2)` contradicts minimality at `(2, 4)`.
    have hle : approxRatio I ≤ rho 2 :=
      approxRatio_le_rho_two I (by omega) ((isMinimal_iff I).mp hmin).2.2.1
    have hlt := ((isMinimal_iff I).mp hmin).2.2.2 2 3 le_rfl (by omega) (by simp)
      (gisInstance 2 (by omega)) (by omega) (by omega)
      (by rw [optMakespan_gisInstance (by omega)]; norm_num)
    rw [approxRatio_gisInstance (by omega)] at hlt
    linarith
  · -- `m ≥ 3`: pass to a canonical minimal normalized instance with LPT and optimal schedules.
    obtain ⟨I', A, A_opt, hmin', hnorm', _, hord', hmax', hoptA', hantiA, htie⟩ :=
      exists_canonical_minimal hmin
    obtain ⟨_, _, _, hspeed, hsize, _⟩ := (isNormalized_iff I').mp hnorm'
    set ρ := approxRatio I' with hρ_def
    obtain ⟨hρ_gt_m, hρ_43, _⟩ := rho_bounds_of_minimal_nPlusTwo hmin' hm3
    have hρ_gt1 : 1 < ρ := by linarith
    have hρ_nonneg : 0 ≤ ρ := by linarith
    -- Extract the LPT and optimal structures from Section 4 lemmas.
    obtain ⟨pL, tauL, hpL, htauL, hpL_lt_tauL, hlpt_pL, hlpt_lt, hlpt_ge⟩ :=
      exists_lpt_nPlusTwo hmin' hnorm' hord' hmax' hoptA' htie hm3
    obtain ⟨pO, hpO, hpO_pos, hcard0, hcard_pO, hcard_rest⟩ :=
      exists_opt_nPlusTwo hmin' hnorm' hord' hmax' hoptA' htie hm3
    have hpL_lt_pO : pL < pO :=
      lemma_sec43 hmin' hnorm' hord' hmax' hoptA' hm3 hpL htauL hpO hpL_lt_tauL
        hlpt_pL hcard0 hcard_pO hcard_rest
    have hpO_lt_tauL : pO < tauL :=
      lemma_pO_lt_tauL hmin' hnorm' hord' hmax' hoptA' hm3 hpL htauL hpO hpL_lt_tauL
        hlpt_pL hlpt_lt hcard0 hcard_rest
    have hopt_pO : taskSet A_opt ⟨pO, hpO⟩ = {⟨m, by omega⟩, ⟨m + 1, by omega⟩} :=
      lemma_opt_pO_eq hmin' hnorm' hord' hmax' hoptA' hm3 hpL htauL hpO hpL_lt_pO hpO_lt_tauL
        hlpt_pL hlpt_lt hcard0 hcard_pO hcard_rest
    obtain ⟨a, b, hab, hopt0_ab⟩ := Finset.card_eq_two.mp hcard0
    obtain ⟨j_ell, j_s, hlt_j, hopt0'⟩ :
        ∃ j_ell j_s : Fin (m + 2), j_ell < j_s ∧ taskSet A_opt ⟨0, by omega⟩ = {j_ell, j_s} := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, hopt0_ab⟩
      · exact ⟨b, a, h, by rw [hopt0_ab, Finset.pair_comm]⟩
    set tauEll := j_ell.val
    set tauS := j_s.val
    have htauEll : tauEll < m + 2 := j_ell.isLt
    have htauS : tauS < m + 2 := j_s.isLt
    have hopt0 : taskSet A_opt ⟨0, by omega⟩ = {⟨tauEll, htauEll⟩, ⟨tauS, htauS⟩} := hopt0'
    obtain ⟨htauEll_ge, htauEll_le, htauS_eq⟩ :=
      lemma_lem11 hmin' hnorm' hord' hmax' hoptA' hm3 hpL htauL hpO htauEll htauS
        hpL_lt_pO hpO_lt_tauL hlt_j hlpt_pL hlpt_lt hopt0 hcard_rest
    have hρ_lt32 : ρ < 3 / 2 :=
      lemma_lem122 hmin' hnorm' hord' hmax' hoptA' hpO hpL_lt_pO hpO_lt_tauL hlpt_lt hopt_pO
    have hpO1_le_tauEll : pO + 1 ≤ tauEll :=
      lemma_lem13 hmin' hnorm' hord' hmax' hoptA' hm3 hpL htauL hpO htauEll htauS
        hpL_lt_pO hpO_lt_tauL htauEll_ge htauEll_le htauS_eq hlpt_pL hlpt_lt hlpt_ge
        hopt0 hopt_pO hcard_rest
    -- Shared structural facts for all four cases.
    have hs_pO_ge2 : 2 ≤ I'.speed ⟨pO, hpO⟩ := two_le_speed_pO hnorm' hoptA' hpO hopt_pO
    have htm1_le : I'.size ⟨m, by omega⟩ + 1 ≤ I'.speed ⟨pO, hpO⟩ :=
      size_m_add_one_le_speed_pO hnorm' hoptA' hpO hopt_pO
    have hopt_pred := opt_eq_pred_of_range hmin' hnorm' hord' hmax' hoptA' (b := pO)
      (fun p _ hpt ↦ by
        by_cases hp : p.val = pL
        · rw [show p = ⟨pL, hpL⟩ from Fin.ext hp, hlpt_pL]; simp
        · rw [hlpt_lt p (by omega) hp]; simp)
      (fun p hp1 hpt ↦ hcard_rest p (by omega) (by omega))
    have hs_ge_pred : ∀ (k : ℕ) (hk : k < m), 1 ≤ k → k < pO →
        I'.size ⟨k - 1, by omega⟩ ≤ I'.speed ⟨k, hk⟩ := by
      intro k hk hk1 hkpO
      have hw := workload_le_speed_of_optimal hnorm' hoptA' ⟨k, hk⟩
      rw [workload_eq_sum, hopt_pred ⟨k, hk⟩ hk1 hkpO, Finset.sum_singleton] at hw
      exact hw
    have hsingle_step : ∀ (k : ℕ) (hk : k < m), k < tauL → k ≠ pL →
        I'.speed ⟨k, hk⟩ * ρ - 1 ≤ I'.size ⟨k, by omega⟩ := fun k hk hkt hkpL ↦
      speed_mul_rho_sub_one_le_size hmin' hnorm' hord' hmax' (hlpt_lt ⟨k, hk⟩ hkt hkpL)
    have hstep_pL : I'.speed ⟨pL, hpL⟩ * ρ ≤
        I'.size ⟨pL, by omega⟩ + I'.size ⟨tauL, by omega⟩ + 1 := by
      have h := (le_div_iff₀ (I'.speed_pos ⟨pL, hpL⟩)).mp
        (lemma_sec21 hmin' hnorm' hord' hmax' ⟨pL, hpL⟩)
      rw [workloadWithoutLast_eq_sum, hlpt_pL,
        Finset.sum_pair (by intro h'; have h'' : pL = tauL := congrArg Fin.val h'; omega)] at h
      linarith
    let sp : ℕ → ℝ := fun k ↦ if h : k < m then I'.speed ⟨k, h⟩ else 0
    have hsp_eq : ∀ (k : ℕ) (hk : k < m), sp k = I'.speed ⟨k, hk⟩ := fun k hk ↦ by
      simp only [sp, hk, ↓reduceDIte]
    -- Chain `s(0) → s(pL)`: `s(pL) * ρ ≥ ρ^(pL + 1) * s(0) - ∑_{j ∈ Ico 1 (pL + 1)} ρ^j`.
    have hchain_0_pL : ρ ^ (pL + 1) * I'.speed ⟨0, by omega⟩ -
        ∑ j ∈ Finset.Ico 1 (pL + 1), ρ ^ j ≤ I'.speed ⟨pL, hpL⟩ * ρ := by
      have hch := linear_chain_bound (u := sp) hρ_nonneg (a := 0) (b := pL) (Nat.zero_le pL)
        (fun k _ hkl ↦ by
          rw [hsp_eq k (by omega), hsp_eq (k + 1) (by omega)]
          have h1 := hsingle_step k (by omega) (by omega) (by omega)
          have h2 := hs_ge_pred (k + 1) (by omega) (by omega) (by omega)
          have hsz : I'.size ⟨k + 1 - 1, by omega⟩ = I'.size ⟨k, by omega⟩ := rfl
          rw [hsz] at h2
          linarith)
      rw [hsp_eq 0 (by omega), hsp_eq pL hpL, Nat.sub_zero] at hch
      have hmul := mul_le_mul_of_nonneg_left hch hρ_nonneg
      rw [mul_sub, ← mul_assoc, ← pow_succ', mul_sum_range_eq_sum_Ico] at hmul
      linarith
    -- Chain `s(tauEll + 1) → t(tauL - 1)`:
    -- `t(tauL - 1) ≥ ρ^(tauL - 1 - tauEll) * s(tauEll + 1) - ∑_{j < tauL - 1 - tauEll} ρ^j`.
    have hchain_tauS : ρ ^ (tauL - 1 - tauEll) * I'.speed ⟨tauEll + 1, by omega⟩ -
        ∑ j ∈ Finset.range (tauL - 1 - tauEll), ρ ^ j ≤ I'.size ⟨tauL - 1, by omega⟩ := by
      have hch := linear_chain_bound (u := sp) hρ_nonneg (a := tauEll + 1) (b := tauL - 1)
        (by omega) (fun k hka hkb ↦ by
          rw [hsp_eq k (by omega), hsp_eq (k + 1) (by omega)]
          have h1 := hsingle_step k (by omega) (by omega) (by omega)
          have h2 := speed_ge_size_sub_one hnorm' hoptA' hpO htauEll htauS hpO_pos htauEll_ge
            hopt0 hopt_pO hcard_rest (p := ⟨k + 1, by omega⟩)
            (by change tauEll + 2 ≤ k + 1; omega) (by change k + 1 ≤ tauS; omega)
          have hsz : I'.size ⟨(⟨k + 1, by omega⟩ : Fin m).val - 1, by omega⟩ =
              I'.size ⟨k, by omega⟩ := rfl
          rw [hsz] at h2
          linarith)
      rw [hsp_eq (tauEll + 1) (by omega), hsp_eq (tauL - 1) (by omega)] at hch
      have hlast := hsingle_step (tauL - 1) (by omega) (by omega) (by omega)
      have hc := chain_compose hρ_nonneg
        (show ρ ^ 1 * I'.speed ⟨tauL - 1, by omega⟩ - ∑ j ∈ Finset.range 1, ρ ^ j ≤
            I'.size ⟨tauL - 1, by omega⟩ by simpa [mul_comm] using hlast) hch
      have hdeg : 1 + (tauL - 1 - (tauEll + 1)) = tauL - 1 - tauEll := by omega
      rwa [hdeg] at hc
    -- Step-by-2 descent helper: for `q` with `pO + 2 ≤ q ≤ tauEll + 1`,
    -- `ρ * s(q - 2) - 1 ≤ s(q)` (and also for `q = pO + 1` when `pL < pO - 1`).
    have hstep2 : ∀ (q : ℕ) (hq : q < m), pO < q → q ≤ tauEll + 1 → q - 2 ≠ pL →
        ρ * I'.speed ⟨q - 2, by omega⟩ - 1 ≤ I'.speed ⟨q, hq⟩ := by
      intro q hq hqpO hqtau hqne
      have h1 := hsingle_step (q - 2) (by omega) (by omega) hqne
      have h2 := speed_ge_size_sub_two hnorm' hoptA' hpO htauEll htauS hpO_pos hlt_j
        hopt0 hopt_pO hcard_rest (p := ⟨q, hq⟩) hqpO hqtau
      linarith
    -- Also `s(pO + 1) ≥ t(pO - 1) ≥ t(pO) ≥ s(pO) * ρ - 1`.
    have ht_pO_sub1_le_s : I'.size ⟨pO - 1, by omega⟩ ≤ I'.speed ⟨pO + 1, by omega⟩ := by
      have h := speed_ge_size_sub_two hnorm' hoptA' hpO htauEll htauS hpO_pos hlt_j
        hopt0 hopt_pO hcard_rest (p := ⟨pO + 1, by omega⟩) (by change pO < pO + 1; omega)
        (by change pO + 1 ≤ tauEll + 1; omega)
      have hsz : I'.size ⟨(⟨pO + 1, by omega⟩ : Fin m).val - 2, by omega⟩ =
          I'.size ⟨pO - 1, by omega⟩ := rfl
      rwa [hsz] at h
    have hs_pO1_step : I'.speed ⟨pO, hpO⟩ * ρ - 1 ≤ I'.speed ⟨pO + 1, by omega⟩ := by
      have h1 := hsingle_step pO hpO hpO_lt_tauL (by omega)
      have h2 : I'.size ⟨pO, by omega⟩ ≤ I'.size ⟨pO - 1, by omega⟩ :=
        hsize (Fin.le_iff_val_le_val.mpr (by change pO - 1 ≤ pO; omega))
      linarith
    -- Split into the 4 cases: `(pL = pO - 1 vs pL < pO - 1)` × `(tauL = m vs tauL < m)`.
    by_cases htauLm : tauL = m
    · -- `tauL = m` (Cases 1 and 2).
      subst tauL
      -- Equation (2)/(3): combine `s(pL) * ρ` with `s(0) ≥ t(tauEll) + t(m - 1)`.
      have hbase_sum :
          (ρ ^ (pL + 2) * I'.speed ⟨tauEll, by omega⟩ - ∑ j ∈ Finset.Ico 1 (pL + 2), ρ ^ j) +
          (ρ ^ (m - tauEll + pL) * I'.speed ⟨tauEll + 1, by omega⟩ -
            ∑ j ∈ Finset.Ico 1 (m - tauEll + pL), ρ ^ j) ≤
          I'.speed ⟨pL, hpL⟩ * ρ := by
        have hw0_le : I'.size ⟨tauEll, by omega⟩ + I'.size ⟨m - 1, by omega⟩ ≤
            I'.speed ⟨0, by omega⟩ := by
          have hw := workload_le_speed_of_optimal hnorm' hoptA' ⟨0, by omega⟩
          rw [workload_eq_sum, hopt0,
            Finset.sum_pair (by intro h; have h' : tauEll = tauS := congrArg Fin.val h; omega)]
              at hw
          have h2 : I'.size ⟨tauS, htauS⟩ = I'.size ⟨m - 1, by omega⟩ := by
            congr 1; ext; dsimp; omega
          linarith
        have ht_ell := hsingle_step tauEll (by omega) (by omega) (by omega)
        have hpart1 : ρ ^ (pL + 2) * I'.speed ⟨tauEll, by omega⟩ -
            ∑ j ∈ Finset.Ico 1 (pL + 2), ρ ^ j ≤
            ρ ^ (pL + 1) * I'.size ⟨tauEll, by omega⟩ - ∑ j ∈ Finset.Ico 1 (pL + 1), ρ ^ j := by
          have h := chain_lift_Ico hρ_nonneg (a := pL + 1) (d := 1) (by omega)
            (show ρ ^ 1 * I'.speed ⟨tauEll, by omega⟩ - ∑ j ∈ Finset.range 1, ρ ^ j ≤
                I'.size ⟨tauEll, by omega⟩ by simpa [mul_comm] using ht_ell) le_rfl
          have hdeg : pL + 1 + 1 = pL + 2 := by omega
          rwa [hdeg] at h
        have hpart2 : ρ ^ (m - tauEll + pL) * I'.speed ⟨tauEll + 1, by omega⟩ -
            ∑ j ∈ Finset.Ico 1 (m - tauEll + pL), ρ ^ j ≤
            ρ ^ (pL + 1) * I'.size ⟨m - 1, by omega⟩ := by
          have h := chain_lift_Ico hρ_nonneg (a := pL + 1) (d := m - 1 - tauEll) (by omega)
            hchain_tauS le_rfl
          have hdeg : pL + 1 + (m - 1 - tauEll) = m - tauEll + pL := by omega
          rw [hdeg] at h
          have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Ico 1 (pL + 1), ρ ^ j :=
            Finset.sum_nonneg fun j _ ↦ pow_nonneg hρ_nonneg j
          linarith
        have hmul0 := mul_le_mul_of_nonneg_left hw0_le (pow_nonneg hρ_nonneg (pL + 1))
        linarith
      by_cases hpL_eq : pL = pO - 1
      · -- Case 1: `pL = pO - 1`, `tauL = m`.
        have hspL_bound : I'.speed ⟨pL, hpL⟩ * ρ ≤
            I'.speed ⟨pO, hpO⟩ + I'.speed ⟨pO + 1, by omega⟩ := by
          have hsz : I'.size ⟨pL, by omega⟩ = I'.size ⟨pO - 1, by omega⟩ := by
            congr 1; ext; dsimp; omega
          linarith
        -- Step-by-2 descent from `tauEll` and `tauEll + 1` down to `{pO, pO + 1}`.
        have hpair_step2 : ∃ α' β' : ℕ, 1 ≤ α' ∧ α' ≤ m - 1 ∧ 1 ≤ β' ∧ β' + 1 ≤ m - 1 ∧
            (ρ ^ α' * I'.speed ⟨pO, hpO⟩ - ∑ j ∈ Finset.Ico 1 α', ρ ^ j) +
            (ρ ^ β' * I'.speed ⟨pO + 1, by omega⟩ - ∑ j ∈ Finset.Ico 1 β', ρ ^ j) ≤
            I'.speed ⟨pL, hpL⟩ * ρ := by
          set d := tauEll - pO
          have hd_pos : 1 ≤ d := by omega
          rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
          · -- `d = 2 * k`, `k ≥ 1`.
            have hk_pos : 1 ≤ k := by omega
            have hch1 := linear_chain_step2_bound (u := sp) hρ_nonneg pO k (fun i hi ↦ by
              rw [hsp_eq (pO + 2 * i) (by omega), hsp_eq (pO + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO + 2 * (i + 1) - 2, by omega⟩ : Fin m) = ⟨pO + 2 * i, by omega⟩ := by
                ext; dsimp; omega
              rwa [hidx] at h)
            have hch2 := linear_chain_step2_bound (u := sp) hρ_nonneg (pO + 1) k (fun i hi ↦ by
              rw [hsp_eq (pO + 1 + 2 * i) (by omega), hsp_eq (pO + 1 + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO + 1 + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO + 1 + 2 * (i + 1) - 2, by omega⟩ : Fin m) =
                  ⟨pO + 1 + 2 * i, by omega⟩ := by ext; dsimp; omega
              rwa [hidx] at h)
            rw [hsp_eq pO hpO, hsp_eq (pO + 2 * k) (by omega)] at hch1
            rw [hsp_eq (pO + 1) (by omega), hsp_eq (pO + 1 + 2 * k) (by omega)] at hch2
            have heq1 : (⟨pO + 2 * k, by omega⟩ : Fin m) = ⟨tauEll, by omega⟩ := by
              ext; dsimp; omega
            have heq2 : (⟨pO + 1 + 2 * k, by omega⟩ : Fin m) = ⟨tauEll + 1, by omega⟩ := by
              ext; dsimp; omega
            rw [heq1] at hch1; rw [heq2] at hch2
            have hl1 := chain_lift_Ico hρ_nonneg (a := pL + 2) (d := k) (by omega) hch1 le_rfl
            have hl2 := chain_lift_Ico hρ_nonneg (a := m - tauEll + pL) (d := k) (by omega)
              hch2 le_rfl
            refine ⟨pL + 2 + k, m - tauEll + pL + k, by omega, by omega, by omega, by omega, ?_⟩
            linarith
          · -- `d = 2 * k + 1`, `k ≥ 0`.
            have hch1 := linear_chain_step2_bound (u := sp) hρ_nonneg (pO + 1) k (fun i hi ↦ by
              rw [hsp_eq (pO + 1 + 2 * i) (by omega), hsp_eq (pO + 1 + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO + 1 + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO + 1 + 2 * (i + 1) - 2, by omega⟩ : Fin m) =
                  ⟨pO + 1 + 2 * i, by omega⟩ := by ext; dsimp; omega
              rwa [hidx] at h)
            have hch2 := linear_chain_step2_bound (u := sp) hρ_nonneg pO (k + 1) (fun i hi ↦ by
              rw [hsp_eq (pO + 2 * i) (by omega), hsp_eq (pO + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO + 2 * (i + 1) - 2, by omega⟩ : Fin m) = ⟨pO + 2 * i, by omega⟩ := by
                ext; dsimp; omega
              rwa [hidx] at h)
            rw [hsp_eq (pO + 1) (by omega), hsp_eq (pO + 1 + 2 * k) (by omega)] at hch1
            rw [hsp_eq pO hpO, hsp_eq (pO + 2 * (k + 1)) (by omega)] at hch2
            have heq1 : (⟨pO + 1 + 2 * k, by omega⟩ : Fin m) = ⟨tauEll, by omega⟩ := by
              ext; dsimp; omega
            have heq2 : (⟨pO + 2 * (k + 1), by omega⟩ : Fin m) = ⟨tauEll + 1, by omega⟩ := by
              ext; dsimp; omega
            rw [heq1] at hch1; rw [heq2] at hch2
            have hl1 := chain_lift_Ico hρ_nonneg (a := pL + 2) (d := k) (by omega) hch1 le_rfl
            have hl2 := chain_lift_Ico hρ_nonneg (a := m - tauEll + pL) (d := k + 1) (by omega)
              hch2 le_rfl
            refine ⟨m - tauEll + pL + (k + 1), pL + 2 + k, by omega, by omega, by omega, by omega,
              ?_⟩
            linarith
        obtain ⟨α', β', hα1, hαm, hβ1, hβm, hcomb⟩ := hpair_step2
        have hP := charPoly_add_charPoly_add_linear_le hα1 hβ1 hρ_gt1.le hs_pO_ge2 hs_pO1_step
        have hle_zero : charPoly α' ρ + charPoly (β' + 1) ρ + (3 - 2 * ρ) ≤ 0 := by linarith
        have hle_m := le_rho_of_add_charPoly_add_linear_le_zero (m := m)
          hα1 (by omega) (by omega) (by omega) hρ_lt32 hle_zero
        linarith
      · -- Case 2: `pL < pO - 1`, `tauL = m`.
        have hpL_lt2 : pL + 1 < pO := by omega
        have htpL_le_s : I'.size ⟨pL, by omega⟩ ≤ I'.speed ⟨pL + 1, by omega⟩ := by
          have h := hs_ge_pred (pL + 1) (by omega) (by omega) hpL_lt2
          have hsz : I'.size ⟨pL + 1 - 1, by omega⟩ = I'.size ⟨pL, by omega⟩ := rfl
          rwa [hsz] at h
        have hspL_bound : I'.speed ⟨pL, hpL⟩ * ρ ≤
            I'.speed ⟨pL + 1, by omega⟩ + I'.speed ⟨pO, hpO⟩ := by linarith
        -- Chain `s(pL + 1) → s(pO - 1)` in `pO - pL - 2` steps.
        have hchain_mid : ρ ^ (pO - pL - 2) * I'.speed ⟨pL + 1, by omega⟩ -
            ∑ j ∈ Finset.range (pO - pL - 2), ρ ^ j ≤ I'.speed ⟨pO - 1, by omega⟩ := by
          have hch := linear_chain_bound (u := sp) hρ_nonneg (a := pL + 1) (b := pO - 1)
            (by omega) (fun k hka hkb ↦ by
              rw [hsp_eq k (by omega), hsp_eq (k + 1) (by omega)]
              have h1 := hsingle_step k (by omega) (by omega) (by omega)
              have h2 := hs_ge_pred (k + 1) (by omega) (by omega) (by omega)
              have hsz : I'.size ⟨k + 1 - 1, by omega⟩ = I'.size ⟨k, by omega⟩ := rfl
              rw [hsz] at h2
              linarith)
          rw [hsp_eq (pL + 1) (by omega), hsp_eq (pO - 1) (by omega)] at hch
          have hdeg : pO - 1 - (pL + 1) = pO - pL - 2 := by omega
          rwa [hdeg] at hch
        -- Step-by-2 descent from `tauEll, tauEll + 1` down to `{pO - 1, pO}`.
        have hpair_step2 : ∃ α β : ℕ, 1 ≤ α ∧ α ≤ m ∧ 1 ≤ β ∧ β ≤ m ∧
            (ρ ^ α * I'.speed ⟨pL + 1, by omega⟩ - ∑ j ∈ Finset.Ico 1 α, ρ ^ j) +
            (ρ ^ β * I'.speed ⟨pO, hpO⟩ - ∑ j ∈ Finset.Ico 1 β, ρ ^ j) ≤
            I'.speed ⟨pL, hpL⟩ * ρ := by
          set d := tauEll - (pO - 1)
          have hd_ge2 : 2 ≤ d := by omega
          rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
          · -- `d = 2 * k`, `k ≥ 1`.
            have hk_pos : 1 ≤ k := by omega
            have hch1 := linear_chain_step2_bound (u := sp) hρ_nonneg (pO - 1) k (fun i hi ↦ by
              rw [hsp_eq (pO - 1 + 2 * i) (by omega), hsp_eq (pO - 1 + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO - 1 + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO - 1 + 2 * (i + 1) - 2, by omega⟩ : Fin m) =
                  ⟨pO - 1 + 2 * i, by omega⟩ := by ext; dsimp; omega
              rwa [hidx] at h)
            have hch2 := linear_chain_step2_bound (u := sp) hρ_nonneg pO k (fun i hi ↦ by
              rw [hsp_eq (pO + 2 * i) (by omega), hsp_eq (pO + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO + 2 * (i + 1) - 2, by omega⟩ : Fin m) = ⟨pO + 2 * i, by omega⟩ := by
                ext; dsimp; omega
              rwa [hidx] at h)
            rw [hsp_eq (pO - 1) (by omega), hsp_eq (pO - 1 + 2 * k) (by omega)] at hch1
            rw [hsp_eq pO hpO, hsp_eq (pO + 2 * k) (by omega)] at hch2
            have heq1 : (⟨pO - 1 + 2 * k, by omega⟩ : Fin m) = ⟨tauEll, by omega⟩ := by
              ext; dsimp; omega
            have heq2 : (⟨pO + 2 * k, by omega⟩ : Fin m) = ⟨tauEll + 1, by omega⟩ := by
              ext; dsimp; omega
            rw [heq1] at hch1; rw [heq2] at hch2
            have hch1' := chain_compose hρ_nonneg hch1 hchain_mid
            have hl1 := chain_lift_Ico hρ_nonneg (a := pL + 2) (d := k + (pO - pL - 2))
              (by omega) hch1' le_rfl
            have hl2 := chain_lift_Ico hρ_nonneg (a := m - tauEll + pL) (d := k)
              (by omega) hch2 le_rfl
            refine ⟨pL + 2 + (k + (pO - pL - 2)), m - tauEll + pL + k,
              by omega, by omega, by omega, by omega, ?_⟩
            linarith
          · -- `d = 2 * k + 1`, `k ≥ 1`.
            have hk_pos : 1 ≤ k := by omega
            have hch1 := linear_chain_step2_bound (u := sp) hρ_nonneg pO k (fun i hi ↦ by
              rw [hsp_eq (pO + 2 * i) (by omega), hsp_eq (pO + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO + 2 * (i + 1) - 2, by omega⟩ : Fin m) = ⟨pO + 2 * i, by omega⟩ := by
                ext; dsimp; omega
              rwa [hidx] at h)
            have hch2 := linear_chain_step2_bound (u := sp) hρ_nonneg (pO - 1) (k + 1)
              (fun i hi ↦ by
                rw [hsp_eq (pO - 1 + 2 * i) (by omega), hsp_eq (pO - 1 + 2 * (i + 1)) (by omega)]
                have h := hstep2 (pO - 1 + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
                have hidx : (⟨pO - 1 + 2 * (i + 1) - 2, by omega⟩ : Fin m) =
                    ⟨pO - 1 + 2 * i, by omega⟩ := by ext; dsimp; omega
                rwa [hidx] at h)
            rw [hsp_eq pO hpO, hsp_eq (pO + 2 * k) (by omega)] at hch1
            rw [hsp_eq (pO - 1) (by omega), hsp_eq (pO - 1 + 2 * (k + 1)) (by omega)] at hch2
            have heq1 : (⟨pO + 2 * k, by omega⟩ : Fin m) = ⟨tauEll, by omega⟩ := by
              ext; dsimp; omega
            have heq2 : (⟨pO - 1 + 2 * (k + 1), by omega⟩ : Fin m) = ⟨tauEll + 1, by omega⟩ := by
              ext; dsimp; omega
            rw [heq1] at hch1; rw [heq2] at hch2
            have hch2' := chain_compose hρ_nonneg hch2 hchain_mid
            have hl1 := chain_lift_Ico hρ_nonneg (a := pL + 2) (d := k) (by omega) hch1 le_rfl
            have hl2 := chain_lift_Ico hρ_nonneg (a := m - tauEll + pL)
              (d := k + 1 + (pO - pL - 2)) (by omega) hch2' le_rfl
            refine ⟨m - tauEll + pL + (k + 1 + (pO - pL - 2)), pL + 2 + k,
              by omega, by omega, by omega, by omega, ?_⟩
            linarith
        obtain ⟨α, β, hα1, hαm, hβ1, hβm, hcomb⟩ := hpair_step2
        have hs_pL1_ge2 : 2 ≤ I'.speed ⟨pL + 1, by omega⟩ :=
          le_trans hs_pO_ge2 (hspeed (Fin.le_iff_val_le_val.mpr (by change pL + 1 ≤ pO; omega)))
        have hP1 := charPoly_le_of_speed_ge_two (k := α) hρ_gt1.le hs_pL1_ge2
        have hP2 := charPoly_le_of_speed_ge_two (k := β) hρ_gt1.le hs_pO_ge2
        have hle_zero : charPoly α ρ + charPoly β ρ ≤ 0 := by linarith
        have hle_m := le_rho_of_add_charPoly_le_zero hα1 hαm hβ1 hβm hle_zero
        linarith
    · -- `tauL < m` (Cases 3 and 4).
      have htauL_lt : tauL < m := by omega
      have hw'_pL_le : workloadWithoutLast I' A ⟨pL, hpL⟩ ≤ I'.speed ⟨pL, hpL⟩ :=
        lemma_lem12 hmin' hnorm' hord' hmax' hoptA' hpL htauL_lt hpL_lt_pO hpO_lt_tauL
          hlpt_pL hlpt_ge hcard_rest
      by_cases hpL_eq : pL = pO - 1
      · -- Case 3: `pL = pO - 1`, `tauL < m`.
        -- Step-by-2 descent from `tauEll + 1` down to `pO`, composed with `hchain_tauS`.
        have hex_alpha : ∃ α : ℕ, 1 ≤ α ∧ α + 1 ≤ m ∧
            2 * ρ ^ α - ∑ j ∈ Finset.range α, ρ ^ j ≤ I'.size ⟨tauL - 1, by omega⟩ := by
          set d := tauEll + 1 - pO
          have hd_ge2 : 2 ≤ d := by omega
          rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
          · -- `d = 2 * k`, `k ≥ 1`, `tauEll + 1 = pO + 2 * k`.
            have hk_pos : 1 ≤ k := by omega
            have hch := linear_chain_step2_bound (u := sp) hρ_nonneg pO k (fun i hi ↦ by
              rw [hsp_eq (pO + 2 * i) (by omega), hsp_eq (pO + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO + 2 * (i + 1) - 2, by omega⟩ : Fin m) = ⟨pO + 2 * i, by omega⟩ := by
                ext; dsimp; omega
              rwa [hidx] at h)
            rw [hsp_eq pO hpO, hsp_eq (pO + 2 * k) (by omega)] at hch
            have heq : (⟨pO + 2 * k, by omega⟩ : Fin m) = ⟨tauEll + 1, by omega⟩ := by
              ext; dsimp; omega
            rw [heq] at hch
            have hcomp := chain_compose hρ_nonneg hchain_tauS hch
            refine ⟨tauL - 1 - tauEll + k, by omega, by omega, ?_⟩
            have h2 : 2 * ρ ^ (tauL - 1 - tauEll + k) ≤
                ρ ^ (tauL - 1 - tauEll + k) * I'.speed ⟨pO, hpO⟩ := by
              have := mul_le_mul_of_nonneg_left hs_pO_ge2
                (pow_nonneg hρ_nonneg (tauL - 1 - tauEll + k))
              linarith
            linarith
          · -- `d = 2 * k + 1`, `k ≥ 1`, `tauEll + 1 = (pO + 1) + 2 * k`.
            have hk_pos : 1 ≤ k := by omega
            have hch := linear_chain_step2_bound (u := sp) hρ_nonneg (pO + 1) k (fun i hi ↦ by
              rw [hsp_eq (pO + 1 + 2 * i) (by omega), hsp_eq (pO + 1 + 2 * (i + 1)) (by omega)]
              have h := hstep2 (pO + 1 + 2 * (i + 1)) (by omega) (by omega) (by omega) (by omega)
              have hidx : (⟨pO + 1 + 2 * (i + 1) - 2, by omega⟩ : Fin m) =
                  ⟨pO + 1 + 2 * i, by omega⟩ := by ext; dsimp; omega
              rwa [hidx] at h)
            rw [hsp_eq (pO + 1) (by omega), hsp_eq (pO + 1 + 2 * k) (by omega)] at hch
            have heq : (⟨pO + 1 + 2 * k, by omega⟩ : Fin m) = ⟨tauEll + 1, by omega⟩ := by
              ext; dsimp; omega
            rw [heq] at hch
            have hch' := chain_step_one hρ_nonneg hch (by linarith : ρ * I'.speed ⟨pO, hpO⟩ - 1 ≤
              I'.speed ⟨pO + 1, by omega⟩)
            have hcomp := chain_compose hρ_nonneg hchain_tauS hch'
            refine ⟨tauL - 1 - tauEll + (k + 1), by omega, by omega, ?_⟩
            have h2 : 2 * ρ ^ (tauL - 1 - tauEll + (k + 1)) ≤
                ρ ^ (tauL - 1 - tauEll + (k + 1)) * I'.speed ⟨pO, hpO⟩ := by
              have := mul_le_mul_of_nonneg_left hs_pO_ge2
                (pow_nonneg hρ_nonneg (tauL - 1 - tauEll + (k + 1)))
              linarith
            linarith
        obtain ⟨α, hα1, hαm, htauS_lb⟩ := hex_alpha
        -- Show `w'(0) ≤ s(0)`, hence `s(0) ≤ 1 / (ρ - 1)`.
        have hw'0_le : workloadWithoutLast I' A ⟨0, by omega⟩ ≤ I'.speed ⟨0, by omega⟩ := by
          by_cases hpL0 : pL = 0
          · have heq : (⟨0, by omega⟩ : Fin m) = ⟨pL, hpL⟩ := Fin.ext hpL0.symm
            rwa [heq]
          · by_contra hgt
            push Not at hgt
            have hcard0 : (lptWithoutLast A ⟨0, by omega⟩).card = 1 := by
              rw [hlpt_lt ⟨0, by omega⟩ (by change 0 < tauL; omega) (by change 0 ≠ pL; omega)]
              simp
            exact principle_of_domination hmin' hnorm' hord' hmax' hoptA'
              ⟨0, by omega⟩ ⟨0, by omega⟩
              (dominates_self_of_card_one_of_le hcard0
                (le_trans (workload_le_speed_of_optimal hnorm' hoptA' ⟨0, by omega⟩) hgt.le))
        have hs0_le : I'.speed ⟨0, by omega⟩ ≤ 1 / (ρ - 1) := by
          by_contra hgt
          push Not at hgt
          have := lemma_sec41_strict hmin' hnorm' hord' hmax' hρ_gt1 hgt
          linarith
        have ht_le_inv : I'.size ⟨tauL - 1, by omega⟩ ≤ 1 / (2 * (ρ - 1)) := by
          have hw := workload_le_speed_of_optimal hnorm' hoptA' ⟨0, by omega⟩
          rw [workload_eq_sum, hopt0,
            Finset.sum_pair (by intro h; have h' : tauEll = tauS := congrArg Fin.val h; omega)]
              at hw
          have hle_ell : I'.size ⟨tauS, htauS⟩ ≤ I'.size ⟨tauEll, htauEll⟩ :=
            hsize (Fin.le_iff_val_le_val.mpr hlt_j.le)
          have hsz : I'.size ⟨tauS, htauS⟩ = I'.size ⟨tauL - 1, by omega⟩ := by
            congr 1; ext; dsimp; omega
          have h2le : 2 * I'.size ⟨tauL - 1, by omega⟩ ≤ 1 / (ρ - 1) := by linarith
          rw [le_div_iff₀ (by linarith : 0 < 2 * (ρ - 1))]
          have h3 := (le_div_iff₀ (by linarith : 0 < ρ - 1)).mp h2le
          linarith
        -- Multiply `2 * ρ^α - ∑_{j < α} ρ^j ≤ 1 / (2 * (ρ - 1))` by `ρ` to get
        -- `charPoly (α + 1) ρ + (3 * ρ - 4) / (2 * ρ - 2) ≤ 0`.
        have hmul := mul_le_mul_of_nonneg_left (le_trans htauS_lb ht_le_inv) hρ_nonneg
        rw [mul_sub, mul_left_comm, ← pow_succ', mul_sum_range_eq_sum_Ico] at hmul
        have hident : ρ * (1 / (2 * (ρ - 1))) - 2 = -((3 * ρ - 4) / (2 * ρ - 2)) := by
          have hne : (2 : ℝ) * ρ - 2 ≠ 0 := by linarith
          have hne2 : (2 : ℝ) * (ρ - 1) ≠ 0 := by linarith
          field_simp
          ring
        have hle_zero : charPoly (α + 1) ρ + (3 * ρ - 4) / (2 * ρ - 2) ≤ 0 := by
          rw [charPoly_eq]
          linarith
        have hle_m := le_rho_of_charPoly_add_frac_le_zero (m := m) (by omega) hαm hρ_43 hle_zero
        linarith
      · -- Case 4: `pL < pO - 1`, `tauL < m`.
        have hpL_lt2 : pL + 1 < pO := by omega
        have htpL_eq : I'.size ⟨pL, by omega⟩ = workload I' A_opt ⟨pL + 1, by omega⟩ := by
          rw [workload_eq_sum, hopt_pred ⟨pL + 1, by omega⟩ (by change 1 ≤ pL + 1; omega)
            (by change pL + 1 < pO; omega), Finset.sum_singleton]
          rfl
        have hw_pO_le : workload I' A_opt ⟨pO, hpO⟩ ≤ workload I' A_opt ⟨pL + 1, by omega⟩ :=
          hantiA (Fin.le_iff_val_le_val.mpr (by change pL + 1 ≤ pO; omega))
        have hw_pO_ge2 : 2 ≤ workload I' A_opt ⟨pO, hpO⟩ := by
          rw [workload_eq_sum, hopt_pO,
            Finset.sum_pair (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)]
          linarith [one_le_size_of_normalized hnorm' ⟨m, by omega⟩,
            one_le_size_of_normalized hnorm' ⟨m + 1, by omega⟩]
        have hw'_ge3 : 3 ≤ workloadWithoutLast I' A ⟨pL, hpL⟩ := by
          rw [workloadWithoutLast_eq_sum, hlpt_pL,
            Finset.sum_pair (by intro h; have h' : pL = tauL := congrArg Fin.val h; omega)]
          linarith [one_le_size_of_normalized hnorm' ⟨tauL, by omega⟩]
        have hs_pL_gt : 1 / (ρ - 1) < I'.speed ⟨pL, hpL⟩ := by
          have hlt3 : 1 / (ρ - 1) < 3 := by
            rw [div_lt_iff₀ (by linarith : 0 < ρ - 1)]
            linarith
          linarith
        have hgt := lemma_sec41_strict hmin' hnorm' hord' hmax' hρ_gt1 hs_pL_gt
        linarith

end Theorem2

end Papers.arxiv_2203_02724
