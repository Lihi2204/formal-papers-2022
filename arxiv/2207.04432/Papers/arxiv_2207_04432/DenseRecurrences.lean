/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Zhou, Yilan Tan, Limeng Xia, "Simple
   weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$", arXiv:2207.04432,
   https://arxiv.org/abs/2207.04432, DOI: https://doi.org/10.1142/s0219498824502347. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_2207_04432.Preliminary

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dense Module Recurrences for $\mathrm{Y}(\mathfrak{sl}_{2})$

This module formalizes the recursive eigenvalue equations and closed-form solution from
Section 3 (`Dense Modules for \mathrm{Y}(\mathfrak{sl}_{2})`) of Zhou, Tan, and Xia
(`arXiv:2207.04432`):

- First computation of $X_1^{\pm} \cdot v_{\mu+2k}$ (`dense_xMinus_one_action`,
  `dense_xPlus_one_action`), second-difference recurrence `(e18)` (`dense_rec_e18`), intermediate
  identity (`dense_rec_b_mid`), and coupled recurrence `(e17)` (`dense_rec_e17`).
- **Proposition 3.1** (`denseCoeffB`, `denseCoeffB_of_recurrences`,
  `proposition3_1_closed_form`, `proposition3_1_real_interval`): Closed-form formula `(e14)` for
  the $H_1$-eigenvalues
  $$b_{\mu+2k} = \frac{(\mu+2k)(a_\mu + b_\mu)}{\mu} + k(\mu+2k) - a_{\mu+2k},
    \qquad k \in \mathbb{Z},$$
  established for all $\mu \in \mathbb{C} \setminus \{0\}$ (both $\mu \notin 2\mathbb{Z}$ and
  $\mu \in 2\mathbb{Z} \setminus \{0\}$) and specialized to $\mu \in (0, 2] \subset \mathbb{R}$.
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

/-- Closed-form eigenvalue $b_{\mu+2k}$ of $H_1$ on $v_{\mu+2k}$ in Equation `(e14)`
(with the paper's typo $a_u$ corrected to $a_\mu = \frac{1}{4}(\tau - (\mu + 1)^2)$). -/
noncomputable def denseCoeffB (μ τ bμ : ℂ) (k : ℤ) : ℂ :=
  ((μ + 2 * (k : ℂ)) * (aCoeff τ μ + bμ)) / μ +
    (k : ℂ) * (μ + 2 * (k : ℂ)) - aCoeff τ (μ + 2 * (k : ℂ))

theorem denseCoeffB_def (μ τ bμ : ℂ) (k : ℤ) :
    denseCoeffB μ τ bμ k = ((μ + 2 * (k : ℂ)) * (aCoeff τ μ + bμ)) / μ +
      (k : ℂ) * (μ + 2 * (k : ℂ)) - aCoeff τ (μ + 2 * (k : ℂ)) := by rfl

section Section3Recurrences

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

private lemma y_smul_c_smul' (y : YangianSl2) (c : ℂ) (v : V) :
    y • (c • v) = c • (y • v) := by
  rw [← algebraMap_smul YangianSl2 c v, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

private lemma c_smul_y_smul (c : ℂ) (y : YangianSl2) (v : V) :
    (c • y) • v = c • (y • v) :=
  smul_assoc c y v

omit [Module YangianSl2 V] [IsScalarTower ℂ YangianSl2 V] in
private lemma c_smul_c_smul (c₁ c₂ : ℂ) (v : V) :
    c₁ • (c₂ • v) = (c₁ * c₂) • v :=
  smul_smul c₁ c₂ v

omit [Module YangianSl2 V] [IsScalarTower ℂ YangianSl2 V] in
private lemma basis_smul_injective (B : Module.Basis ℤ ℂ V) (k : ℤ) {c₁ c₂ : ℂ}
    (h : c₁ • B k = c₂ • B k) : c₁ = c₂ := by
  have hc := congr_arg (fun v ↦ B.repr v k) h
  simpa using hc

/-- First computation in Proposition 3.1 (lines 313–315): action of $X_1^-$ on
$v_{\mu+2k}$. -/
theorem dense_xMinus_one_action {μ τ : ℂ} {B : Module.Basis ℤ ℂ V}
    (hB : IsSl2DenseBasis μ τ B) (b : ℤ → ℂ)
    (hb : ∀ k : ℤ, sl2H 1 • B k = b k • B k) (k : ℤ) :
    sl2F 1 • B k =
      (-((1 : ℂ) / 2) * (b (k - 1) - b k + 2 * (μ + 2 * (k : ℂ)) - 2)) •
        B (k - 1) := by
  have ⟨hxm, _, hh0, _⟩ := (isSl2DenseBasis_iff μ τ B).mp hB
  have hstep := congr_arg (fun a : YangianSl2 ↦ a • B k) (lemma2_4_step_xMinus 0)
  simp only [bracket_def, sub_smul, mul_smul, neg_smul, c_smul_y_smul, smul_sub,
    y_smul_c_smul', hxm, hh0, hb, pow_two] at hstep
  simp only [c_smul_c_smul] at hstep
  rw [hstep, ← sub_smul, ← sub_smul, ← sub_smul, ← neg_smul]
  congr 1
  push_cast
  ring

/-- First computation in Proposition 3.1 (lines 313–317): action of $X_1^+$ on $v_{\mu+2k}$
(correcting the paper's $a_\mu$ to $a_{\mu+2k}$). -/
theorem dense_xPlus_one_action {μ τ : ℂ} {B : Module.Basis ℤ ℂ V}
    (hB : IsSl2DenseBasis μ τ B) (b : ℤ → ℂ)
    (hb : ∀ k : ℤ, sl2H 1 • B k = b k • B k) (k : ℤ) :
    sl2E 1 • B k =
      (((1 : ℂ) / 2) * aCoeff τ (μ + 2 * (k : ℂ)) *
        (b (k + 1) - b k - 2 * (μ + 2 * (k : ℂ)) - 2)) • B (k + 1) := by
  have ⟨_, hxp, hh0, _⟩ := (isSl2DenseBasis_iff μ τ B).mp hB
  have hstep := congr_arg (fun a : YangianSl2 ↦ a • B k) (lemma2_4_step_xPlus 0)
  simp only [bracket_def, sub_smul, mul_smul, c_smul_y_smul, smul_sub,
    y_smul_c_smul', hxp, hh0, hb, pow_two] at hstep
  simp only [c_smul_c_smul] at hstep
  rw [hstep, ← sub_smul, ← sub_smul, ← sub_smul]
  congr 1
  push_cast
  ring

/-- **Equation `(e18)`** (Proposition 3.1, line 310):
$b_{\mu+2k} - 2 b_{\mu+2k-2} + b_{\mu+2k-4} = 6$ for all $k \in \mathbb{Z}$. -/
theorem dense_rec_e18 {μ τ : ℂ} {B : Module.Basis ℤ ℂ V}
    (hB : IsSl2DenseBasis μ τ B) (b : ℤ → ℂ)
    (hb : ∀ k : ℤ, sl2H 1 • B k = b k • B k) (k : ℤ) :
    b k - 2 * b (k - 1) + b (k - 2) = 6 := by
  have ⟨hxm, _, _, _⟩ := (isSl2DenseBasis_iff μ τ B).mp hB
  have hrel := congr_arg (fun a : YangianSl2 ↦ a • B k) (sl2F_succ_comm_sl2F 0 0)
  simp only [zero_add, sub_smul, neg_smul, add_smul, mul_smul] at hrel
  simp only [dense_xMinus_one_action hB b hb, hxm, y_smul_c_smul'] at hrel
  have hk12 : k - 1 - 1 = k - 2 := by ring
  rw [hk12, ← two_smul ℂ (B (k - 2)), ← neg_smul] at hrel
  simp only [← sub_smul] at hrel
  have hcoeff := basis_smul_injective B (k - 2) hrel
  push_cast at hcoeff
  linear_combination -hcoeff

/-- **Proposition 3.1** (line 328):
$b_{\mu+2k} = -a_{\mu+2k} + \frac{\mu+2k}{2}(b_{\mu+2k} - b_{\mu+2k-2} - 2\mu - 4k + 2)$. -/
theorem dense_rec_b_mid {μ τ : ℂ} {B : Module.Basis ℤ ℂ V}
    (hB : IsSl2DenseBasis μ τ B) (b : ℤ → ℂ)
    (hb : ∀ k : ℤ, sl2H 1 • B k = b k • B k) (k : ℤ) :
    b k = -aCoeff τ (μ + 2 * (k : ℂ)) +
      ((μ + 2 * (k : ℂ)) / 2) *
        (b k - b (k - 1) - 2 * (μ + 2 * (k : ℂ)) + 2) := by
  have ⟨hxm, _, _, _⟩ := (isSl2DenseBasis_iff μ τ B).mp hB
  have hrel := congr_arg (fun a : YangianSl2 ↦ a • B k) (sl2E_comm_sl2F 1 0)
  simp only [add_zero, sub_smul, mul_smul, smul_sub, hb, hxm,
    dense_xPlus_one_action hB b hb, y_smul_c_smul'] at hrel
  simp only [c_smul_c_smul] at hrel
  have hk1 : k - 1 + 1 = k := sub_add_cancel k 1
  have hk2 : k + 1 - 1 = k := add_sub_cancel_right k 1
  rw [hk1, hk2] at hrel
  simp only [← sub_smul] at hrel
  have hcoeff := basis_smul_injective B k hrel
  have hashift : aCoeff τ (μ + 2 * ((k - 1 : ℤ) : ℂ)) =
      aCoeff τ (μ + 2 * (k : ℂ)) + (μ + 2 * (k : ℂ)) := by
    have h := aCoeff_shift τ (μ + 2 * (k : ℂ))
    have heq : μ + 2 * (k : ℂ) - 2 = μ + 2 * ((k - 1 : ℤ) : ℂ) := by
      push_cast; ring
    rwa [heq] at h
  have he18 := dense_rec_e18 hB b hb (k + 1)
  have hk1' : k + 1 - 1 = k := add_sub_cancel_right k 1
  have hk2' : k + 1 - 2 = k - 1 := by ring
  rw [hk1', hk2'] at he18
  rw [hashift] at hcoeff
  push_cast at hcoeff he18 ⊢
  linear_combination -hcoeff - ((1 : ℂ) / 2) * aCoeff τ (μ + 2 * (k : ℂ)) * he18

/-- **Equation `(e17)`** (Proposition 3.1, line 346):
$(\mu+2k)(b_{\mu+2k-2} + a_{\mu+2k-2}) = (\mu+2k-2)(b_{\mu+2k} + a_{\mu+2k} - \mu - 2k)$. -/
theorem dense_rec_e17 {μ τ : ℂ} {B : Module.Basis ℤ ℂ V}
    (hB : IsSl2DenseBasis μ τ B) (b : ℤ → ℂ)
    (hb : ∀ k : ℤ, sl2H 1 • B k = b k • B k) (k : ℤ) :
    (μ + 2 * (k : ℂ)) * (b (k - 1) + aCoeff τ (μ + 2 * ((k - 1 : ℤ) : ℂ))) =
      (μ + 2 * ((k - 1 : ℤ) : ℂ)) *
        (b k + aCoeff τ (μ + 2 * (k : ℂ)) - (μ + 2 * (k : ℂ))) := by
  have hmid := dense_rec_b_mid hB b hb k
  have hashift : aCoeff τ (μ + 2 * ((k - 1 : ℤ) : ℂ)) =
      aCoeff τ (μ + 2 * (k : ℂ)) + (μ + 2 * (k : ℂ)) := by
    have h := aCoeff_shift τ (μ + 2 * (k : ℂ))
    have heq : μ + 2 * (k : ℂ) - 2 = μ + 2 * ((k - 1 : ℤ) : ℂ) := by
      push_cast; ring
    rwa [heq] at h
  rw [hashift]
  push_cast at hmid ⊢
  linear_combination 2 * hmid

/-- **Proposition 3.1** (closed-form `(e14)` for all $\mu \in \mathbb{C} \setminus \{0\}$):
If $b_k$ satisfies `(e18)` and `(e17)` with $\mu \neq 0$, then
$b_k = \frac{(\mu + 2k)(a_\mu + b_0)}{\mu} + k(\mu + 2k) - a_{\mu + 2k}$
for every $k \in \mathbb{Z}$. -/
theorem denseCoeffB_of_recurrences {μ τ : ℂ} (hμ : μ ≠ 0) (b : ℤ → ℂ)
    (he18 : ∀ k : ℤ, b k - 2 * b (k - 1) + b (k - 2) = 6)
    (he17 : ∀ k : ℤ,
      (μ + 2 * (k : ℂ)) * (b (k - 1) + aCoeff τ (μ + 2 * ((k - 1 : ℤ) : ℂ))) =
        (μ + 2 * ((k - 1 : ℤ) : ℂ)) *
          (b k + aCoeff τ (μ + 2 * (k : ℂ)) - (μ + 2 * (k : ℂ)))) (k : ℤ) :
    b k = denseCoeffB μ τ (b 0) k := by
  by_cases h_no_zero : ∀ m : ℤ, μ + 2 * (m : ℂ) ≠ 0
  · -- Case 1: μ + 2m ≠ 0 for all m ∈ ℤ
    have hq_step : ∀ m : ℤ,
        (b (m - 1) + aCoeff τ (μ + 2 * ((m - 1 : ℤ) : ℂ))) / (μ + 2 * ((m - 1 : ℤ) : ℂ)) =
          (b m + aCoeff τ (μ + 2 * (m : ℂ))) / (μ + 2 * (m : ℂ)) - 1 := by
      intro m
      have hm0 := h_no_zero m
      have hm1 := h_no_zero (m - 1)
      have h17 := he17 m
      field_simp [hm0, hm1]
      linear_combination h17
    have hq_all : ∀ m : ℤ,
        (b m + aCoeff τ (μ + 2 * (m : ℂ))) / (μ + 2 * (m : ℂ)) =
          (b 0 + aCoeff τ μ) / μ + (m : ℂ) := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ihn =>
        have hstep := hq_step ((n : ℤ) + 1)
        have hsub : ((n : ℤ) + 1 - 1) = (n : ℤ) := add_sub_cancel_right _ 1
        rw [hsub, ihn] at hstep
        push_cast at hstep ⊢
        linear_combination -hstep
      | pred n ihn =>
        have hstep := hq_step (-(n : ℤ))
        have hsub : (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hsub, ihn] at hstep
        push_cast at hstep ⊢
        have hz : -(↑n + 1 : ℤ) = -↑n - 1 := by ring
        have ha : μ + 2 * -(↑n + 1 : ℂ) = μ + 2 * (-↑n - 1) := by ring
        rw [hz, ha] at hstep
        linear_combination hstep
    have hqk := hq_all k
    have hk0 := h_no_zero k
    simp only [denseCoeffB_def]
    field_simp [hk0, hμ] at hqk ⊢
    linear_combination hqk
  · -- Case 2: μ + 2 k₀ = 0 for a unique nonzero integer k₀
    push Not at h_no_zero
    rcases h_no_zero with ⟨k₀, hk₀⟩
    have hμ_eq : μ = -2 * (k₀ : ℂ) := by linear_combination hk₀
    have hk₀_ne : k₀ ≠ 0 := by
      intro h0
      simp only [h0, Int.cast_zero, mul_zero] at hμ_eq
      exact hμ hμ_eq
    have hw_eq : ∀ m : ℤ, μ + 2 * (m : ℂ) = 2 * ((m - k₀ : ℤ) : ℂ) := by
      intro m; rw [hμ_eq]; push_cast; ring
    have hw_ne : ∀ m : ℤ, m ≠ k₀ → μ + 2 * (m : ℂ) ≠ 0 := by
      intro m hne
      rw [hw_eq m]
      refine mul_ne_zero two_ne_zero ?_
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    -- At k₀: b k₀ = - aCoeff τ 0
    have hbk₀ : b k₀ = -aCoeff τ 0 := by
      have h17 := he17 k₀
      have hw0 : μ + 2 * (k₀ : ℂ) = 0 := hk₀
      have hwm1 : μ + 2 * ((k₀ - 1 : ℤ) : ℂ) = -2 := by rw [hw_eq]; push_cast; ring
      rw [hw0, hwm1, zero_mul] at h17
      linear_combination h17 / 2
    -- Bridge across the zero weight via (e18) at k₀ + 1
    have hbridge :
        (b (k₀ - 1) + aCoeff τ (μ + 2 * ((k₀ - 1 : ℤ) : ℂ))) /
            (μ + 2 * ((k₀ - 1 : ℤ) : ℂ)) =
          (b (k₀ + 1) + aCoeff τ (μ + 2 * ((k₀ + 1 : ℤ) : ℂ))) /
            (μ + 2 * ((k₀ + 1 : ℤ) : ℂ)) - 2 := by
      have h18 := he18 (k₀ + 1)
      have hs1 : k₀ + 1 - 1 = k₀ := add_sub_cancel_right k₀ 1
      have hs2 : k₀ + 1 - 2 = k₀ - 1 := by ring
      rw [hs1, hs2, hbk₀] at h18
      have hwm1 : μ + 2 * ((k₀ - 1 : ℤ) : ℂ) = -2 := by rw [hw_eq]; push_cast; ring
      have hwp1 : μ + 2 * ((k₀ + 1 : ℤ) : ℂ) = 2 := by rw [hw_eq]; push_cast; ring
      have ham1 : aCoeff τ (-2) = aCoeff τ 0 := by
        simpa using aCoeff_shift τ 0
      have hap1 : aCoeff τ 2 = aCoeff τ 0 - 2 := by
        have h := aCoeff_shift_two τ 0
        simp only [zero_add] at h
        linear_combination -h
      rw [hwm1, hwp1, ham1, hap1]
      field_simp
      linear_combination -h18
    -- Step relation on non-zero weights
    have hq_step : ∀ m : ℤ, m ≠ k₀ → m - 1 ≠ k₀ →
        (b (m - 1) + aCoeff τ (μ + 2 * ((m - 1 : ℤ) : ℂ))) / (μ + 2 * ((m - 1 : ℤ) : ℂ)) =
          (b m + aCoeff τ (μ + 2 * (m : ℂ))) / (μ + 2 * (m : ℂ)) - 1 := by
      intro m hm0 hm1
      have hne0 := hw_ne m hm0
      have hne1 := hw_ne (m - 1) hm1
      have h17 := he17 m
      field_simp [hne0, hne1]
      linear_combination h17
    let C := (b (k₀ + 1) + aCoeff τ (μ + 2 * ((k₀ + 1 : ℤ) : ℂ))) /
      (μ + 2 * ((k₀ + 1 : ℤ) : ℂ))
    have hq_pos : ∀ n : ℕ,
        (b (k₀ + 1 + (n : ℤ)) + aCoeff τ (μ + 2 * ((k₀ + 1 + (n : ℤ) : ℤ) : ℂ))) /
          (μ + 2 * ((k₀ + 1 + (n : ℤ) : ℤ) : ℂ)) = C + (n : ℂ) := by
      intro n
      induction n with
      | zero => simp [C]
      | succ n ihn =>
        have h1 : k₀ + 1 + ((n + 1 : ℕ) : ℤ) ≠ k₀ := by omega
        have h2 : k₀ + 1 + ((n + 1 : ℕ) : ℤ) - 1 ≠ k₀ := by omega
        have hstep := hq_step (k₀ + 1 + ((n + 1 : ℕ) : ℤ)) h1 h2
        have hsub : k₀ + 1 + ((n + 1 : ℕ) : ℤ) - 1 = k₀ + 1 + (n : ℤ) := by push_cast; ring
        rw [hsub, ihn] at hstep
        push_cast at hstep ⊢
        linear_combination -hstep
    have hq_neg : ∀ n : ℕ,
        (b (k₀ - 1 - (n : ℤ)) + aCoeff τ (μ + 2 * ((k₀ - 1 - (n : ℤ) : ℤ) : ℂ))) /
          (μ + 2 * ((k₀ - 1 - (n : ℤ) : ℤ) : ℂ)) = C - 2 - (n : ℂ) := by
      intro n
      induction n with
      | zero => simpa [C] using hbridge
      | succ n ihn =>
        have h1 : k₀ - 1 - (n : ℤ) ≠ k₀ := by omega
        have h2 : k₀ - 1 - (n : ℤ) - 1 ≠ k₀ := by omega
        have hstep := hq_step (k₀ - 1 - (n : ℤ)) h1 h2
        have hsub : k₀ - 1 - (n : ℤ) - 1 = k₀ - 1 - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hsub, ihn] at hstep
        push_cast at hstep ⊢
        linear_combination hstep
    have hq_all : ∀ m : ℤ, m ≠ k₀ →
        (b m + aCoeff τ (μ + 2 * (m : ℂ))) / (μ + 2 * (m : ℂ)) =
          C - 1 + ((m - k₀ : ℤ) : ℂ) := by
      intro m hm
      rcases lt_trichotomy m k₀ with hlt | rfl | hgt
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k₀ - 1 - m by omega)
        have hm_eq : m = k₀ - 1 - (n : ℤ) := by omega
        rw [hm_eq, hq_neg n]
        push_cast; ring
      · exact absurd rfl hm
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - (k₀ + 1) by omega)
        have hm_eq : m = k₀ + 1 + (n : ℤ) := by omega
        rw [hm_eq, hq_pos n]
        push_cast; ring
    have hq0 := hq_all 0 hk₀_ne.symm
    simp only [Int.cast_zero, mul_zero, add_zero, zero_sub, Int.cast_neg] at hq0
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      simp only [denseCoeffB_def, hk₀, zero_mul, mul_zero, zero_div, zero_add, zero_sub, hbk₀]
    · have hqk := hq_all k hkk₀
      have hdiff : (b k + aCoeff τ (μ + 2 * (k : ℂ))) / (μ + 2 * (k : ℂ)) -
          (b 0 + aCoeff τ μ) / μ = (k : ℂ) := by
        rw [hqk, hq0]; push_cast; ring
      have hk_ne := hw_ne k hkk₀
      simp only [denseCoeffB_def]
      field_simp [hk_ne, hμ] at hdiff ⊢
      linear_combination hdiff

/-- **Proposition 3.1**: For any $\mathrm{Y}(\mathfrak{sl}_{2})$-module $V$ whose underlying
$\mathfrak{sl}_{2}$-module is a dense module with basis $\{v_{\mu+2k}\}$ ($\mu \neq 0$)
and $H_1 \cdot v_{\mu+2k} = b_{\mu+2k} v_{\mu+2k}$, the eigenvalues $b_{\mu+2k}$ satisfy
`(e14)`. -/
theorem proposition3_1_closed_form {μ τ : ℂ} (hμ : μ ≠ 0) {B : Module.Basis ℤ ℂ V}
    (hB : IsSl2DenseBasis μ τ B) (b : ℤ → ℂ)
    (hb : ∀ k : ℤ, sl2H 1 • B k = b k • B k) (k : ℤ) :
    b k = denseCoeffB μ τ (b 0) k :=
  denseCoeffB_of_recurrences hμ b (dense_rec_e18 hB b hb) (dense_rec_e17 hB b hb) k

/-- **Proposition 3.1** (exact real interval $\mu \in (0, 2]$ specialization). -/
theorem proposition3_1_real_interval {μ τ : ℂ} {μ₀ : ℝ}
    (hμ_pos : 0 < μ₀) (_hμ_le : μ₀ ≤ 2) (hμ_eq : μ = (μ₀ : ℂ))
    {B : Module.Basis ℤ ℂ V} (hB : IsSl2DenseBasis μ τ B) (b : ℤ → ℂ)
    (hb : ∀ k : ℤ, sl2H 1 • B k = b k • B k) (k : ℤ) :
    b k = denseCoeffB μ τ (b 0) k := by
  have hμ_ne : μ ≠ 0 := by
    rw [hμ_eq]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos)
  exact proposition3_1_closed_form hμ_ne hB b hb k

end Section3Recurrences

end Papers.arxiv_2207_04432
