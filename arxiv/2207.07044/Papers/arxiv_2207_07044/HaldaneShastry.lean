module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Giuseppe Carleo, David
   Gosset, Yinchen Liu, "A rapidly mixing Markov chain from any gapped quantum many-body
   system", arXiv:2207.07044, https://arxiv.org/abs/2207.07044, DOI:
   https://doi.org/10.22331/q-2023-11-07-1173. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07044.Defs
public import Papers.arxiv_2207_07044.FreeFermion
public import Papers.arxiv_2207_07044.FreeFermionFacts
public import Papers.arxiv_2207_07044.MajoranaAndPfaffian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A & Section 3: Haldane-Shastry Non-Free-Fermion Proof

Formalizes Eq. `(example4)` and the Appendix A Lemma (`main.tex` L931–1028) of Bravyi, Carleo,
Gosset, and Liu (`arXiv:2207.07044`) unconditionally under standard Lean axioms: for every
$n = 4m \ge 4$ and every phase assignment $\theta_x \in \mathbb{R}$, the Haldane-Shastry state
$|\psi_n\rangle$ is not proportional to any free fermion state.
-/

public section

namespace Papers.arxiv_2207_07044

open scoped BigOperators Matrix

/-! ### 1. Eq. `(example4)` and Appendix A Lemma (Haldane-Shastry Not Free Fermion) -/

section HaldaneShastryNotFree

private theorem sin_sq_neg_pi_div_four :
    Real.sin (Real.pi * ((0 : ℝ) - 1) / 4) ^ 2 = 1 / 2 := by
  have h : Real.pi * ((0 : ℝ) - 1) / 4 = -(Real.pi / 4) := by ring
  rw [h, Real.sin_neg, neg_sq, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sin_sq_neg_three_pi_div_four :
    Real.sin (Real.pi * ((0 : ℝ) - 3) / 4) ^ 2 = 1 / 2 := by
  have h : Real.pi * ((0 : ℝ) - 3) / 4 = -(Real.pi - Real.pi / 4) := by ring
  rw [h, Real.sin_neg, neg_sq, Real.sin_pi_sub, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sin_sq_neg_pi_div_two :
    Real.sin (Real.pi * ((0 : ℝ) - 2) / 4) ^ 2 = 1 := by
  have h : Real.pi * ((0 : ℝ) - 2) / 4 = -(Real.pi / 2) := by ring
  rw [h, Real.sin_neg, neg_sq, Real.sin_pi_div_two]
  norm_num

/-- Explicit amplitudes of the 4-qubit Haldane-Shastry state $|\psi_4\rangle$ matching
Eq. `(example4)` (`main.tex` L931–934). -/
theorem haldaneShastryState_four_amplitudes (θ : BitString 4 → ℝ) :
    (haldaneShastryState 4 θ).ofLp ![true, true, false, false] =
      Complex.exp (Complex.I * (θ ![true, true, false, false] : ℂ)) * (1 / 2 : ℂ) ∧
    (haldaneShastryState 4 θ).ofLp ![false, false, true, true] =
      Complex.exp (Complex.I * (θ ![false, false, true, true] : ℂ)) * (1 / 2 : ℂ) ∧
    (haldaneShastryState 4 θ).ofLp ![true, false, false, true] =
      Complex.exp (Complex.I * (θ ![true, false, false, true] : ℂ)) * (1 / 2 : ℂ) ∧
    (haldaneShastryState 4 θ).ofLp ![false, true, true, false] =
      Complex.exp (Complex.I * (θ ![false, true, true, false] : ℂ)) * (1 / 2 : ℂ) ∧
    (haldaneShastryState 4 θ).ofLp ![true, false, true, false] =
      Complex.exp (Complex.I * (θ ![true, false, true, false] : ℂ)) ∧
    (haldaneShastryState 4 θ).ofLp ![false, true, false, true] =
      Complex.exp (Complex.I * (θ ![false, true, false, true] : ℂ)) ∧
    (haldaneShastryState 4 θ).ofLp ![false, false, false, false] = 0 ∧
    (haldaneShastryState 4 θ).ofLp ![true, true, true, true] = 0 := by
  have hprod_eval : ∀ (x : BitString 4),
      (∏ a : Fin 4, ∏ b ∈ Finset.univ.filter (fun b : Fin 4 ↦ a < b),
        if x a = true ∧ x b = true then
          ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (4 : ℝ)) ^ 2 : ℝ) : ℂ)
        else 1) =
      (if x 0 = true ∧ x 1 = true then (1 / 2 : ℂ) else 1) *
      (if x 0 = true ∧ x 2 = true then (1 : ℂ) else 1) *
      (if x 0 = true ∧ x 3 = true then (1 / 2 : ℂ) else 1) *
      (if x 1 = true ∧ x 2 = true then (1 / 2 : ℂ) else 1) *
      (if x 1 = true ∧ x 3 = true then (1 : ℂ) else 1) *
      (if x 2 = true ∧ x 3 = true then (1 / 2 : ℂ) else 1) := by
    intro x
    rw [Fin.prod_univ_four]
    have hf0 : (Finset.univ.filter fun b : Fin 4 ↦ (0 : Fin 4) < b) = {1, 2, 3} := by decide
    have hf1 : (Finset.univ.filter fun b : Fin 4 ↦ (1 : Fin 4) < b) = {2, 3} := by decide
    have hf2 : (Finset.univ.filter fun b : Fin 4 ↦ (2 : Fin 4) < b) = {3} := by decide
    have hf3 : (Finset.univ.filter fun b : Fin 4 ↦ (3 : Fin 4) < b) = ∅ := by decide
    rw [hf0, hf1, hf2, hf3, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty, mul_one]
    have h01 : Real.sin (Real.pi * ((0 : ℝ) - 1) / 4) ^ 2 = 1 / 2 := sin_sq_neg_pi_div_four
    have h02 : Real.sin (Real.pi * ((0 : ℝ) - 2) / 4) ^ 2 = 1 := sin_sq_neg_pi_div_two
    have h03 : Real.sin (Real.pi * ((0 : ℝ) - 3) / 4) ^ 2 = 1 / 2 := sin_sq_neg_three_pi_div_four
    have h12 : Real.sin (Real.pi * ((1 : ℝ) - 2) / 4) ^ 2 = 1 / 2 := by
      have : Real.pi * ((1 : ℝ) - 2) / 4 = Real.pi * ((0 : ℝ) - 1) / 4 := by ring
      rw [this, sin_sq_neg_pi_div_four]
    have h13 : Real.sin (Real.pi * ((1 : ℝ) - 3) / 4) ^ 2 = 1 := by
      have : Real.pi * ((1 : ℝ) - 3) / 4 = Real.pi * ((0 : ℝ) - 2) / 4 := by ring
      rw [this, sin_sq_neg_pi_div_two]
    have h23 : Real.sin (Real.pi * ((2 : ℝ) - 3) / 4) ^ 2 = 1 / 2 := by
      have : Real.pi * ((2 : ℝ) - 3) / 4 = Real.pi * ((0 : ℝ) - 1) / 4 := by ring
      rw [this, sin_sq_neg_pi_div_four]
    have h3val : (3 : Fin 4).val = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3val, Fin.isValue, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, h01, h02, h03, h12, h13, h23]
    push_cast
    ring
  have hcast4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have hweight : ∀ x : BitString 4,
      (haldaneShastryState 4 θ).ofLp x =
        if 2 * hammingWeight x = 4 then
          Complex.exp (Complex.I * (θ x : ℂ)) *
            ((if x 0 = true ∧ x 1 = true then (1 / 2 : ℂ) else 1) *
             (if x 0 = true ∧ x 2 = true then (1 : ℂ) else 1) *
             (if x 0 = true ∧ x 3 = true then (1 / 2 : ℂ) else 1) *
             (if x 1 = true ∧ x 2 = true then (1 / 2 : ℂ) else 1) *
             (if x 1 = true ∧ x 3 = true then (1 : ℂ) else 1) *
             (if x 2 = true ∧ x 3 = true then (1 / 2 : ℂ) else 1))
        else 0 := by
    intro x
    rw [haldaneShastryState_apply]
    simp only [hcast4, hprod_eval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hweight,
      show hammingWeight ![true, true, false, false] = 2 by rw [hammingWeight_eq]; decide]
    simp
  · rw [hweight,
      show hammingWeight ![false, false, true, true] = 2 by rw [hammingWeight_eq]; decide]
    simp
  · rw [hweight,
      show hammingWeight ![true, false, false, true] = 2 by rw [hammingWeight_eq]; decide]
    simp
  · rw [hweight,
      show hammingWeight ![false, true, true, false] = 2 by rw [hammingWeight_eq]; decide]
    simp
  · rw [hweight,
      show hammingWeight ![true, false, true, false] = 2 by rw [hammingWeight_eq]; decide]
    simp
  · rw [hweight,
      show hammingWeight ![false, true, false, true] = 2 by rw [hammingWeight_eq]; decide]
    simp
  · rw [hweight,
      show hammingWeight ![false, false, false, false] = 0 by rw [hammingWeight_eq]; decide]
    simp
  · rw [hweight,
      show hammingWeight ![true, true, true, true] = 4 by rw [hammingWeight_eq]; decide]
    simp

/-- Base case $n = 4$ of Appendix A Lemma (`main.tex` L990–995):
$|\psi_4\rangle$ is not proportional to any free fermion state. -/
theorem lemma_haldane_shastry_not_free_fermion_four (θ : BitString 4 → ℝ) :
    ¬ ∃ (c : ℂ) (φ : Cslib.Quantum.Qubits 4),
      IsFreeFermionState φ ∧ haldaneShastryState 4 θ = c • φ := by
  rintro ⟨c, φ, hφ, heq⟩
  obtain ⟨h1100, h0011, h1001, h0110, h1010, h0101, h0000, h1111⟩ :=
    haldaneShastryState_four_amplitudes θ
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at heq
    have h := congrFun (congrArg WithLp.ofLp heq) ![true, false, true, false]
    rw [h1010] at h
    exact Complex.exp_ne_zero _ h
  have heven_φ : ∀ x : BitString 4, hammingWeight x % 2 = 1 → φ.ofLp x = 0 := by
    intro x hx
    have h := congrFun (congrArg WithLp.ofLp heq) x
    rw [haldaneShastryState_apply] at h
    have hne4 : 2 * hammingWeight x ≠ 4 := by omega
    simp only [hne4, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc_ne
  have hnorm_φ : ‖φ‖ = 1 := (isFreeFermionState_iff.mp hφ).1
  have hq0 : freeFermionQuartic4 φ = 0 :=
    (fact_free_fermion_four_qubit hnorm_φ heven_φ).mp hφ
  have hqψ : freeFermionQuartic4 (haldaneShastryState 4 θ) = 0 := by
    rw [freeFermionQuartic4_eq] at hq0 ⊢
    have happ : ∀ x : BitString 4, (haldaneShastryState 4 θ).ofLp x = c * φ.ofLp x := fun x ↦ by
      simpa using congrFun (congrArg WithLp.ofLp heq) x
    simp_rw [happ]
    linear_combination c ^ 2 * hq0
  rw [freeFermionQuartic4_eq, h0000, h1111, h1100, h0011, h1010, h0101, h1001, h0110] at hqψ
  have hnorm_exp : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hisol :
      Complex.exp (Complex.I * (θ ![true, false, true, false] : ℂ)) *
        Complex.exp (Complex.I * (θ ![false, true, false, true] : ℂ)) =
      (Complex.exp (Complex.I * (θ ![true, true, false, false] : ℂ)) * (1 / 2 : ℂ)) *
        (Complex.exp (Complex.I * (θ ![false, false, true, true] : ℂ)) * (1 / 2 : ℂ)) +
      (Complex.exp (Complex.I * (θ ![true, false, false, true] : ℂ)) * (1 / 2 : ℂ)) *
        (Complex.exp (Complex.I * (θ ![false, true, true, false] : ℂ)) * (1 / 2 : ℂ)) := by
    linear_combination -hqψ
  have h1 : (1 : ℝ) =
      ‖Complex.exp (Complex.I * (θ ![true, false, true, false] : ℂ)) *
        Complex.exp (Complex.I * (θ ![false, true, false, true] : ℂ))‖ := by
    rw [norm_mul, hnorm_exp, hnorm_exp, mul_one]
  have hle :
      ‖(Complex.exp (Complex.I * (θ ![true, true, false, false] : ℂ)) * (1 / 2 : ℂ)) *
          (Complex.exp (Complex.I * (θ ![false, false, true, true] : ℂ)) * (1 / 2 : ℂ)) +
        (Complex.exp (Complex.I * (θ ![true, false, false, true] : ℂ)) * (1 / 2 : ℂ)) *
          (Complex.exp (Complex.I * (θ ![false, true, true, false] : ℂ)) * (1 / 2 : ℂ))‖ ≤
      (1 / 2 : ℝ) := by
    calc _ ≤ ‖(Complex.exp (Complex.I * (θ ![true, true, false, false] : ℂ)) * (1 / 2 : ℂ)) *
              (Complex.exp (Complex.I * (θ ![false, false, true, true] : ℂ)) * (1 / 2 : ℂ))‖ +
            ‖(Complex.exp (Complex.I * (θ ![true, false, false, true] : ℂ)) * (1 / 2 : ℂ)) *
              (Complex.exp (Complex.I * (θ ![false, true, true, false] : ℂ)) * (1 / 2 : ℂ))‖ :=
          norm_add_le _ _
      _ = 1 / 2 := by
          simp only [norm_mul, hnorm_exp, one_mul, norm_div, norm_one, Complex.norm_ofNat]
          norm_num
  rw [hisol] at h1
  linarith

/-- **Appendix A Lemma (`main.tex` L969–1028)**:
For every integer $n = 4m \ge 4$ and arbitrary phase angles $\theta_x \in \mathbb{R}$, the
Haldane-Shastry state $|\psi_n\rangle$ defined in Eq. `(HSeq1)` is not proportional to any free
fermion state. -/
theorem lemma_haldane_shastry_not_free_fermion {m : ℕ} (hm : 1 ≤ m)
    (θ : BitString (4 * m) → ℝ) :
    ¬ ∃ (c : ℂ) (φ : Cslib.Quantum.Qubits (4 * m)),
      IsFreeFermionState φ ∧ haldaneShastryState (4 * m) θ = c • φ := by
  rintro ⟨c, φ, hφ, heq⟩
  -- Choose $A = \{0, m, 2m, 3m\}$ (0-indexed; 1-indexed $\{1, m+1, 2m+1, 3m+1\}$).
  let emb : Fin 4 ↪o Fin (4 * m) :=
    OrderEmbedding.ofStrictMono (fun r : Fin 4 ↦ ⟨r.val * m, by nlinarith [r.isLt]⟩)
      (fun r₁ r₂ hlt ↦ by
        change r₁.val * m < r₂.val * m
        exact Nat.mul_lt_mul_of_pos_right hlt (by omega))
  -- Fix `x_B` with weight `2 * m - 2` supported strictly outside `A`: `j % m ≠ 0 ∧ j < 2 * m`.
  let x_B : BitString (4 * m) := fun j ↦ decide (j.val % m ≠ 0 ∧ j.val < 2 * m)
  have hxB_notA : ∀ r : Fin 4, x_B (emb r) = false := by
    intro r
    simp only [x_B, decide_eq_false_iff_not, not_and]
    intro hmod
    exact False.elim (hmod (Nat.mul_mod_left r.val m))
  have hmem_range_iff : ∀ j : Fin (4 * m), j ∈ Set.range emb ↔ j.val % m = 0 := by
    intro j
    constructor
    · rintro ⟨r, rfl⟩
      exact Nat.mul_mod_left r.val m
    · intro hmod
      have hlt4 : j.val / m < 4 := by
        have hlt := j.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)
      refine ⟨⟨j.val / m, hlt4⟩, ?_⟩
      ext
      dsimp [emb]
      have := Nat.div_add_mod j.val m
      rw [hmod, add_zero, mul_comm] at this
      exact this
  have hxB_weight : (Finset.univ.filter fun j : Fin (4 * m) ↦ x_B j = true).card = 2 * m - 2 := by
    have hfilt : (Finset.univ.filter fun j : Fin (4 * m) ↦ x_B j = true) =
        (Finset.univ.filter fun j : Fin (4 * m) ↦ j.val < 2 * m) \
          {⟨0, by omega⟩, ⟨m, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, x_B, decide_eq_true_eq]
      constructor
      · rintro ⟨hmod, hlt⟩
        refine ⟨hlt, ?_⟩
        rintro (rfl | rfl)
        · exact hmod (by simp)
        · exact hmod (Nat.mod_self m)
      · rintro ⟨hlt, hne⟩
        refine ⟨?_, hlt⟩
        intro hmod
        apply hne
        have hq : j.val / m < 2 := Nat.div_lt_of_lt_mul (by linarith)
        have hcases : j.val / m = 0 ∨ j.val / m = 1 :=
          (show ∀ k < 2, k = 0 ∨ k = 1 by omega) (j.val / m) hq
        have heq_val : m * (j.val / m) = j.val := by
          have := Nat.div_add_mod j.val m
          rw [hmod, add_zero] at this
          exact this
        rcases hcases with h0 | h1
        · left; ext; rw [← heq_val, h0]; simp
        · right; ext; rw [← heq_val, h1]; simp
    have hsub : ({⟨0, by omega⟩, ⟨m, by omega⟩} : Finset (Fin (4 * m))) ⊆
        Finset.univ.filter fun j : Fin (4 * m) ↦ j.val < 2 * m := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp; omega
      · simp; omega
    have hcard_lt : (Finset.univ.filter fun j : Fin (4 * m) ↦ j.val < 2 * m).card = 2 * m := by
      refine (Finset.card_bij (fun (j : Fin (4 * m)) hj ↦
          (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (2 * m))) ?_ ?_ ?_).trans
        (by rw [Finset.card_univ, Fintype.card_fin])
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ hEq; ext; exact congrArg (fun d : Fin (2 * m) ↦ d.val) hEq
      · intro d _; exact ⟨⟨d.val, by omega⟩, by simp [d.isLt], by ext; rfl⟩
    have hne0m : (⟨0, by omega⟩ : Fin (4 * m)) ≠ ⟨m, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_lt, Finset.card_pair hne0m]
  -- Positivity of every sine-squared factor for distinct indices `a ≠ b`.
  have hsin_pos : ∀ a b : Fin (4 * m), a ≠ b →
      0 < Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (4 * m : ℝ)) ^ 2 := by
    intro a b hab
    have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    have h4m_pos : (0 : ℝ) < (4 * m : ℝ) := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have harg_pos : 0 < Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (4 * m : ℝ) := by
        have hsub : (0 : ℝ) < (b.val : ℝ) - (a.val : ℝ) := by
          have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hlt
          linarith
        positivity
      have harg_lt : Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (4 * m : ℝ) < Real.pi := by
        rw [div_lt_iff₀ h4m_pos]
        have hsub : (b.val : ℝ) - (a.val : ℝ) < (4 * m : ℝ) := by
          have hb : (b.val : ℝ) < (4 * m : ℝ) := by exact_mod_cast b.isLt
          have ha : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
          linarith
        nlinarith [Real.pi_pos]
      have hpos := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      have hneg : Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (4 * m : ℝ) =
          -(Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (4 * m : ℝ)) := by ring
      rw [hneg, Real.sin_neg, neg_sq]
      exact sq_pos_of_pos hpos
    · have harg_pos : 0 < Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (4 * m : ℝ) := by
        have hsub : (0 : ℝ) < (a.val : ℝ) - (b.val : ℝ) := by
          have : (b.val : ℝ) < (a.val : ℝ) := by exact_mod_cast hgt
          linarith
        positivity
      have harg_lt : Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (4 * m : ℝ) < Real.pi := by
        rw [div_lt_iff₀ h4m_pos]
        have hsub : (a.val : ℝ) - (b.val : ℝ) < (4 * m : ℝ) := by
          have ha : (a.val : ℝ) < (4 * m : ℝ) := by exact_mod_cast a.isLt
          have hb : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
          linarith
        nlinarith [Real.pi_pos]
      exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)
  -- Factor the Haldane-Shastry double product on `embedBitString emb x_B u`
  -- (Eqs. `(ABeq1)`, `(ABeq2)`).
  let pairVal : Fin (4 * m) → Fin (4 * m) → ℝ := fun a b ↦
    Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (4 * m : ℝ)) ^ 2
  have hpairVal_symm : ∀ a b : Fin (4 * m), pairVal a b = pairVal b a := fun a b ↦ by
    dsimp [pairVal]
    have hneg : Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (4 * m : ℝ) =
        -(Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (4 * m : ℝ)) := by ring
    rw [hneg, Real.sin_neg, neg_sq]
  let C_B : ℝ :=
    ∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
      ∏ b ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ a < j ∧ j ∉ Set.range emb),
        if x_B a = true ∧ x_B b = true then pairVal a b else 1
  have hCB_pos : 0 < C_B := by
    refine Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b hb ↦ ?_
    split_ifs
    · exact hsin_pos a b (Finset.mem_filter.mp hb).2.1.ne
    · exact one_pos
  let fA : Fin 4 → ℝ := fun r ↦
    ∏ b ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
      if x_B b = true then pairVal (emb r) b else 1
  have hfA_pos : ∀ r : Fin 4, 0 < fA r := fun r ↦ by
    refine Finset.prod_pos fun b hb ↦ ?_
    split_ifs
    · have hne : emb r ≠ b := fun h ↦ (Finset.mem_filter.mp hb).2 ⟨r, h⟩
      exact hsin_pos (emb r) b hne
    · exact one_pos
  -- Diagonal rescaling `D_inv r = diag(1, (fA r)⁻¹)` recovers `C_B • haldaneShastryState 4 θ₄`.
  let D_inv : Fin 4 → Matrix Bool Bool ℂ := fun r ↦
    Matrix.diagonal fun b : Bool ↦ if b = true then ((fA r : ℂ)⁻¹) else 1
  have hD_inv_diag : ∀ r : Fin 4, IsDiagMatrix (D_inv r) := fun r ↦ by
    rw [isDiagMatrix_iff]; simp [D_inv]
  let θ₄ : BitString 4 → ℝ := fun u ↦ θ (embedBitString emb x_B u)
  have hEq_AB2 :
      (productOp D_inv).toEuclideanLin (projectQubits emb x_B (haldaneShastryState (4 * m) θ)) =
        (C_B : ℂ) • haldaneShastryState 4 θ₄ := by
    ext u
    rw [productOp_diag_mulVec hD_inv_diag, projectQubits_apply, haldaneShastryState_apply,
      PiLp.smul_apply, smul_eq_mul, haldaneShastryState_apply]
    have hw_embed : hammingWeight (embedBitString emb x_B u) = hammingWeight u + (2 * m - 2) := by
      rw [hammingWeight_eq, hammingWeight_eq, ← hxB_weight]
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin (4 * m) ↦
            j ∈ Set.range emb ∧ embedBitString emb x_B u j = true)
          (Finset.univ.filter fun j : Fin (4 * m) ↦ x_B j = true) := by
        rw [Finset.disjoint_filter]
        rintro j _ ⟨⟨r, rfl⟩, _⟩ hB
        rw [hxB_notA r] at hB; simp at hB
      have hunion : (Finset.univ.filter fun j : Fin (4 * m) ↦ embedBitString emb x_B u j = true) =
          (Finset.univ.filter fun j : Fin (4 * m) ↦
            j ∈ Set.range emb ∧ embedBitString emb x_B u j = true) ∪
          (Finset.univ.filter fun j : Fin (4 * m) ↦ x_B j = true) := by
        ext j
        by_cases hj : j ∈ Set.range emb
        · obtain ⟨r, rfl⟩ := hj
          simp [hxB_notA r]
        · simp [embedBitString_apply_not_mem emb x_B u hj]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      refine Finset.card_bij (fun j hj ↦ ((Finset.mem_filter.mp hj).2.1.choose : Fin 4)) ?_ ?_ ?_
      · intro j hj
        have hj1 := (Finset.mem_filter.mp hj).2
        have hval := embedBitString_apply_emb emb x_B u hj1.1.choose
        rw [hj1.1.choose_spec] at hval
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.symm.trans hj1.2⟩
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := (Finset.mem_filter.mp hj₁).2.1.choose_spec
        have h2 := (Finset.mem_filter.mp hj₂).2.1.choose_spec
        rw [← h1, ← h2, hEq]
      · intro r hr
        have hru : u r = true := (Finset.mem_filter.mp hr).2
        refine ⟨emb r, by simp [embedBitString_apply_emb, hru], ?_⟩
        apply emb.injective
        have hmem : emb r ∈ Set.range emb := ⟨r, rfl⟩
        exact hmem.choose_spec
    have hw_iff :
        2 * hammingWeight (embedBitString emb x_B u) = 4 * m ↔ 2 * hammingWeight u = 4 := by
      rw [hw_embed]; omega
    by_cases hu2 : 2 * hammingWeight u = 4
    · have hx2 : 2 * hammingWeight (embedBitString emb x_B u) = 4 * m := hw_iff.mpr hu2
      simp only [hu2, hx2, ↓reduceIte, θ₄]
      -- Split the double product over `a < b` in `Fin (4 * m)` into
      -- `(B, B)`, `(A, B) ∪ (B, A)`, and `(A, A)`.
      let x := embedBitString emb x_B u
      let g : Fin (4 * m) → Fin (4 * m) → ℂ := fun a b ↦
        if x a = true ∧ x b = true then ((pairVal a b : ℝ) : ℂ) else 1
      have hg_symm : ∀ a b : Fin (4 * m), g a b = g b a := fun a b ↦ by
        dsimp [g]
        rw [hpairVal_symm a b]
        by_cases ha : x a = true <;> by_cases hb : x b = true <;> simp [ha, hb]
      have hprod_split :
          (∏ a : Fin (4 * m), ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b), g a b) =
          (C_B : ℂ) *
          (∏ r : Fin 4, if u r = true then (fA r : ℂ) else 1) *
          (∏ r : Fin 4, ∏ s ∈ Finset.univ.filter (fun s : Fin 4 ↦ r < s),
            if u r = true ∧ u s = true then
              ((Real.sin (Real.pi * ((r.val : ℝ) - (s.val : ℝ)) / (4 : ℝ)) ^ 2 : ℝ) : ℂ)
            else 1) := by
        -- Partition outer `a` into `A` and `B`, and inner `b > a` into `A` and `B`.
        have houter : (∏ a : Fin (4 * m),
              ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b), g a b) =
            (∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∈ Set.range emb),
              ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b), g a b) *
            (∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
              ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b), g a b) :=
          (Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun j : Fin (4 * m) ↦ j ∈ Set.range emb) _).symm
        rw [houter]
        have hinnerA : ∀ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∈ Set.range emb),
            (∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b), g a b) =
            (∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∈ Set.range emb), g a b) *
            (∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∉ Set.range emb),
              g a b) := by
          intro a _
          rw [← Finset.prod_filter_mul_prod_filter_not
            (Finset.univ.filter fun b : Fin (4 * m) ↦ a < b)
            (fun b : Fin (4 * m) ↦ b ∈ Set.range emb)]
          simp only [Finset.filter_filter]
        have hinnerB : ∀ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
            (∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b), g a b) =
            (∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∈ Set.range emb), g a b) *
            (∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∉ Set.range emb),
              g a b) := by
          intro a _
          rw [← Finset.prod_filter_mul_prod_filter_not
            (Finset.univ.filter fun b : Fin (4 * m) ↦ a < b)
            (fun b : Fin (4 * m) ↦ b ∈ Set.range emb)]
          simp only [Finset.filter_filter]
        rw [Finset.prod_congr rfl hinnerA, Finset.prod_mul_distrib,
          Finset.prod_congr rfl hinnerB, Finset.prod_mul_distrib]
        -- Identify `(B, B)` = `C_B`.
        have hBB :
            (∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
              ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∉ Set.range emb), g a b) =
            (C_B : ℂ) := by
          dsimp [C_B]
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun a ha ↦ ?_
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun b hb ↦ ?_
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2.2
          simp only [g, x, embedBitString_apply_not_mem emb x_B u ha',
            embedBitString_apply_not_mem emb x_B u hb']
          split_ifs <;> simp
        -- Identify `(A, A)` = 4-qubit Haldane-Shastry product.
        have hAA :
            (∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∈ Set.range emb),
              ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∈ Set.range emb), g a b) =
            ∏ r : Fin 4, ∏ s ∈ Finset.univ.filter (fun s : Fin 4 ↦ r < s),
              if u r = true ∧ u s = true then
                ((Real.sin (Real.pi * ((r.val : ℝ) - (s.val : ℝ)) / (4 : ℝ)) ^ 2 : ℝ) : ℂ)
              else 1 := by
          refine Finset.prod_bij (fun a ha ↦ ((Finset.mem_filter.mp ha).2.choose : Fin 4))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ ha₁ a₂ ha₂ hEq
            rw [← (Finset.mem_filter.mp ha₁).2.choose_spec,
              ← (Finset.mem_filter.mp ha₂).2.choose_spec, hEq]
          · intro r _
            refine ⟨emb r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩, ?_⟩
            apply emb.injective
            have hmem : emb r ∈ Set.range emb := ⟨r, rfl⟩
            exact hmem.choose_spec
          · intro a ha
            let r := (Finset.mem_filter.mp ha).2.choose
            have hspec : emb r = a := (Finset.mem_filter.mp ha).2.choose_spec
            refine Finset.prod_bij (fun b hb ↦ ((Finset.mem_filter.mp hb).2.2.choose : Fin 4))
              ?_ ?_ ?_ ?_
            · intro b hb
              have hlt : a < b := (Finset.mem_filter.mp hb).2.1
              have hbspec := (Finset.mem_filter.mp hb).2.2.choose_spec
              rw [← hspec, ← hbspec] at hlt
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.lt_iff_lt.mp hlt⟩
            · intro b₁ hb₁ b₂ hb₂ hEq
              rw [← (Finset.mem_filter.mp hb₁).2.2.choose_spec,
                ← (Finset.mem_filter.mp hb₂).2.2.choose_spec, hEq]
            · intro s hs
              have hslt : r < s := (Finset.mem_filter.mp hs).2
              refine ⟨emb s, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hspec ▸ emb.lt_iff_lt.mpr hslt, ⟨s, rfl⟩⟩, ?_⟩
              apply emb.injective
              have hmem : emb s ∈ Set.range emb := ⟨s, rfl⟩
              exact hmem.choose_spec
            · intro b hb
              have hspec' : emb (Finset.mem_filter.mp ha).2.choose = a := hspec
              have hbspec : emb (Finset.mem_filter.mp hb).2.2.choose = b :=
                (Finset.mem_filter.mp hb).2.2.choose_spec
              generalize hr : (Finset.mem_filter.mp ha).2.choose = r' at hspec'
              generalize hs : (Finset.mem_filter.mp hb).2.2.choose = s' at hbspec
              subst hspec'; subst hbspec
              have hval_emb : ∀ t : Fin 4, (emb t).val = t.val * m := fun _ ↦ rfl
              simp only [g, x, pairVal, embedBitString_apply_emb, hval_emb]
              have hrat :
                  Real.pi * (((r'.val * m : ℕ) : ℝ) - ((s'.val * m : ℕ) : ℝ)) /
                      (4 * (m : ℝ)) =
                  Real.pi * ((r'.val : ℝ) - (s'.val : ℝ)) / (4 : ℝ) := by
                push_cast
                have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                field_simp [hm_ne]
              rw [hrat]
        -- Combine `(A, B)` and `(B, A)` into `∏ r : Fin 4, if u r = true then fA r else 1`.
        have hAB_BA :
            (∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∈ Set.range emb),
              ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∉ Set.range emb), g a b) *
            (∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
              ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∈ Set.range emb), g a b) =
            ∏ r : Fin 4, if u r = true then (fA r : ℂ) else 1 := by
          -- Rewrite the `(B, A)` double product by swapping to outer `A` and inner `B < a`.
          have hBA_swap :
              (∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
                ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∈ Set.range emb), g a b) =
              ∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∈ Set.range emb),
                ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ b < a ∧ b ∉ Set.range emb),
                  g a b := by
            have h1 : ∀ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
                (∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∈ Set.range emb),
                  g a b) =
                ∏ b ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∈ Set.range emb),
                  if a < b then g b a else 1 := by
              intro a _
              conv_rhs => rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
              have hf : (Finset.univ.filter fun j : Fin (4 * m) ↦ j ∈ Set.range emb).filter
                  (fun b ↦ a < b) =
                  Finset.univ.filter fun b : Fin (4 * m) ↦ a < b ∧ b ∈ Set.range emb := by
                ext b; simp [and_comm]
              rw [hf]
              exact Finset.prod_congr rfl fun b _ ↦ hg_symm a b
            have h2 : ∀ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∈ Set.range emb),
                (∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ b < a ∧ b ∉ Set.range emb),
                  g a b) =
                ∏ b ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
                  if b < a then g a b else 1 := by
              intro a _
              conv_rhs => rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
              have hf : (Finset.univ.filter fun j : Fin (4 * m) ↦ j ∉ Set.range emb).filter
                  (fun b ↦ b < a) =
                  Finset.univ.filter fun b : Fin (4 * m) ↦ b < a ∧ b ∉ Set.range emb := by
                ext b; simp [and_comm]
              rw [hf]
            rw [Finset.prod_congr rfl h1, Finset.prod_comm, Finset.prod_congr rfl h2]
          rw [hBA_swap, ← Finset.prod_mul_distrib]
          refine Finset.prod_bij (fun a ha ↦ ((Finset.mem_filter.mp ha).2.choose : Fin 4))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ ha₁ a₂ ha₂ hEq
            rw [← (Finset.mem_filter.mp ha₁).2.choose_spec,
              ← (Finset.mem_filter.mp ha₂).2.choose_spec, hEq]
          · intro r _
            refine ⟨emb r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩, ?_⟩
            apply emb.injective
            have hmem : emb r ∈ Set.range emb := ⟨r, rfl⟩
            exact hmem.choose_spec
          · intro a ha
            have hdisj : Disjoint
                (Finset.univ.filter fun b : Fin (4 * m) ↦ a < b ∧ b ∉ Set.range emb)
                (Finset.univ.filter fun b : Fin (4 * m) ↦ b < a ∧ b ∉ Set.range emb) := by
              rw [Finset.disjoint_filter]; intro b _ h1 h2; exact (lt_trans h1.1 h2.1).false
            have hunion :
                (Finset.univ.filter fun b : Fin (4 * m) ↦ a < b ∧ b ∉ Set.range emb) ∪
                (Finset.univ.filter fun b : Fin (4 * m) ↦ b < a ∧ b ∉ Set.range emb) =
                Finset.univ.filter fun b : Fin (4 * m) ↦ b ∉ Set.range emb := by
              ext b
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
              · intro hb
                have hne : a ≠ b := fun h ↦ hb (h ▸ (Finset.mem_filter.mp ha).2)
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact Or.inl ⟨hlt, hb⟩
                · exact Or.inr ⟨hgt, hb⟩
            rw [← Finset.prod_union hdisj, hunion]
            have hspec : emb (Finset.mem_filter.mp ha).2.choose = a :=
              (Finset.mem_filter.mp ha).2.choose_spec
            generalize hr : (Finset.mem_filter.mp ha).2.choose = r at hspec
            subst hspec
            dsimp [fA]
            by_cases hur : u r = true
            · simp only [hur, ↓reduceIte, Complex.ofReal_prod]
              refine Finset.prod_congr rfl fun b hb ↦ ?_
              have hbnot := (Finset.mem_filter.mp hb).2
              simp only [g, x, embedBitString_apply_emb,
                embedBitString_apply_not_mem emb x_B u hbnot, hur, true_and]
              split_ifs <;> simp
            · rw [ite_eq_right hur]
              refine Finset.prod_eq_one fun b _ ↦ ?_
              simp [g, x, embedBitString_apply_emb, hur]
        rw [hAA, hBB]
        calc _ = (C_B : ℂ) * ((∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∈ Set.range emb),
                    ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∉ Set.range emb),
                      g a b) *
                  (∏ a ∈ Finset.univ.filter (fun j : Fin (4 * m) ↦ j ∉ Set.range emb),
                    ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b ∧ b ∈ Set.range emb),
                      g a b)) *
                  (∏ r : Fin 4, ∏ s ∈ Finset.univ.filter (fun s : Fin 4 ↦ r < s),
                    if u r = true ∧ u s = true then
                      ((Real.sin (Real.pi * ((r.val : ℝ) - (s.val : ℝ)) / (4 : ℝ)) ^ 2 : ℝ) : ℂ)
                    else 1) := by ring
          _ = _ := by rw [hAB_BA]
      have hD_cancel :
          (∏ r : Fin 4, D_inv r (u r) (u r)) *
            (∏ r : Fin 4, if u r = true then (fA r : ℂ) else 1) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        dsimp [D_inv]
        by_cases hur : u r = true
        · simp only [hur, ↓reduceIte, Matrix.diagonal_apply_eq]
          exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hfA_pos r).ne')
        · simp [hur]
      have hcast4m : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; rfl
      have hcast4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      simp only [hcast4m, hcast4]
      change (∏ r : Fin 4, D_inv r (u r) (u r)) *
          (Complex.exp (Complex.I * (θ x : ℂ)) *
            ∏ a : Fin (4 * m), ∏ b ∈ Finset.univ.filter (fun b : Fin (4 * m) ↦ a < b), g a b) =
        (C_B : ℂ) * (Complex.exp (Complex.I * (θ x : ℂ)) *
          ∏ r : Fin 4, ∏ s ∈ Finset.univ.filter (fun s : Fin 4 ↦ r < s),
            if u r = true ∧ u s = true then
              ((Real.sin (Real.pi * ((r.val : ℝ) - (s.val : ℝ)) / (4 : ℝ)) ^ 2 : ℝ) : ℂ)
            else 1)
      rw [hprod_split]
      calc (∏ r : Fin 4, D_inv r (u r) (u r)) *
            (Complex.exp (Complex.I * (θ x : ℂ)) *
              ((C_B : ℂ) * (∏ r : Fin 4, if u r = true then (fA r : ℂ) else 1) *
                ∏ r : Fin 4, ∏ s ∈ Finset.univ.filter (fun s : Fin 4 ↦ r < s),
                  if u r = true ∧ u s = true then
                    ((Real.sin (Real.pi * ((r.val : ℝ) - (s.val : ℝ)) / (4 : ℝ)) ^ 2 : ℝ) : ℂ)
                  else 1))
          = ((∏ r : Fin 4, D_inv r (u r) (u r)) *
              (∏ r : Fin 4, if u r = true then (fA r : ℂ) else 1)) *
            ((C_B : ℂ) * (Complex.exp (Complex.I * (θ x : ℂ)) *
              ∏ r : Fin 4, ∏ s ∈ Finset.univ.filter (fun s : Fin 4 ↦ r < s),
                if u r = true ∧ u s = true then
                  ((Real.sin (Real.pi * ((r.val : ℝ) - (s.val : ℝ)) / (4 : ℝ)) ^ 2 : ℝ) : ℂ)
                else 1)) := by ring
        _ = _ := by rw [hD_cancel, one_mul]
    · have hxne : 2 * hammingWeight (embedBitString emb x_B u) ≠ 4 * m := mt hw_iff.mp hu2
      simp [hu2, hxne]
  -- Now deduce that `haldaneShastryState 4 θ₄` is proportional to a 4-qubit free fermion state.
  have hproj_psi_ne : projectQubits emb x_B (haldaneShastryState (4 * m) θ) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hEq_AB2
    have hval := congrFun (congrArg WithLp.ofLp hEq_AB2) ![true, false, true, false]
    rw [PiLp.smul_apply, smul_eq_mul, (haldaneShastryState_four_amplitudes θ₄).2.2.2.2.1] at hval
    have hne : (C_B : ℂ) * Complex.exp (Complex.I * (θ₄ ![true, false, true, false] : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hCB_pos.ne') (Complex.exp_ne_zero _)
    exact hne hval.symm
  have hproj_eq : projectQubits emb x_B (haldaneShastryState (4 * m) θ) =
      c • projectQubits emb x_B φ := by
    ext u
    simp only [projectQubits_apply, PiLp.smul_apply, smul_eq_mul]
    exact congrFun (congrArg WithLp.ofLp heq) (embedBitString emb x_B u)
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hproj_eq; exact hproj_psi_ne hproj_eq
  have hproj_φ_ne : projectQubits emb x_B φ ≠ 0 := by
    intro h0; rw [h0, smul_zero] at hproj_eq; exact hproj_psi_ne hproj_eq
  obtain ⟨c₁, η, hη, hproj_η⟩ := isFreeFermionState_project_subset emb x_B hφ hproj_φ_ne
  obtain ⟨c₂, η', hη', hdiag_η'⟩ := fact_free_fermion_diag_closed hη hD_inv_diag
  have hCB_ne : (C_B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCB_pos.ne'
  have hpsi4_prop : haldaneShastryState 4 θ₄ = ((C_B : ℂ)⁻¹ * c * c₁ * c₂) • η' := by
    have h1 : (C_B : ℂ) • haldaneShastryState 4 θ₄ = (c * c₁ * c₂) • η' := by
      rw [← hEq_AB2, hproj_eq, hproj_η, map_smul, map_smul, hdiag_η', smul_smul, smul_smul]
    calc haldaneShastryState 4 θ₄
        = ((C_B : ℂ)⁻¹ * (C_B : ℂ)) • haldaneShastryState 4 θ₄ := by
          rw [inv_mul_cancel₀ hCB_ne, one_smul]
      _ = (C_B : ℂ)⁻¹ • ((C_B : ℂ) • haldaneShastryState 4 θ₄) := mul_smul _ _ _
      _ = (C_B : ℂ)⁻¹ • ((c * c₁ * c₂) • η') := by rw [h1]
      _ = ((C_B : ℂ)⁻¹ * c * c₁ * c₂) • η' := by rw [smul_smul]; congr 1; ring
  exact lemma_haldane_shastry_not_free_fermion_four θ₄ ⟨_, η', hη', hpsi4_prop⟩

end HaldaneShastryNotFree

end Papers.arxiv_2207_07044
