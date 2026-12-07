module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v3,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.DisjointNoise

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# `(3, 1, 1)` Exact Formula and Global 4-Variable Monotonicity

Formalizes the Walsh–Hadamard analysis of `(greedySchedule circuit311).toNoisyOps`, yielding its
exact closed-form independent-input and uniform-input output error rates
(`pOutIndep_circuit311_exact`, `pOut_circuit311_exact`), global monotonicity on
`[0, 1/2]³ × [0, 1]³` and `[0, 1/2] × [0, 1]³` (`pOutIndep_circuit311_monotone`,
`pOut_circuit311_monotone`), and the concrete introduction and threshold benchmarks
(`pOut_circuit311_intro_benchmarks`).

## Main declarations

- `Papers.«arxiv-2209.05391».pOutIndep_circuit311_exact`
- `Papers.«arxiv-2209.05391».pOut_circuit311_exact`
- `Papers.«arxiv-2209.05391».pOutIndep_circuit311_monotone`
- `Papers.«arxiv-2209.05391».pOut_circuit311_monotone`
- `Papers.«arxiv-2209.05391».pOut_circuit311_intro_benchmarks`

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 1 (`line 167`): `(3, 1, 1)` improvement benchmarks at `p₀ = 0.02` and `p₀ = 0.01`.
  - Section 4.1 (`line 825`): `(3, 1, 1)` lower/upper threshold regime on `[0, 1/2] × [0, 1]³`.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Walsh–Hadamard analysis of `circuit311` -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ a : ZMod 2, f a = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma zmod2_sgn_mul (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h1]

private noncomputable def sgn3 (m x : Fin 3 → ZMod 2) : ℝ :=
  if m 0 * x 0 + m 1 * x 1 + m 2 * x 2 = 0 then 1 else -1

private lemma sgn3_comm (m x : Fin 3 → ZMod 2) : sgn3 m x = sgn3 x m := by
  simp only [sgn3, mul_comm]

private lemma sgn3_add (m x v : Fin 3 → ZMod 2) :
    sgn3 m (x + v) = sgn3 m x * sgn3 m v := by
  have h : m 0 * (x + v) 0 + m 1 * (x + v) 1 + m 2 * (x + v) 2 =
      (m 0 * x 0 + m 1 * x 1 + m 2 * x 2) + (m 0 * v 0 + m 1 * v 1 + m 2 * v 2) := by
    simp only [Pi.add_apply]; ring
  simp only [sgn3, h, zmod2_sgn_mul]

private lemma sgn3_single (m : Fin 3 → ZMod 2) (q : Fin 3) :
    sgn3 m (Pi.single q 1) = if m q = 0 then (1 : ℝ) else -1 := by
  fin_cases q <;> simp [sgn3]

private noncomputable def walsh3 (m : Fin 3 → ZMod 2) (μ : (Fin 3 → ZMod 2) → ℝ) : ℝ :=
  ∑ x : Fin 3 → ZMod 2, (if m 0 * x 0 + m 1 * x 1 + m 2 * x 2 = 0 then (1 : ℝ) else -1) * μ x

private lemma walsh3_eq_sum_sgn3 (m : Fin 3 → ZMod 2) (μ : (Fin 3 → ZMod 2) → ℝ) :
    walsh3 m μ = ∑ x : Fin 3 → ZMod 2, sgn3 m x * μ x := rfl

private lemma walsh3_indepDist (m : Fin 3 → ZMod 2) (ps : Fin 3 → ℝ) :
    walsh3 m (indepDist ps) = ∏ i : Fin 3, if m i = 0 then 1 else 1 - 2 * ps i := by
  dsimp [walsh3]
  have hprod : ∀ x : Fin 3 → ZMod 2,
      (if m 0 * x 0 + m 1 * x 1 + m 2 * x 2 = 0 then (1 : ℝ) else -1) * indepDist ps x =
        ∏ i : Fin 3, (if m i * x i = 0 then (1 : ℝ) else -1) *
          (if x i = 0 then 1 - ps i else ps i) := fun x ↦ by
    rw [indepDist_apply, Fin.prod_univ_three, Fin.prod_univ_three, zmod2_sgn_mul, zmod2_sgn_mul]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i (b : ZMod 2) ↦
    (if m i * b = 0 then (1 : ℝ) else -1) * (if b = 0 then 1 - ps i else ps i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sum_zmod2]
  rcases zmod2_cases (m i) with hm | hm
  · simp [hm]
  · simp [hm]; ring

private lemma walsh3_indepDist_vec (a b c : ZMod 2) (ps : Fin 3 → ℝ) :
    walsh3 ![a, b, c] (indepDist ps) =
      (if a = 0 then (1 : ℝ) else 1 - 2 * ps 0) *
        (if b = 0 then (1 : ℝ) else 1 - 2 * ps 1) *
        (if c = 0 then (1 : ℝ) else 1 - 2 * ps 2) := by
  rw [walsh3_indepDist, Fin.prod_univ_three]; rfl

private lemma walsh3_depolarize (Q : Finset (Fin 3)) (m : Fin 3 → ZMod 2)
    (μ : (Fin 3 → ZMod 2) → ℝ) :
    ∑ x : Fin 3 → ZMod 2, sgn3 m x * ∑ v ∈ suppSub Q, μ (x + v) =
      (∑ v ∈ suppSub Q, sgn3 m v) * walsh3 m μ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [walsh3_eq_sum_sgn3, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight v) (fun y ↦ sgn3 m v * (sgn3 m y * μ y))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hv : sgn3 m v * sgn3 m v = 1 := by
    dsimp [sgn3]; split_ifs <;> norm_num
  dsimp only [Equiv.coe_addRight]
  calc sgn3 m x * μ (x + v)
      = (sgn3 m v * sgn3 m v) * (sgn3 m x * μ (x + v)) := by rw [hv, one_mul]
    _ = sgn3 m v * ((sgn3 m x * sgn3 m v) * μ (x + v)) := by ring
    _ = sgn3 m v * (sgn3 m (x + v) * μ (x + v)) := by rw [sgn3_add]

private lemma walsh3_idle (q : Fin 3) (m : Fin 3 → ZMod 2) (pI pC pT : ℝ)
    (μ : (Fin 3 → ZMod 2) → ℝ) :
    walsh3 m (noisyOpStep (.idle q) pI pC pT μ) =
      (if m q = 0 then 1 else 1 - pI) * walsh3 m μ := by
  rw [walsh3_eq_sum_sgn3]
  have h1 : (1 : Equiv.Perm (Fin 3 → ZMod 2)).symm = 1 := rfl
  have hstep : ∀ x : Fin 3 → ZMod 2,
      noisyOpStep (.idle q) pI pC pT μ x =
        (1 - pI / 2) * μ x + (pI / 2) * μ (x + Pi.single q 1) := fun x ↦ by
    rw [noisyOpStep_apply, depolarizeStep_apply, NoisyOp.support_idle, NoisyOp.errorProb_idle,
      NoisyOp.perm_idle, h1, Equiv.Perm.one_apply, Finset.card_singleton, pow_one,
      sum_suppSub_singleton, add_zero]
    ring
  simp_rw [hstep, mul_add, Finset.sum_add_distrib, mul_left_comm (sgn3 m _), ← Finset.mul_sum]
  have hswap : ∑ x : Fin 3 → ZMod 2, sgn3 m x * μ (x + Pi.single q 1) =
      (if m q = 0 then (1 : ℝ) else -1) * walsh3 m μ := by
    have hq := walsh3_depolarize {q} m μ
    have h0 : sgn3 m 0 = 1 := by simp [sgn3]
    simp_rw [sum_suppSub_singleton] at hq
    rw [sgn3_single, h0] at hq
    have hsum : ∑ x : Fin 3 → ZMod 2, sgn3 m x * (μ (x + 0) + μ (x + Pi.single q 1)) =
        walsh3 m μ + ∑ x : Fin 3 → ZMod 2, sgn3 m x * μ (x + Pi.single q 1) := by
      simp only [add_zero, mul_add, Finset.sum_add_distrib]; rfl
    linarith
  rw [hswap]
  change (1 - pI / 2) * walsh3 m μ + pI / 2 * ((if m q = 0 then (1 : ℝ) else -1) * walsh3 m μ) =
    (if m q = 0 then 1 else 1 - pI) * walsh3 m μ
  rcases zmod2_cases (m q) with h | h <;> simp [h] <;> ring

private lemma walsh3_cnot (c t : Fin 3) (h : c ≠ t) (m : Fin 3 → ZMod 2)
    (pI pC pT : ℝ) (μ : (Fin 3 → ZMod 2) → ℝ) :
    walsh3 m (noisyOpStep (.gate (.cnot c t h)) pI pC pT μ) =
      (1 - pC) * walsh3 (Function.update m c (m c + m t)) μ +
        (if m c = 0 ∧ m t = 0 then pC else 0) * walsh3 m μ := by
  rw [walsh3_eq_sum_sgn3]
  have hstep : ∀ x : Fin 3 → ZMod 2,
      noisyOpStep (.gate (.cnot c t h)) pI pC pT μ x =
        (1 - pC) * μ (gatePerm (.cnot c t h) x) +
          (pC / 4) * ∑ v ∈ suppSub ({c, t} : Finset (Fin 3)), μ (x + v) := fun x ↦ by
    rw [noisyOpStep_apply, depolarizeStep_apply, NoisyOp.support_gate, NoisyOp.errorProb_cnot,
      NoisyOp.perm_gate, ← Equiv.Perm.inv_def, gatePerm_inv, Gate.support_cnot,
      Finset.card_pair h]
    norm_num
  simp_rw [hstep, mul_add, Finset.sum_add_distrib, mul_left_comm (sgn3 m _), ← Finset.mul_sum]
  have hperm : ∑ x : Fin 3 → ZMod 2, sgn3 m x * μ (gatePerm (.cnot c t h) x) =
      walsh3 (Function.update m c (m c + m t)) μ := by
    have hinv : ∀ y, gatePerm (.cnot c t h) (gatePerm (.cnot c t h) y) = y := fun y ↦
      congrFun (congrArg DFunLike.coe (gatePerm_mul_self (Gate.cnot c t h))) y
    have hrew : ∑ x : Fin 3 → ZMod 2, sgn3 m x * μ (gatePerm (.cnot c t h) x) =
        ∑ x : Fin 3 → ZMod 2,
          sgn3 m (gatePerm (.cnot c t h) (gatePerm (.cnot c t h) x)) *
            μ (gatePerm (.cnot c t h) x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hinv x]
    rw [hrew, Equiv.sum_comp (gatePerm (.cnot c t h))
      (fun y ↦ sgn3 m (gatePerm (.cnot c t h) y) * μ y), walsh3_eq_sum_sgn3]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hdot : sgn3 m (gatePerm (.cnot c t h) y) =
        sgn3 (Function.update m c (m c + m t)) y := by
      simp only [sgn3]
      congr 1
      have hs : (Function.update m c (m c + m t)) 0 * y 0 +
            (Function.update m c (m c + m t)) 1 * y 1 +
            (Function.update m c (m c + m t)) 2 * y 2 =
          ∑ i : Fin 3, Function.update m c (m c + m t) i * y i := by
        rw [Fin.sum_univ_three]
      have hl : m 0 * gatePerm (.cnot c t h) y 0 +
            m 1 * gatePerm (.cnot c t h) y 1 +
            m 2 * gatePerm (.cnot c t h) y 2 =
          ∑ i : Fin 3, m i * gatePerm (.cnot c t h) y i := by
        rw [Fin.sum_univ_three]
      rw [hs, hl]
      have ht_sum : ∑ i : Fin 3, m i * gatePerm (.cnot c t h) y i =
          (∑ i : Fin 3, m i * y i) + m t * y c := by
        have hperm_i : ∀ i : Fin 3, m i * gatePerm (.cnot c t h) y i =
            m i * y i + if i = t then m t * y c else 0 := fun i ↦ by
          by_cases hit : i = t
          · subst hit; simp [gatePerm_cnot_apply_target, mul_add]
          · simp [gatePerm_apply_of_ne_target (Gate.cnot c t h) y hit, hit]
        simp_rw [hperm_i, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [ite_true]
      have hupd_sum : ∑ i : Fin 3, Function.update m c (m c + m t) i * y i =
          (∑ i : Fin 3, m i * y i) + m t * y c := by
        have hupd_i : ∀ i : Fin 3, Function.update m c (m c + m t) i * y i =
            m i * y i + if i = c then m t * y c else 0 := fun i ↦ by
          by_cases hic : i = c
          · subst hic; simp [Function.update_self]; ring
          · simp [hic]
        simp_rw [hupd_i, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [ite_true]
      rw [ht_sum, hupd_sum]
    rw [hdot]
  have hdep := walsh3_depolarize {c, t} m μ
  have hsum : ∑ v ∈ suppSub ({c, t} : Finset (Fin 3)), sgn3 m v =
      if m c = 0 ∧ m t = 0 then (4 : ℝ) else 0 := by
    rw [sum_suppSub_pair h, sgn3_add, sgn3_single, sgn3_single]
    have h0 : sgn3 m 0 = 1 := by simp [sgn3]
    rw [h0]
    rcases zmod2_cases (m c) with hc | hc
    · rcases zmod2_cases (m t) with ht | ht
      · simp [hc, ht]; norm_num
      · simp [hc, ht]
    · rcases zmod2_cases (m t) with ht | ht
      · simp [hc, ht]
      · simp [hc, ht]
  rw [hperm, hdep, hsum]
  by_cases hct : m c = 0 ∧ m t = 0
  · simp [hct]; ring
  · simp [hct]

private lemma walsh3_toffoli (c₁ c₂ t : Fin 3) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (m : Fin 3 → ZMod 2) (pI pC pT : ℝ) (μ : (Fin 3 → ZMod 2) → ℝ) :
    walsh3 m (noisyOpStep (.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂)) pI pC pT μ) =
      (1 - pT) * (if m t = 0 then walsh3 m μ else
        (walsh3 m μ + walsh3 (m + Pi.single c₁ 1) μ + walsh3 (m + Pi.single c₂ 1) μ -
          walsh3 (m + Pi.single c₁ 1 + Pi.single c₂ 1) μ) / 2) +
        (if m c₁ = 0 ∧ m c₂ = 0 ∧ m t = 0 then pT else 0) * walsh3 m μ := by
  rw [walsh3_eq_sum_sgn3]
  have hcard : ({c₁, c₂, t} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h₂]
    simp [h₁₂, h₁]
  have hstep : ∀ x : Fin 3 → ZMod 2,
      noisyOpStep (.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂)) pI pC pT μ x =
        (1 - pT) * μ (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x) +
          (pT / 8) * ∑ v ∈ suppSub ({c₁, c₂, t} : Finset (Fin 3)), μ (x + v) := fun x ↦ by
    rw [noisyOpStep_apply, depolarizeStep_apply, NoisyOp.support_gate, NoisyOp.errorProb_toffoli,
      NoisyOp.perm_gate, ← Equiv.Perm.inv_def, gatePerm_inv, Gate.support_toffoli, hcard]
    norm_num
  simp_rw [hstep, mul_add, Finset.sum_add_distrib, mul_left_comm (sgn3 m _), ← Finset.mul_sum]
  have hperm : ∑ x : Fin 3 → ZMod 2, sgn3 m x * μ (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x) =
      if m t = 0 then walsh3 m μ else
        (walsh3 m μ + walsh3 (m + Pi.single c₁ 1) μ + walsh3 (m + Pi.single c₂ 1) μ -
          walsh3 (m + Pi.single c₁ 1 + Pi.single c₂ 1) μ) / 2 := by
    have hinv : ∀ y, gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂)
        (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y) = y := fun y ↦
      congrFun (congrArg DFunLike.coe (gatePerm_mul_self (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂))) y
    have hrew0 : ∑ x : Fin 3 → ZMod 2, sgn3 m x * μ (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x) =
        ∑ y : Fin 3 → ZMod 2, sgn3 m (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y) * μ y := by
      rw [← Equiv.sum_comp (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂))
        (fun y ↦ sgn3 m (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y) * μ y)]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hinv x]
    rw [hrew0]
    have hdot : ∀ y, m 0 * gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y 0 +
          m 1 * gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y 1 +
          m 2 * gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y 2 =
        (m 0 * y 0 + m 1 * y 1 + m 2 * y 2) + m t * (y c₁ * y c₂) := fun y ↦ by
      have hl : m 0 * gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y 0 +
            m 1 * gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y 1 +
            m 2 * gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y 2 =
          ∑ i : Fin 3, m i * gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y i := by
        rw [Fin.sum_univ_three]
      have hr : m 0 * y 0 + m 1 * y 1 + m 2 * y 2 = ∑ i : Fin 3, m i * y i := by
        rw [Fin.sum_univ_three]
      rw [hl, hr]
      have hterm : ∀ i : Fin 3, m i * gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y i =
          m i * y i + if i = t then m t * (y c₁ * y c₂) else 0 := fun i ↦ by
        by_cases hit : i = t
        · subst hit; simp [gatePerm_toffoli_apply_target, mul_add]
        · simp [gatePerm_apply_of_ne_target (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂) y hit, hit]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [ite_true]
    rcases zmod2_cases (m t) with hmt | hmt
    · simp only [hmt, ite_true, walsh3_eq_sum_sgn3]
      exact Finset.sum_congr rfl fun y _ ↦ by simp only [sgn3, hdot y, hmt, zero_mul, add_zero]
    · have hne : m t ≠ 0 := by simp [hmt]
      simp only [hne, ite_false, walsh3_eq_sum_sgn3]
      have hsplit : ∀ y : Fin 3 → ZMod 2,
          sgn3 m (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y) =
            (sgn3 m y + sgn3 (m + Pi.single c₁ 1) y + sgn3 (m + Pi.single c₂ 1) y -
              sgn3 (m + Pi.single c₁ 1 + Pi.single c₂ 1) y) / 2 := fun y ↦ by
        have hs : sgn3 m (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y) =
            sgn3 m y * (if y c₁ * y c₂ = 0 then (1 : ℝ) else -1) := by
          simp only [sgn3, hdot y, hmt, one_mul, zmod2_sgn_mul]
        have hbool : (if y c₁ * y c₂ = 0 then (1 : ℝ) else -1) =
            (1 + (if y c₁ = 0 then (1 : ℝ) else -1) + (if y c₂ = 0 then (1 : ℝ) else -1) -
              (if y c₁ + y c₂ = 0 then (1 : ℝ) else -1)) / 2 := by
          have hz2 : (1 + 1 : ZMod 2) = 0 := by decide
          rcases zmod2_cases (y c₁) with ha | ha <;>
            rcases zmod2_cases (y c₂) with hb | hb <;>
            simp [ha, hb, hz2]
          norm_num
        have he1 : sgn3 (m + Pi.single c₁ 1) y = sgn3 m y * (if y c₁ = 0 then (1 : ℝ) else -1) := by
          rw [sgn3_comm, sgn3_add, sgn3_comm, sgn3_single, sgn3_comm]
        have he2 : sgn3 (m + Pi.single c₂ 1) y = sgn3 m y * (if y c₂ = 0 then (1 : ℝ) else -1) := by
          rw [sgn3_comm, sgn3_add, sgn3_comm, sgn3_single, sgn3_comm]
        have he12 : sgn3 (m + Pi.single c₁ 1 + Pi.single c₂ 1) y =
            sgn3 m y * (if y c₁ + y c₂ = 0 then (1 : ℝ) else -1) := by
          rw [sgn3_comm, sgn3_add, sgn3_add, sgn3_comm, sgn3_single, sgn3_single, zmod2_sgn_mul]
          ring
        rw [hs, hbool, he1, he2, he12]; ring
      have hrew : ∑ y : Fin 3 → ZMod 2,
          sgn3 m (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) y) * μ y =
          ∑ y : Fin 3 → ZMod 2,
            ((sgn3 m y * μ y + sgn3 (m + Pi.single c₁ 1) y * μ y +
              sgn3 (m + Pi.single c₂ 1) y * μ y) -
              sgn3 (m + Pi.single c₁ 1 + Pi.single c₂ 1) y * μ y) / 2 :=
        Finset.sum_congr rfl fun y _ ↦ by rw [hsplit y]; ring
      rw [hrew, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
  have hdep := walsh3_depolarize {c₁, c₂, t} m μ
  have hsum : ∑ v ∈ suppSub ({c₁, c₂, t} : Finset (Fin 3)), sgn3 m v =
      if m c₁ = 0 ∧ m c₂ = 0 ∧ m t = 0 then (8 : ℝ) else 0 := by
    rw [sum_suppSub_triple h₁₂ h₁ h₂]; simp_rw [sgn3_add, sgn3_single]
    rw [show sgn3 m 0 = 1 by simp [sgn3]]
    rcases zmod2_cases (m c₁) with h1' | h1' <;> rcases zmod2_cases (m c₂) with h2' | h2' <;>
      rcases zmod2_cases (m t) with h3' | h3' <;> simp [h1', h2', h3']
    norm_num
  rw [hperm, hdep, hsum]
  by_cases hct : m c₁ = 0 ∧ m c₂ = 0 ∧ m t = 0
  · simp [hct]; ring
  · simp [hct]

private lemma greedySchedule_circuit311_rounds :
    (greedySchedule circuit311).rounds =
      [ [Gate.cnot 0 1 (by decide)],
        [Gate.cnot 0 2 (by decide)],
        [Gate.toffoli 1 2 0 (by decide) (by decide) (by decide)] ] := rfl

private lemma toNoisyOps_circuit311_eq :
    (greedySchedule circuit311).toNoisyOps =
      [ .gate (.cnot 0 1 (by decide)), .idle 2,
        .gate (.cnot 0 2 (by decide)), .idle 1,
        .gate (.toffoli 1 2 0 (by decide) (by decide) (by decide)) ] := by
  rw [ParallelSchedule.toNoisyOps_def, greedySchedule_circuit311_rounds]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    roundToNoisyOps_def]
  rw [show (Finset.univ.filter fun q : Fin 3 ↦ q ∉ ([Gate.cnot (0 : Fin 3) 1 (by decide)].foldr
      (fun g s ↦ g.support ∪ s) ∅)) = {2} by decide,
    show (Finset.univ.filter fun q : Fin 3 ↦ q ∉ ([Gate.cnot (0 : Fin 3) 2 (by decide)].foldr
      (fun g s ↦ g.support ∪ s) ∅)) = {1} by decide,
    show (Finset.univ.filter fun q : Fin 3 ↦ q ∉ ([Gate.toffoli (1 : Fin 3) 2 0 (by decide)
      (by decide) (by decide)].foldr (fun g s ↦ g.support ∪ s) ∅)) = ∅ by decide]
  simp

private lemma pOutIndep_zero_eq_walsh3 (ops : List (NoisyOp (Fin 3)))
    (ps : Fin 3 → ℝ) (pI pC pT : ℝ) :
    pOutIndep {0} ops ps pI pC pT =
      (1 - walsh3 ![1, 0, 0] (evalNoisyOps ops pI pC pT (indepDist ps))) / 2 := by
  rw [pOutIndep_def, Finset.card_singleton, Nat.cast_one, div_one, walsh3_eq_sum_sgn3]
  have hsum1 : ∑ x : Fin 3 → ZMod 2, evalNoisyOps ops pI pC pT (indepDist ps) x = 1 := by
    rw [sum_evalNoisyOps, sum_indepDist_eq_one]
  have hwt : ∀ x : Fin 3 → ZMod 2,
      evalNoisyOps ops pI pC pT (indepDist ps) x * (outputErrorWeight {0} x : ℝ) =
        (evalNoisyOps ops pI pC pT (indepDist ps) x -
          sgn3 ![1, 0, 0] x * evalNoisyOps ops pI pC pT (indepDist ps) x) / 2 := fun x ↦ by
    have hsgn : sgn3 ![1, 0, 0] x = if x 0 = 0 then (1 : ℝ) else -1 := by
      simp [sgn3]
    have hw : (outputErrorWeight ({0} : Finset (Fin 3)) x : ℝ) =
        if x 0 = 0 then 0 else 1 := by
      rw [outputErrorWeight_def]
      rcases zmod2_cases (x 0) with hx | hx
      · simp [hx]
      · have hf : ({0} : Finset (Fin 3)).filter (fun k ↦ x k ≠ 0) = {0} := by
          ext k; rw [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h0 ↦ by rw [h, hx] at h0; exact one_ne_zero h0⟩⟩
        rw [hf, Finset.card_singleton,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by rw [hx]; exact one_ne_zero)), Nat.cast_one]
    rw [hsgn, hw]
    rcases zmod2_cases (x 0) with hx | hx <;> simp [hx]
  simp_rw [hwt, ← Finset.sum_div, Finset.sum_sub_distrib, hsum1]

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma cnot02_upd (a b c : ZMod 2) :
    Function.update ![a, b, c] 0 (![a, b, c] 0 + ![a, b, c] 2) = ![a + c, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma cnot01_upd (a b c : ZMod 2) :
    Function.update ![a, b, c] 0 (![a, b, c] 0 + ![a, b, c] 1) = ![a + b, b, c] := by
  ext i; fin_cases i <;> rfl

/-- Exact closed-form output error rate of `(greedySchedule circuit311).toNoisyOps` starting from
independent per-qubit input error rates `ps : Fin 3 → ℝ`. -/
theorem pOutIndep_circuit311_exact (ps : Fin 3 → ℝ) (pI pC pT : ℝ) :
    let x : Fin 3 → ℝ := fun i ↦ 1 - 2 * ps i
    let a : ℝ := 1 - pI
    let b : ℝ := 1 - pC
    let c : ℝ := 1 - pT
    pOutIndep {0} (greedySchedule circuit311).toNoisyOps ps pI pC pT =
      (1 - b * c * (a * b * x 1 + a * x 2 + b * x 0 -
        a ^ 2 * b * x 0 * x 1 * x 2) / 2) / 2 := by
  dsimp only
  rw [pOutIndep_zero_eq_walsh3, toNoisyOps_circuit311_eq]
  simp only [evalNoisyOps_cons, evalNoisyOps_nil]
  rw [walsh3_toffoli 1 2 0 (by decide) (by decide) (by decide)]
  have h100 : (![1, 0, 0] : Fin 3 → ZMod 2) + Pi.single 1 1 = ![1, 1, 0] := by
    ext i; fin_cases i <;> decide
  have h101 : (![1, 0, 0] : Fin 3 → ZMod 2) + Pi.single 2 1 = ![1, 0, 1] := by
    ext i; fin_cases i <;> decide
  have h111 : (![1, 1, 0] : Fin 3 → ZMod 2) + Pi.single 2 1 = ![1, 1, 1] := by
    ext i; fin_cases i <;> decide
  have hz11 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h100, h101, h111, vec3_0, vec3_1]
  simp only [one_ne_zero, ite_false]
  rw [walsh3_idle, walsh3_idle, walsh3_idle, walsh3_idle]
  simp_rw [vec3_1]
  simp only [ite_true, one_ne_zero, ite_false, one_mul]
  rw [walsh3_cnot 0 2 (by decide), walsh3_cnot 0 2 (by decide), walsh3_cnot 0 2 (by decide),
    walsh3_cnot 0 2 (by decide)]
  simp_rw [cnot02_upd, vec3_0, vec3_2]
  simp only [hz11, add_zero, one_ne_zero, false_and, and_false, ite_false, zero_mul]
  rw [walsh3_idle, walsh3_idle, walsh3_idle, walsh3_idle]
  simp_rw [vec3_2]
  simp only [ite_true, one_ne_zero, ite_false, one_mul]
  rw [walsh3_cnot 0 1 (by decide), walsh3_cnot 0 1 (by decide), walsh3_cnot 0 1 (by decide),
    walsh3_cnot 0 1 (by decide)]
  simp_rw [cnot01_upd, vec3_0, vec3_1]
  simp only [hz11, add_zero, zero_add, one_ne_zero, false_and, and_false, and_self, ite_false,
    zero_mul]
  simp_rw [walsh3_indepDist_vec]
  simp only [one_ne_zero, ite_false, ite_true]
  ring

/-- Exact closed-form output error rate of `(greedySchedule circuit311).toNoisyOps` at uniform
input error rate `p₀`. -/
theorem pOut_circuit311_exact (p₀ pI pC pT : ℝ) :
    pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT =
      (1 - (1 - pC) * (1 - pT) * (1 - 2 * p₀) *
        ((1 - pI) * (1 - pC) + (1 - pI) + (1 - pC) -
          (1 - pI) ^ 2 * (1 - pC) * (1 - 2 * p₀) ^ 2) / 2) / 2 := by
  rw [← pOutIndep_const, pOutIndep_circuit311_exact]
  ring

private lemma unit_prod_le_one {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    u * v ≤ 1 :=
  (mul_le_of_le_one_right hu0 hv1).trans hu1

private lemma unit_prod3_nonneg {u v w : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) : 0 ≤ 1 - u * v * w :=
  sub_nonneg.mpr <| unit_prod_le_one (mul_nonneg hu.1 hv.1)
    (unit_prod_le_one hu.1 hu.2 hv.2) hw.2

private lemma unit_prod4_nonneg {t u v w : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) : 0 ≤ 1 - t * u * v * w :=
  sub_nonneg.mpr <| unit_prod_le_one (mul_nonneg (mul_nonneg ht.1 hu.1) hv.1)
    (unit_prod_le_one (mul_nonneg ht.1 hu.1) (unit_prod_le_one ht.1 ht.2 hu.2) hv.2) hw.2

private lemma circuit311_G_mono {x₀ x₁ x₂ x₀' x₁' x₂' a a' b b' c c' : ℝ}
    (hx₀ : 0 ≤ x₀' ∧ x₀' ≤ x₀ ∧ x₀ ≤ 1) (hx₁ : 0 ≤ x₁' ∧ x₁' ≤ x₁ ∧ x₁ ≤ 1)
    (hx₂ : 0 ≤ x₂' ∧ x₂' ≤ x₂ ∧ x₂ ≤ 1) (ha : 0 ≤ a' ∧ a' ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b' ∧ b' ≤ b ∧ b ≤ 1) (hc : 0 ≤ c' ∧ c' ≤ c ∧ c ≤ 1) :
    b' * c' * (a' * b' * x₁' + a' * x₂' + b' * x₀' - a' ^ 2 * b' * x₀' * x₁' * x₂') / 2 ≤
      b * c * (a * b * x₁ + a * x₂ + b * x₀ - a ^ 2 * b * x₀ * x₁ * x₂) / 2 := by
  let G (u₀ u₁ u₂ p q r : ℝ) :=
    q * r * (p * q * u₁ + p * u₂ + q * u₀ - p ^ 2 * q * u₀ * u₁ * u₂) / 2
  have ha'I : 0 ≤ a' ∧ a' ≤ 1 := ⟨ha.1, ha.2.1.trans ha.2.2⟩
  have haI : 0 ≤ a ∧ a ≤ 1 := ⟨ha.1.trans ha.2.1, ha.2.2⟩
  have hb'I : 0 ≤ b' ∧ b' ≤ 1 := ⟨hb.1, hb.2.1.trans hb.2.2⟩
  have hbI : 0 ≤ b ∧ b ≤ 1 := ⟨hb.1.trans hb.2.1, hb.2.2⟩
  have hx0'I : 0 ≤ x₀' ∧ x₀' ≤ 1 := ⟨hx₀.1, hx₀.2.1.trans hx₀.2.2⟩
  have hx0I : 0 ≤ x₀ ∧ x₀ ≤ 1 := ⟨hx₀.1.trans hx₀.2.1, hx₀.2.2⟩
  have hx1'I : 0 ≤ x₁' ∧ x₁' ≤ 1 := ⟨hx₁.1, hx₁.2.1.trans hx₁.2.2⟩
  have hx1I : 0 ≤ x₁ ∧ x₁ ≤ 1 := ⟨hx₁.1.trans hx₁.2.1, hx₁.2.2⟩
  have hx2I : 0 ≤ x₂ ∧ x₂ ≤ 1 := ⟨hx₂.1.trans hx₂.2.1, hx₂.2.2⟩
  have ha2I : 0 ≤ a ^ 2 ∧ a ^ 2 ≤ 1 :=
    ⟨sq_nonneg a, by simpa [sq] using unit_prod_le_one haI.1 haI.2 haI.2⟩
  have ha'2I : 0 ≤ a' ^ 2 ∧ a' ^ 2 ≤ 1 :=
    ⟨sq_nonneg a', by simpa [sq] using unit_prod_le_one ha'I.1 ha'I.2 ha'I.2⟩
  have ha0 := haI.1; have ha'0 := ha'I.1; have hb0 := hbI.1; have hb'0 := hb'I.1
  have hc'0 := hc.1; have hbb' : 0 ≤ b + b' := add_nonneg hb0 hb'0
  have hx00 := hx0I.1; have hx0'0 := hx0'I.1; have hx10 := hx1I.1; have hx20 := hx2I.1
  have hdc : 0 ≤ c - c' := sub_nonneg.mpr hc.2.1; have hdb : 0 ≤ b - b' := sub_nonneg.mpr hb.2.1
  have hda : 0 ≤ a - a' := sub_nonneg.mpr ha.2.1; have hdx0 : 0 ≤ x₀ - x₀' := sub_nonneg.mpr hx₀.2.1
  have hdx1 : 0 ≤ x₁ - x₁' := sub_nonneg.mpr hx₁.2.1; have hdx2 : 0 ≤ x₂ - x₂' :=
    sub_nonneg.mpr hx₂.2.1
  have h1x := unit_prod3_nonneg ha2I hx1I hx2I; have h1ax2 := unit_prod3_nonneg haI hx0I hx2I
  have h1a'bx1 := unit_prod4_nonneg ha'I hb'I hx0I hx1I; have h1a'2x :=
    unit_prod3_nonneg ha'2I hx1I hx2I
  have h1a'x'2 := unit_prod3_nonneg ha'I hx0'I hx2I; have h1a'bx' :=
    unit_prod4_nonneg ha'I hb'I hx0'I hx1'I
  have h1 : 0 ≤ G x₀ x₁ x₂ a b c - G x₀ x₁ x₂ a b c' := by
    rw [show G x₀ x₁ x₂ a b c - G x₀ x₁ x₂ a b c' = b * (c - c') *
        (a * b * x₁ + a * x₂ + b * x₀ * (1 - a ^ 2 * x₁ * x₂)) / 2 by dsimp [G]; ring]; positivity
  have h2 : 0 ≤ G x₀ x₁ x₂ a b c' - G x₀ x₁ x₂ a b' c' := by
    rw [show G x₀ x₁ x₂ a b c' - G x₀ x₁ x₂ a b' c' = c' * (b - b') *
        (a * (b + b') * x₁ + a * x₂ + (b + b') * x₀ * (1 - a ^ 2 * x₁ * x₂)) / 2 by
      dsimp [G]; ring]; positivity
  have h3 : 0 ≤ G x₀ x₁ x₂ a b' c' - G x₀ x₁ x₂ a' b' c' := by
    rw [show G x₀ x₁ x₂ a b' c' - G x₀ x₁ x₂ a' b' c' = b' * c' * (a - a') *
        (b' * x₁ * (1 - a * x₀ * x₂) + x₂ * (1 - a' * b' * x₀ * x₁)) / 2 by
      dsimp [G]; ring]; positivity
  have h4 : 0 ≤ G x₀ x₁ x₂ a' b' c' - G x₀' x₁ x₂ a' b' c' := by
    rw [show G x₀ x₁ x₂ a' b' c' - G x₀' x₁ x₂ a' b' c' =
        b' ^ 2 * c' * (x₀ - x₀') * (1 - a' ^ 2 * x₁ * x₂) / 2 by dsimp [G]; ring]; positivity
  have h5 : 0 ≤ G x₀' x₁ x₂ a' b' c' - G x₀' x₁' x₂ a' b' c' := by
    rw [show G x₀' x₁ x₂ a' b' c' - G x₀' x₁' x₂ a' b' c' =
        a' * b' ^ 2 * c' * (x₁ - x₁') * (1 - a' * x₀' * x₂) / 2 by dsimp [G]; ring]; positivity
  have h6 : 0 ≤ G x₀' x₁' x₂ a' b' c' - G x₀' x₁' x₂' a' b' c' := by
    rw [show G x₀' x₁' x₂ a' b' c' - G x₀' x₁' x₂' a' b' c' =
        a' * b' * c' * (x₂ - x₂') * (1 - a' * b' * x₀' * x₁') / 2 by dsimp [G]; ring]; positivity
  change G x₀' x₁' x₂' a' b' c' ≤ G x₀ x₁ x₂ a b c; linarith

/-- Global 6-variable monotonicity of `pOutIndep` for `(greedySchedule circuit311).toNoisyOps`
on `[0, 1/2]³ × [0, 1]³`. -/
theorem pOutIndep_circuit311_monotone {ps ps' : Fin 3 → ℝ} {pI pI' pC pC' pT pT' : ℝ}
    (hps : ∀ i, 0 ≤ ps i ∧ ps i ≤ ps' i ∧ ps' i ≤ 1 / 2)
    (hpI0 : 0 ≤ pI) (hpI : pI ≤ pI') (hpI' : pI' ≤ 1)
    (hpC0 : 0 ≤ pC) (hpC : pC ≤ pC') (hpC' : pC' ≤ 1)
    (hpT0 : 0 ≤ pT) (hpT : pT ≤ pT') (hpT' : pT' ≤ 1) :
    pOutIndep {0} (greedySchedule circuit311).toNoisyOps ps pI pC pT ≤
      pOutIndep {0} (greedySchedule circuit311).toNoisyOps ps' pI' pC' pT' := by
  rw [pOutIndep_circuit311_exact, pOutIndep_circuit311_exact]; dsimp only
  have hx₀ := hps 0; have hx₁ := hps 1; have hx₂ := hps 2
  have h := circuit311_G_mono
    (x₀ := 1 - 2 * ps 0) (x₀' := 1 - 2 * ps' 0) (x₁ := 1 - 2 * ps 1) (x₁' := 1 - 2 * ps' 1)
    (x₂ := 1 - 2 * ps 2) (x₂' := 1 - 2 * ps' 2) (a := 1 - pI) (a' := 1 - pI')
    (b := 1 - pC) (b' := 1 - pC') (c := 1 - pT) (c' := 1 - pT')
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
  linarith

/-- Global 4-variable monotonicity of `pOut` for `(greedySchedule circuit311).toNoisyOps` on
`[0, 1/2] × [0, 1]³` (`purification.tex:825`). -/
theorem pOut_circuit311_monotone {p₀ p₀' pI pI' pC pC' pT pT' : ℝ}
    (hp₀0 : 0 ≤ p₀) (hp₀ : p₀ ≤ p₀') (hp₀' : p₀' ≤ 1 / 2)
    (hpI0 : 0 ≤ pI) (hpI : pI ≤ pI') (hpI' : pI' ≤ 1)
    (hpC0 : 0 ≤ pC) (hpC : pC ≤ pC') (hpC' : pC' ≤ 1)
    (hpT0 : 0 ≤ pT) (hpT : pT ≤ pT') (hpT' : pT' ≤ 1) :
    pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT ≤
      pOut {0} (greedySchedule circuit311).toNoisyOps p₀' pI' pC' pT' := by
  rw [← pOutIndep_const, ← pOutIndep_const]
  exact pOutIndep_circuit311_monotone (fun _ ↦ ⟨hp₀0, hp₀, hp₀'⟩)
    hpI0 hpI hpI' hpC0 hpC hpC' hpT0 hpT hpT'

/-- Concrete `(3, 1, 1)` improvement benchmarks from the introduction and threshold discussion
(`purification.tex:167, 825`). -/
theorem pOut_circuit311_intro_benchmarks :
    pOut {0} (greedySchedule circuit311).toNoisyOps
        (2 / 100) (1 / 1000) (3 / 1000) (3 / 1000) < 5 / 1000 ∧
      pOut {0} (greedySchedule circuit311).toNoisyOps
        (1 / 100) (1 / 1000) (3 / 1000) (3 / 1000) < 41 / 10000 ∧
      pOut {0} (greedySchedule circuit311).toNoisyOps
        (3 / 100) (1 / 1000) (1 / 100) (3 / 100) < 3 / 100 := by
  rw [pOut_circuit311_exact, pOut_circuit311_exact, pOut_circuit311_exact]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2209_05391
