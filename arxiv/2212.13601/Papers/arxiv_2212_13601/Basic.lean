module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QBinomial

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Basic Sequences, Normalization Factor, and Rogers--Szegő Polynomials

Foundational definitions and analytic identities for the generalized $q$-deformed coherent states
of El Moize, Mouayn, and Ahbli (`arXiv:2212.13601v1`, Sections 1--2), expressed on `TauCeti` and
`QCalculus` / `QAnalogue` carriers:

1. **Admissible parameter regime and open disk**: `IsValidParam q α` ($0 < q < 1$ and
   $-1 < \alpha < q$) and the convergence disk $\mathbb{C}_q = \{z \in \mathbb{C} :
   (1 - q)|z|^2 < 1\}$ (`diskQ q`).
2. **Deformed sequence and generalized factorial**: $x_0^{q,\alpha} = 1$,
   $x_n^{q,\alpha} = (1 + \alpha q^{n-1})[n]_q$ for $n \ge 1$ (`qAlphaSeq`), and
   $x_n^{q,\alpha}! = (-\alpha; q)_n [n]_q!$ (`qAlphaFactorial`), with strict positivity and
   uniform upper bounds in the admissible parameter regime.
3. **Normalization factor**: $\mathcal{N}_{q,\alpha}(u) = {}_2\phi_1(0, 0; -\alpha \mid q;
   u(1-q)) = \sum_{k=0}^\infty u^k / x_k^{q,\alpha}!$ (`normFactor`), strict lower bound
   $\mathcal{N}_{q,\alpha}(|z|^2) \ge 1$ on $\mathbb{C}_q$, and reduction to the Arik--Coon
   $q$-exponential $e_q(u) = ((1-q)u; q)_\infty^{-1}$ at $\alpha = 0$.
4. **Rogers--Szegő polynomials**: $h_n(z \mid q) = \sum_{k=0}^n \binom{n}{k}_q z^k$
   (`rogersSzego`), three-term recurrence, strict positivity of $h_n(-\alpha q^{-1} \mid q)$
   throughout $0 < q < 1$ and $-1 < \alpha < q$, and Euler-product generating function
   $\sum_{n=0}^\infty h_n(z \mid q) u^n / (q; q)_n = ((u; q)_\infty (z u; q)_\infty)^{-1}$.

## Main declarations

* `Papers.arxiv_2212_13601.IsValidParam`, `Papers.arxiv_2212_13601.diskQ`.
* `Papers.arxiv_2212_13601.qAlphaSeq`, `Papers.arxiv_2212_13601.qAlphaFactorial`,
  `Papers.arxiv_2212_13601.qAlphaFactorial_succ`, `Papers.arxiv_2212_13601.qAlphaFactorial_pos`.
* `Papers.arxiv_2212_13601.normFactor`, `Papers.arxiv_2212_13601.normFactor_eq_tsum`,
  `Papers.arxiv_2212_13601.one_le_normFactor`,
  `Papers.arxiv_2212_13601.normFactor_zero_eq_inv_qPochhammerInf`.
* `Papers.arxiv_2212_13601.rogersSzego`, `Papers.arxiv_2212_13601.rogersSzego_succ_succ`,
  `Papers.arxiv_2212_13601.rogersSzego_pos_of_nonpos`,
  `Papers.arxiv_2212_13601.hasSum_rogersSzego_div_qPochhammer`.

## Source correspondence

* `main.tex` (, ,
  , Remark 1, and Eq. (203)):
  - : `IsValidParam`, `qAlphaSeq`, `qAlphaFactorial`.
  - : `diskQ`, `normFactor`, `normFactor_eq_tsum`, `one_le_normFactor`,
    `normFactor_zero_eq_inv_qPochhammerInf`.
  - Eq. (203): `rogersSzego`, `rogersSzego_succ_succ`, `rogersSzego_pos_of_nonpos`,
    `hasSum_rogersSzego_div_qPochhammer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_13601

open scoped BigOperators

/-! ### Admissible parameters and convergence disk $\mathbb{C}_q$ -/

section Parameters

/-- Admissible parameter regime $0 < q < 1$ and $-1 < \alpha < q$ for the $(q, \alpha)$-deformed
coherent states. -/
def IsValidParam (q α : ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ -1 < α ∧ α < q

theorem isValidParam_def (q α : ℝ) :
    IsValidParam q α ↔ 0 < q ∧ q < 1 ∧ -1 < α ∧ α < q :=
  Iff.rfl

namespace IsValidParam

theorem q_pos {q α : ℝ} (h : IsValidParam q α) : 0 < q := h.1

theorem q_lt_one {q α : ℝ} (h : IsValidParam q α) : q < 1 := h.2.1

theorem neg_one_lt_alpha {q α : ℝ} (h : IsValidParam q α) : -1 < α := h.2.2.1

theorem alpha_lt_q {q α : ℝ} (h : IsValidParam q α) : α < q := h.2.2.2

theorem q_ne_zero {q α : ℝ} (h : IsValidParam q α) : q ≠ 0 := h.q_pos.ne'

theorem q_ne_one {q α : ℝ} (h : IsValidParam q α) : q ≠ 1 := h.q_lt_one.ne

theorem one_sub_q_pos {q α : ℝ} (h : IsValidParam q α) : 0 < 1 - q := sub_pos.mpr h.q_lt_one

theorem norm_q_lt_one {q α : ℝ} (h : IsValidParam q α) : ‖q‖ < 1 := by
  rw [Real.norm_of_nonneg h.q_pos.le]; exact h.q_lt_one

theorem neg_alpha_lt_one {q α : ℝ} (h : IsValidParam q α) : -α < 1 := by
  linarith [h.neg_one_lt_alpha]

theorem alpha_lt_one {q α : ℝ} (h : IsValidParam q α) : α < 1 :=
  h.alpha_lt_q.trans h.q_lt_one

theorem norm_alpha_lt_one {q α : ℝ} (h : IsValidParam q α) : ‖α‖ < 1 := by
  rw [Real.norm_eq_abs, abs_lt]
  exact ⟨h.neg_one_lt_alpha, h.alpha_lt_one⟩

theorem one_add_alpha_mul_pow_pos {q α : ℝ} (h : IsValidParam q α) (k : ℕ) :
    0 < 1 + α * q ^ k := by
  have hqk0 : 0 ≤ q ^ k := pow_nonneg h.q_pos.le k
  have hqk1 : q ^ k ≤ 1 := pow_le_one₀ h.q_pos.le h.q_lt_one.le
  rcases le_or_gt 0 α with hα | hα
  · positivity
  · have hmul : -1 < α * q ^ k := by
      have : α * q ^ k ≥ α * 1 := mul_le_mul_of_nonpos_left hqk1 hα.le
      linarith [h.neg_one_lt_alpha]
    linarith

theorem alpha_div_q_lt_one {q α : ℝ} (h : IsValidParam q α) : α * q⁻¹ < 1 := by
  rw [← div_eq_mul_inv, div_lt_one h.q_pos]
  exact h.alpha_lt_q

end IsValidParam

/-- The convergence disk $\mathbb{C}_q = \{z \in \mathbb{C} : (1 - q)|z|^2 < 1\}$. -/
def diskQ (q : ℝ) : Set ℂ :=
  {z : ℂ | (1 - q) * Complex.normSq z < 1}

theorem mem_diskQ_iff (q : ℝ) (z : ℂ) :
    z ∈ diskQ q ↔ (1 - q) * Complex.normSq z < 1 :=
  Iff.rfl

theorem zero_mem_diskQ (q : ℝ) : (0 : ℂ) ∈ diskQ q := by
  simp [diskQ]

theorem norm_mul_sqrt_one_sub_lt_one_of_mem_diskQ {q : ℝ} (hq : q < 1) {z : ℂ}
    (hz : z ∈ diskQ q) : ‖z * (Real.sqrt (1 - q) : ℂ)‖ < 1 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : (‖z‖ * Real.sqrt (1 - q)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1q.le, ← Complex.normSq_eq_norm_sq, mul_comm, one_pow]
    exact hz
  nlinarith [norm_nonneg z, Real.sqrt_nonneg (1 - q)]

end Parameters

/-! ### Deformed sequence $x_n^{q,\alpha}$ and generalized factorial $x_n^{q,\alpha}!$ -/

section SequenceAndFactorial

/-- The deformed sequence $x_0^{q,\alpha} = 1$ and $x_n^{q,\alpha} = (1 + \alpha q^{n-1})[n]_q$
for $n \ge 1$. -/
def qAlphaSeq (q α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 + α * q ^ n) * QAnalogue.qInt q (n + 1)

@[simp, grind =]
theorem qAlphaSeq_zero (q α : ℝ) : qAlphaSeq q α 0 = 1 := rfl

@[grind =]
theorem qAlphaSeq_succ (q α : ℝ) (n : ℕ) :
    qAlphaSeq q α (n + 1) = (1 + α * q ^ n) * QAnalogue.qInt q (n + 1) := rfl

theorem qAlphaSeq_pos {q α : ℝ} (h : IsValidParam q α) (n : ℕ) : 0 < qAlphaSeq q α n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [qAlphaSeq_succ]
    exact mul_pos (h.one_add_alpha_mul_pow_pos n) (QCalculus.qInt_pos h.q_pos.le (Nat.succ_pos n))

theorem qAlphaSeq_le {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    qAlphaSeq q α n ≤ max 1 ((1 + |α|) / (1 - q)) := by
  cases n with
  | zero => simp
  | succ n =>
    refine le_max_of_le_right ?_
    rw [qAlphaSeq_succ, QCalculus.qInt_eq_one_sub_pow_div h.q_ne_one]
    have h1 : 1 + α * q ^ n ≤ 1 + |α| := by
      have hqk0 : 0 ≤ q ^ n := pow_nonneg h.q_pos.le n
      have hqk1 : q ^ n ≤ 1 := pow_le_one₀ h.q_pos.le h.q_lt_one.le
      calc 1 + α * q ^ n ≤ 1 + |α| * q ^ n := by gcongr; exact le_abs_self α
        _ ≤ 1 + |α| * 1 := by gcongr
        _ = 1 + |α| := by ring
    have h2 : (1 - q ^ (n + 1)) / (1 - q) ≤ 1 / (1 - q) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg h.q_pos.le (n + 1)]) h.one_sub_q_pos.le
    have hnn : 0 ≤ (1 - q ^ (n + 1)) / (1 - q) :=
      div_nonneg (by linarith [pow_le_one₀ h.q_pos.le h.q_lt_one.le (n := n + 1)])
        h.one_sub_q_pos.le
    calc (1 + α * q ^ n) * ((1 - q ^ (n + 1)) / (1 - q))
        ≤ (1 + |α|) * (1 / (1 - q)) := mul_le_mul h1 h2 hnn (by positivity)
      _ = (1 + |α|) / (1 - q) := by ring

/-- The generalized factorial $x_n^{q,\alpha}! = (-\alpha; q)_n [n]_q!$. -/
def qAlphaFactorial (q α : ℝ) (n : ℕ) : ℝ :=
  TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n

theorem qAlphaFactorial_def (q α : ℝ) (n : ℕ) :
    qAlphaFactorial q α n = TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n :=
  rfl

@[simp, grind =]
theorem qAlphaFactorial_zero (q α : ℝ) : qAlphaFactorial q α 0 = 1 := by
  simp [qAlphaFactorial_def]

@[grind =]
theorem qAlphaFactorial_succ (q α : ℝ) (n : ℕ) :
    qAlphaFactorial q α (n + 1) = qAlphaFactorial q α n * qAlphaSeq q α (n + 1) := by
  rw [qAlphaFactorial_def, qAlphaFactorial_def, TauCeti.qPochhammer_succ,
    QAnalogue.qFactorial_succ, qAlphaSeq_succ]
  ring

theorem qAlphaFactorial_pos {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    0 < qAlphaFactorial q α n :=
  mul_pos (TauCeti.qPochhammer_pos h.neg_alpha_lt_one h.q_pos.le h.q_lt_one.le n)
    (QCalculus.qFactorial_pos h.q_pos.le n)

theorem qAlphaFactorial_ne_zero {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    qAlphaFactorial q α n ≠ 0 :=
  (qAlphaFactorial_pos h n).ne'

theorem qAlphaFactorial_zero_mid (q : ℝ) (n : ℕ) :
    qAlphaFactorial q 0 n = QAnalogue.qFactorial q n := by
  simp [qAlphaFactorial_def]

end SequenceAndFactorial

/-! ### Normalization factor $\mathcal{N}_{q,\alpha}$ -/

section NormFactor

/-- Normalization factor $\mathcal{N}_{q,\alpha}(u) = {}_2\phi_1(0, 0; -\alpha \mid q; u(1-q))$. -/
noncomputable def normFactor (q α u : ℝ) : ℝ :=
  QCalculus.phi21 0 0 (-α) q (u * (1 - q))

theorem normFactor_def (q α u : ℝ) :
    normFactor q α u = QCalculus.phi21 0 0 (-α) q (u * (1 - q)) :=
  rfl

theorem normFactor_eq_tsum {q α : ℝ} (h : IsValidParam q α) (u : ℝ) :
    normFactor q α u = ∑' k : ℕ, u ^ k / qAlphaFactorial q α k := by
  rw [normFactor_def, QCalculus.phi21_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
  have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left,
    mul_one, hexp, zpow_zero]
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, qAlphaFactorial_def, mul_pow]
  have h1q : (1 - q) ^ k ≠ 0 := pow_ne_zero k h.one_sub_q_pos.ne'
  field_simp [h1q]

theorem summable_normFactor_term {q α : ℝ} (h : IsValidParam q α) {u : ℝ}
    (hu : |(1 - q) * u| < 1) :
    Summable fun k : ℕ ↦ u ^ k / qAlphaFactorial q α k := by
  have hb : ∀ j : Fin 1, ∀ k : ℕ, (![-α] : Fin 1 → ℝ) j * q ^ k ≠ 1 := by
    intro j k hk
    fin_cases j
    change -α * q ^ k = 1 at hk
    have hpos := h.one_add_alpha_mul_pow_pos k
    linarith
  have hu' : ‖u * (1 - q)‖ < 1 := by rwa [Real.norm_eq_abs, mul_comm]
  have hsum := QCalculus.summable_basicHypergeomTerm_of_eq_succ (r := 2) (s := 1) rfl
    (![0, 0] : Fin 2 → ℝ) (b := ![-α]) h.norm_q_lt_one hu' hb
  refine hsum.congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
  have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left,
    mul_one, hexp, zpow_zero]
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, qAlphaFactorial_def, mul_pow]
  have h1q : (1 - q) ^ k ≠ 0 := pow_ne_zero k h.one_sub_q_pos.ne'
  field_simp [h1q]

theorem one_le_normFactor {q α : ℝ} (h : IsValidParam q α) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : (1 - q) * u < 1) :
    1 ≤ normFactor q α u := by
  have habs : |(1 - q) * u| < 1 := by
    rw [abs_of_nonneg (mul_nonneg h.one_sub_q_pos.le hu0)]; exact hu1
  rw [normFactor_eq_tsum h u]
  have hs := summable_normFactor_term h habs
  have h0 : u ^ 0 / qAlphaFactorial q α 0 = 1 := by simp
  rw [← h0]
  exact hs.le_tsum 0 fun k _ ↦ div_nonneg (pow_nonneg hu0 k) (qAlphaFactorial_pos h k).le

theorem normFactor_pos {q α : ℝ} (h : IsValidParam q α) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : (1 - q) * u < 1) :
    0 < normFactor q α u :=
  zero_lt_one.trans_le (one_le_normFactor h hu0 hu1)

theorem normFactor_zero_eq_inv_qPochhammerInf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {u : ℝ}
    (hu : |(1 - q) * u| < 1) :
    normFactor q 0 u = (TauCeti.qPochhammerInf (u * (1 - q)) q)⁻¹ := by
  have hnormq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hnormu : ‖u * (1 - q)‖ < 1 := by rwa [Real.norm_eq_abs, mul_comm]
  rw [normFactor_def, QCalculus.phi21_def, neg_zero]
  have heq : QCalculus.basicHypergeom ![0, 0] ![0] q (u * (1 - q)) =
      QCalculus.basicHypergeom ![0] ![] q (u * (1 - q)) := by
    rw [QCalculus.basicHypergeom_def, QCalculus.basicHypergeom_def]
    refine tsum_congr fun k ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
    simp [Fin.prod_univ_two]
  rw [heq, QCalculus.basicHypergeom_one_zero (0 : ℝ) hnormq hnormu, zero_mul,
    TauCeti.qPochhammerInf_zero_left, one_div]

end NormFactor

/-! ### Rogers--Szegő polynomials $h_n(z \mid q)$ -/

section RogersSzego

/-- The Rogers--Szegő polynomials
$h_n(z \mid q) = \sum_{k=0}^n \binom{n}{k}_q z^k$. -/
def rogersSzego (n : ℕ) (z q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * z ^ k

theorem rogersSzego_def (n : ℕ) (z q : ℝ) :
    rogersSzego n z q = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * z ^ k :=
  rfl

@[simp, grind =]
theorem rogersSzego_zero (z q : ℝ) : rogersSzego 0 z q = 1 := by
  simp [rogersSzego_def]

@[simp, grind =]
theorem rogersSzego_one (z q : ℝ) : rogersSzego 1 z q = 1 + z := by
  rw [rogersSzego_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [QAnalogue.qBinom_self]

@[simp, grind =]
theorem rogersSzego_zero_mid (n : ℕ) (q : ℝ) : rogersSzego n 0 q = 1 := by
  rw [rogersSzego_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

private lemma one_sub_pow_mul_qBinom_succ (q : ℝ) (n k : ℕ) :
    (1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1) =
      (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k := by
  by_cases hkn : k ≤ n
  · have h1 := QAnalogue.qBinom_succ_succ q n k
    have h2 := QAnalogue.qBinom_succ_succ' q n k
    have hexp : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1)
        = QAnalogue.qBinom q (n + 1) (k + 1) -
            q ^ (k + 1) * QAnalogue.qBinom q (n + 1) (k + 1) := by ring
      _ = (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) + QAnalogue.qBinom q n k) -
            q ^ (k + 1) *
              (QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k) := by
          rw [← h1, ← h2]
      _ = (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k := by
          rw [mul_add, ← mul_assoc, hexp]; ring
  · push Not at hkn
    rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), QAnalogue.qBinom_eq_zero_of_lt q hkn,
      mul_zero, mul_zero]

/-- Three-term recurrence for the Rogers--Szegő polynomials:
$h_{n+2}(z \mid q) = (1 + z) h_{n+1}(z \mid q) - (1 - q^{n+1}) z h_n(z \mid q)$. -/
theorem rogersSzego_succ_succ (n : ℕ) (z q : ℝ) :
    rogersSzego (n + 2) z q =
      (1 + z) * rogersSzego (n + 1) z q - (1 - q ^ (n + 1)) * z * rogersSzego n z q := by
  rw [rogersSzego_def, rogersSzego_def, rogersSzego_def,
    Finset.sum_range_succ' (fun k ↦ QAnalogue.qBinom q (n + 2) k * z ^ k) (n + 2),
    Finset.sum_range_succ' (fun k ↦ QAnalogue.qBinom q (n + 1) k * z ^ k) (n + 1)]
  simp only [QAnalogue.qBinom_zero_right, pow_zero, mul_one]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm]
  have hsplit : (∑ k ∈ Finset.range (n + 2), QAnalogue.qBinom q (n + 2) (k + 1) * z ^ (k + 1)) =
      (∑ k ∈ Finset.range (n + 1),
        (q ^ (k + 1) * QAnalogue.qBinom q (n + 1) (k + 1) + QAnalogue.qBinom q (n + 1) k) *
          z ^ (k + 1)) +
        QAnalogue.qBinom q (n + 1) (n + 1) * z ^ (n + 2) := by
    rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
    · rw [QAnalogue.qBinom_succ_succ]
    · rw [QAnalogue.qBinom_self, QAnalogue.qBinom_self]
  have hshift :
      (∑ k ∈ Finset.range (n + 1), (1 + z) * (QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 1))) =
        (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 1)) +
          (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ z (k + 1)]; ring
  have hshift2 :
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 2)) =
        (∑ k ∈ Finset.range n, QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 2)) +
          QAnalogue.qBinom q (n + 1) (n + 1) * z ^ (n + 2) :=
    Finset.sum_range_succ _ n
  have hshift3 :
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) k * z ^ (k + 1)) =
        z + ∑ k ∈ Finset.range n, QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 2) := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [QAnalogue.qBinom_zero_right, zero_add, pow_one, one_mul]
  have htail :
      (∑ k ∈ Finset.range (n + 1),
          (1 - q ^ (n + 1)) * z * (QAnalogue.qBinom q n k * z ^ k)) =
        ∑ k ∈ Finset.range (n + 1),
          ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1)) * z ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_sub_pow_mul_qBinom_succ, pow_succ z k]
    ring
  rw [hsplit, hshift, hshift2, htail]
  have hdiff :
      (∑ k ∈ Finset.range (n + 1),
          (q ^ (k + 1) * QAnalogue.qBinom q (n + 1) (k + 1) + QAnalogue.qBinom q (n + 1) k) *
            z ^ (k + 1)) =
        (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 1)) +
          (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) k * z ^ (k + 1)) -
          ∑ k ∈ Finset.range (n + 1),
            ((1 - q ^ (k + 1)) * QAnalogue.qBinom q (n + 1) (k + 1)) * z ^ (k + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff, hshift3]
  ring

/-- Strict positivity $h_n(-t \mid q) > 0$ for $0 < q < 1$ and $0 \le t < 1$. -/
theorem rogersSzego_pos_of_nonpos {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    0 < rogersSzego n (-t) q := by
  have hpair : ∀ m : ℕ, 0 < rogersSzego m (-t) q ∧ 0 < rogersSzego (m + 1) (-t) q := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [rogersSzego_one]
      linarith
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [rogersSzego_succ_succ]
      have hc1 : 0 < 1 + -t := by linarith
      have hqpow : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
      have hc2 : 0 ≤ -((1 - q ^ (m + 1)) * -t) := by
        have : 0 < 1 - q ^ (m + 1) := sub_pos.mpr hqpow
        nlinarith
      have h1 : 0 < (1 + -t) * rogersSzego (m + 1) (-t) q := mul_pos hc1 ih.2
      have h2 : 0 ≤ -((1 - q ^ (m + 1)) * -t) * rogersSzego m (-t) q :=
        mul_nonneg hc2 ih.1.le
      linarith
  exact (hpair n).1

/-- Strict positivity $h_n(-\alpha q^{-1} \mid q) > 0$ in the admissible parameter regime
$0 < q < 1$ and $-1 < \alpha < q$. -/
theorem rogersSzego_neg_alpha_div_q_pos {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    0 < rogersSzego n (-α * q⁻¹) q := by
  rcases le_or_gt 0 α with hα | hα
  · have ht0 : 0 ≤ α * q⁻¹ := mul_nonneg hα (inv_nonneg.mpr h.q_pos.le)
    have ht1 : α * q⁻¹ < 1 := h.alpha_div_q_lt_one
    simpa [neg_mul] using rogersSzego_pos_of_nonpos h.q_pos h.q_lt_one ht0 ht1 n
  · rw [rogersSzego_def]
    have hnonneg : ∀ k ∈ Finset.range (n + 1), 0 ≤ QAnalogue.qBinom q n k * (-α * q⁻¹) ^ k := by
      intro k _
      have hb : 0 ≤ QAnalogue.qBinom q n k := by
        by_cases hkn : k ≤ n
        · have heq := QAnalogue.qBinom_mul_qFactorial q hkn
          have hpos1 : 0 < QAnalogue.qFactorial q k := QCalculus.qFactorial_pos h.q_pos.le k
          have hpos2 : 0 < QAnalogue.qFactorial q (n - k) :=
            QCalculus.qFactorial_pos h.q_pos.le (n - k)
          have hpos3 : 0 < QAnalogue.qFactorial q n := QCalculus.qFactorial_pos h.q_pos.le n
          exact nonneg_of_mul_nonneg_left (heq ▸ hpos3.le) (mul_pos hpos1 hpos2)
        · push Not at hkn
          rw [QAnalogue.qBinom_eq_zero_of_lt q hkn]
      have harg : 0 ≤ -α * q⁻¹ := mul_nonneg (by linarith) (inv_nonneg.mpr h.q_pos.le)
      exact mul_nonneg hb (pow_nonneg harg k)
    have h0 : 0 < QAnalogue.qBinom q n 0 * (-α * q⁻¹) ^ 0 := by simp
    exact lt_of_lt_of_le h0 (Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.succ_pos n)))

/-- Exponential generating function of the Rogers--Szegő polynomials:
$\sum_{n=0}^\infty h_n(z \mid q) \frac{u^n}{(q; q)_n} = \frac{1}{(u; q)_\infty (z u; q)_\infty}$
for $0 < q < 1$, $|u| < 1$, and $|z u| < 1$. -/
theorem hasSum_rogersSzego_div_qPochhammer {q z u : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hu : |u| < 1) (hzu : |z * u| < 1) :
    HasSum (fun n : ℕ ↦ rogersSzego n z q * u ^ n / TauCeti.qPochhammer q q n)
      ((TauCeti.qPochhammerInf u q * TauCeti.qPochhammerInf (z * u) q)⁻¹) := by
  have hnormq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hnormu : ‖u‖ < 1 := by rwa [Real.norm_eq_abs]
  have hnormzu : ‖z * u‖ < 1 := by rwa [Real.norm_eq_abs]
  have ha1 : Summable fun j : ℕ ↦ ‖u ^ j / TauCeti.qPochhammer q q j‖ := by
    refine (QCalculus.summable_norm_qBinomial_term (0 : ℝ) hnormq hnormu).congr fun j ↦ ?_
    simp [div_eq_mul_inv, mul_comm]
  have ha2 : Summable fun k : ℕ ↦ ‖(z * u) ^ k / TauCeti.qPochhammer q q k‖ := by
    refine (QCalculus.summable_norm_qBinomial_term (0 : ℝ) hnormq hnormzu).congr fun k ↦ ?_
    simp [div_eq_mul_inv, mul_comm]
  have hprod := hasSum_sum_range_mul_of_summable_norm ha2 ha1
  rw [QCalculus.tsum_inv_qPochhammer_mul_pow hnormq hnormzu,
    QCalculus.tsum_inv_qPochhammer_mul_pow hnormq hnormu, one_div_mul_one_div,
    mul_comm (TauCeti.qPochhammerInf (z * u) q) (TauCeti.qPochhammerInf u q), one_div] at hprod
  exact hprod.congr_fun fun n ↦ by
    have hqn_ne : TauCeti.qPochhammer q q n ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnormq n
    rw [rogersSzego_def, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hqk_ne : TauCeti.qPochhammer q q k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnormq k
    have hqnk_ne : TauCeti.qPochhammer q q (n - k) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hnormq (n - k)
    have hbinom := QCalculus.qBinom_eq_qPochhammer_div hkn hqk_ne hqnk_ne
    have hun : u ^ n = u ^ k * u ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hbinom, mul_pow, hun]
    field_simp [hqn_ne, hqk_ne, hqnk_ne]

end RogersSzego

end Papers.arxiv_2212_13601
