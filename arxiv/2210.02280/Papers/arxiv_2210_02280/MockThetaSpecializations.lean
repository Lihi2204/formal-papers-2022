module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.MockThetaFormula

import Papers.arxiv_2210_02280.ThetaDerivative

/-!
# Specializations at $z_1 - z_2 = (2p+1)\tau - 1$ and $(2p+1)\tau$ (Section 4)

This module formalizes Section 4 of Minoru Wakimoto, *Mock theta functions and indefinite modular
forms II* (`arXiv:2210.02280v1`):

- **Lemma 4.1** (`\label{m1:lemma:2022-918a}`, Eq. `\label{m1:eqn:2022-918a}`, repaired):
  specialization of Proposition 3.2 at $(z_1, z_2) = (\frac{z+\tau-1}{2} + p\tau,
  \frac{z-\tau+1}{2} - p\tau)$ for $m \in \mathbb{N}_+$ and $p \in \mathbb{Z}$.
- **Lemma 4.2** (`\label{m1:lemma:2022-918b}`, Eq. `\label{m1:eqn:2022-918d}`, repaired):
  specialization of Proposition 3.2 at $(z_1, z_2) = (\frac{z+\tau}{2} + p\tau,
  \frac{z-\tau}{2} - p\tau)$ for $m \in \mathbb{N}_+$ and $p \in \mathbb{Z}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 4,
lines 1142--1914.

## Formalization Notes

1. Lemma 4.1 (`\label{m1:lemma:2022-918a}`, line 1172) prints
   $[\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}](\tau, 0)$ instead of $(\tau, z)$ because $z$
   was dropped when applying Note 2.2 in its proof.
2. Lemma 4.2 (`\label{m1:lemma:2022-918b}`, lines 1558 and 1564) prints $z/2 - \tau/2 + p\tau$
   instead of $z/2 - \tau/2 - p\tau$ on the left-hand side and
   $[\theta_{p, m+\frac12}^{(-)} + \theta_{-p, m+\frac12}^{(-)}](\tau, 0)$ instead of $(\tau, z)$
   on the right-hand side.

See `Papers/arxiv_2210_02280/Errata.lean` for compiling counterexamples on genuine carriers.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Reindexed half-integer $(j, r, k)$ summands for Sections 4, 7, and 9 -/

/-- Reindexed summand for the strict block ($0 < k < m$, $0 \le r < j$ vs. $j \le r < 0$) in
Lemmas 4.1--4.2 and Propositions 7.1 and 9.4 (at $j' = j + \frac12$, $r' = r + \frac12$),
normalized without the $q^{\frac{m}{4}(2p+1)^2}$ factor. -/
noncomputable def specBlock2Term (eps : ℂ) (m : ℕ) (p : ℤ) (τ z : ℂ) (j r k : ℤ) : ℂ :=
  eps ^ k * (-1 : ℂ) ^ j *
    cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
      ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
    cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) + k + 2 * m * p) ^ 2) /
      (4 * m))) *
    (thetaPlus k m τ z + thetaPlus (-k) m τ z)

@[simp]
theorem specBlock2Term_def (eps : ℂ) (m : ℕ) (p : ℤ) (τ z : ℂ) (j r k : ℤ) :
    specBlock2Term eps m p τ z j r k =
      eps ^ k * (-1 : ℂ) ^ j *
        cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
          ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
        cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) + k + 2 * m * p) ^ 2) /
          (4 * m))) *
        (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
  rfl

/-- Reindexed summand for the inclusive block ($0 \le k \le m$, $0 \le r \le j$ vs. $j < r < 0$)
in Lemmas 4.1--4.2 and Propositions 7.1 and 9.4 (at $j' = j + \frac12$, $r' = r + \frac12$),
normalized without the $q^{\frac{m}{4}(2p+1)^2}$ factor. -/
noncomputable def specBlock1Term (eps : ℂ) (m : ℕ) (p : ℤ) (τ z : ℂ) (j r k : ℤ) : ℂ :=
  eps ^ k * (-1 : ℂ) ^ j *
    cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
      ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
    cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) - k + 2 * m * p) ^ 2) /
      (4 * m))) *
    (thetaPlus k m τ z + thetaPlus (-k) m τ z)

@[simp]
theorem specBlock1Term_def (eps : ℂ) (m : ℕ) (p : ℤ) (τ z : ℂ) (j r k : ℤ) :
    specBlock1Term eps m p τ z j r k =
      eps ^ k * (-1 : ℂ) ^ j *
        cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
          ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
        cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) - k + 2 * m * p) ^ 2) /
          (4 * m))) *
        (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
  rfl

/-! ### Private algebraic and summability helpers -/

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma spec_nz_denoms {m : ℕ} (hm : 0 < m) :
    ((m : ℂ) ≠ 0) ∧ ((m : ℂ) + 1 / 2 ≠ 0) ∧ (2 * (m : ℂ) + 1 ≠ 0) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm1 : (m : ℂ) + 1 / 2 ≠ 0 := by
    have h : (m : ℂ) + 1 / 2 = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hm2 : 2 * (m : ℂ) + 1 ≠ 0 := by
    have h : 2 * (m : ℂ) + 1 = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact ⟨hm0, hm1, hm2⟩

private lemma finset_Ioc_sub_shift (f : ℤ → ℂ) (j : ℤ) :
    (∑ r ∈ Finset.Ioc (0 : ℤ) j, f r) - ∑ r ∈ Finset.Ioc j (0 : ℤ), f r =
      ((∑ r ∈ Finset.Icc (0 : ℤ) j, f r) - ∑ r ∈ Finset.Ioo j (0 : ℤ), f r) - f 0 := by
  by_cases hj : 0 ≤ j
  · have hIoc : Finset.Ioc j (0 : ℤ) = ∅ := Finset.Ioc_eq_empty (by omega)
    have hIoo : Finset.Ioo j (0 : ℤ) = ∅ := Finset.Ioo_eq_empty (by omega)
    have hIcc : Finset.Icc (0 : ℤ) j = insert 0 (Finset.Ioc (0 : ℤ) j) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have h0mem : (0 : ℤ) ∉ Finset.Ioc (0 : ℤ) j := by simp
    rw [hIoc, hIoo, Finset.sum_empty, hIcc, Finset.sum_insert h0mem]
    ring
  · have hIoc : Finset.Ioc (0 : ℤ) j = ∅ := Finset.Ioc_eq_empty (by omega)
    have hIcc : Finset.Icc (0 : ℤ) j = ∅ := Finset.Icc_eq_empty (by omega)
    have hIoc2 : Finset.Ioc j (0 : ℤ) = insert 0 (Finset.Ioo j (0 : ℤ)) := by
      ext r; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
    have h0mem : (0 : ℤ) ∉ Finset.Ioo j (0 : ℤ) := by simp
    rw [hIoc, hIcc, Finset.sum_empty, hIoc2, Finset.sum_insert h0mem]
    ring

private lemma thetaMinus_shift_r0_eq (m : ℕ) (p : ℤ) (τ : ℂ) (j : ℤ) :
    (-1 : ℂ) ^ j * cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
        ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) =
      thetaMinusTerm (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 j := by
  have hm1 : (m : ℂ) + 1 / 2 ≠ 0 := by
    have h : (m : ℂ) + 1 / 2 = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hm2 : 2 * (m : ℂ) + 1 ≠ 0 := by
    have h : 2 * (m : ℂ) + 1 = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [thetaMinusTerm_def, thetaPlusTerm_def]
  congr 1
  congr 1
  push_cast
  field_simp [hm1, hm2]
  ring

private lemma summable_r0_block (m : ℕ) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (C : ℂ) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
        ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) * C := by
  have hth := summable_thetaMinus_term (2 * m * p + (m + 1 / 2) : ℝ)
    (by positivity : (0 : ℝ) < (m : ℝ) + 1 / 2) hτ 0
  refine (hth.mul_right C).congr fun j ↦ ?_
  rw [thetaMinus_shift_r0_eq]

private lemma prop32Part2Term_sub_one_eq {m : ℕ} (hm : 0 < m) (p : ℤ) (τ z1 z2 : ℂ)
    (hz : z1 - z2 = (2 * p + 1) * τ - 1) (j r k : ℤ) :
    cexp (π * I * m / (2 * m + 1)) *
        cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
        prop32Part2Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        specBlock2Term (-1) m p τ (z1 + z2) j r k := by
  obtain ⟨hm0, hm1, hm2⟩ := spec_nz_denoms hm
  rw [prop32Part2Term_def, specBlock2Term_def]
  have hmcast : (((2 * m : ℕ) : ℝ) / 2 : ℝ) = (m : ℝ) := by push_cast; ring
  rw [hmcast, hz]
  have hneg1 : (-1 : ℂ) ^ k = cexp (-π * I * (-(k : ℂ))) := by
    rw [show -π * I * (-(k : ℂ)) = (k : ℂ) * (π * I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have h_phase :
      cexp (π * I * m / (2 * m + 1)) *
          cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) * ((2 * p + 1) * τ - 1)) *
          cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ - 1)) =
        (-1 : ℂ) ^ k *
          cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) * ((2 * p + 1) * τ)) *
          cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ)) := by
    rw [hneg1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine cexp_eq_cexp_of_add_int (-(m : ℤ) * j + (m : ℤ) * r) ?_
    push_cast
    field_simp [hm1, hm2]
    ring
  have h_exp :
      cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
            ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + k) ^ 2) / (4 * m))) *
          cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) * ((2 * p + 1) * τ)) *
          cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ)) =
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
            ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) + k + 2 * m * p) ^ 2) /
            (4 * m))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hm0, hm1, hm2]
    ring
  calc
    cexp (π * I * m / (2 * m + 1)) *
        cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
        ((-1 : ℂ) ^ j * cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
            ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + k) ^ 2) / (4 * m))) *
          cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) * ((2 * p + 1) * τ - 1)) *
          cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ - 1)) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)))
      = (-1 : ℂ) ^ j *
          (cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
            cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
              ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) ^ 2)) *
            cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + k) ^ 2) / (4 * m)))) *
          (cexp (π * I * m / (2 * m + 1)) *
            cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) *
              ((2 * p + 1) * τ - 1)) *
            cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ - 1))) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by ring
    _ = _ := by rw [h_phase]; calc
          _ = (-1 : ℂ) ^ k * (-1 : ℂ) ^ j *
              (cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
                cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
                  ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) ^ 2)) *
                cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + k) ^ 2) / (4 * m))) *
                cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) *
                  ((2 * p + 1) * τ)) *
                cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ))) *
              (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by ring
          _ = _ := by rw [h_exp]; ring

private lemma prop32Part1Term_sub_one_eq {m : ℕ} (hm : 0 < m) (p : ℤ) (τ z1 z2 : ℂ)
    (hz : z1 - z2 = (2 * p + 1) * τ - 1) (j r k : ℤ) :
    cexp (π * I * m / (2 * m + 1)) *
        cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
        prop32Part1Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        specBlock1Term (-1) m p τ (z1 + z2) j r k := by
  have h := prop32Part2Term_sub_one_eq hm p τ z1 z2 hz j r (-k)
  have hterm1 : prop32Part2Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r (-k) =
      prop32Part1Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k := by
    simp only [prop32Part2Term_def, prop32Part1Term_def, Int.cast_neg, neg_neg, sub_eq_add_neg,
      add_comm (thetaPlus (-k : ℝ) _ τ (z1 + z2))]
  have hpow : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hterm2 : specBlock2Term (-1) m p τ (z1 + z2) j r (-k) =
      specBlock1Term (-1) m p τ (z1 + z2) j r k := by
    simp only [specBlock2Term_def, specBlock1Term_def, Int.cast_neg, neg_neg, sub_eq_add_neg,
      add_comm (thetaPlus (-k : ℝ) _ τ (z1 + z2)), hpow]
  rwa [hterm1, hterm2] at h

private lemma prop32Part2Term_zero_eq {m : ℕ} (hm : 0 < m) (p : ℤ) (τ z1 z2 : ℂ)
    (hz : z1 - z2 = (2 * p + 1) * τ) (j r k : ℤ) :
    cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
        prop32Part2Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        specBlock2Term 1 m p τ (z1 + z2) j r k := by
  obtain ⟨hm0, hm1, hm2⟩ := spec_nz_denoms hm
  rw [prop32Part2Term_def, specBlock2Term_def]
  have hmcast : (((2 * m : ℕ) : ℝ) / 2 : ℝ) = (m : ℝ) := by push_cast; ring
  rw [hmcast, hz, one_zpow, one_mul]
  have h_exp :
      cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
            ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + k) ^ 2) / (4 * m))) *
          cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) * ((2 * p + 1) * τ)) *
          cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ)) =
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
            ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) + k + 2 * m * p) ^ 2) /
            (4 * m))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hm0, hm1, hm2]
    ring
  calc
    cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
        ((-1 : ℂ) ^ j * cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
            ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + k) ^ 2) / (4 * m))) *
          cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) * ((2 * p + 1) * τ)) *
          cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ)) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)))
      = (-1 : ℂ) ^ j *
          (cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
            cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
              ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) ^ 2)) *
            cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + k) ^ 2) / (4 * m))) *
            cexp (2 * π * I * m * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) *
              ((2 * p + 1) * τ)) *
            cexp (-π * I * (2 * (m : ℂ) * r + k) * ((2 * p + 1) * τ))) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by ring
    _ = _ := by rw [h_exp]; ring

private lemma prop32Part1Term_zero_eq {m : ℕ} (hm : 0 < m) (p : ℤ) (τ z1 z2 : ℂ)
    (hz : z1 - z2 = (2 * p + 1) * τ) (j r k : ℤ) :
    cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
        prop32Part1Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        specBlock1Term 1 m p τ (z1 + z2) j r k := by
  have h := prop32Part2Term_zero_eq hm p τ z1 z2 hz j r (-k)
  have hterm1 : prop32Part2Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r (-k) =
      prop32Part1Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k := by
    simp only [prop32Part2Term_def, prop32Part1Term_def, Int.cast_neg, neg_neg, sub_eq_add_neg,
      add_comm (thetaPlus (-k : ℝ) _ τ (z1 + z2))]
  have hterm2 : specBlock2Term 1 m p τ (z1 + z2) j r (-k) =
      specBlock1Term 1 m p τ (z1 + z2) j r k := by
    simp only [specBlock2Term_def, specBlock1Term_def, Int.cast_neg, neg_neg, sub_eq_add_neg,
      add_comm (thetaPlus (-k : ℝ) _ τ (z1 + z2)), one_zpow]
  rwa [hterm1, hterm2] at h

private lemma r0_exponent_eq {m : ℕ} (hm : 0 < m) (p k : ℤ) :
    ((m : ℂ) / 4 * (2 * p + 1) ^ 2) -
        ((2 * (m : ℂ) * ((0 : ℤ) + 1 / 2) - k + 2 * m * p) ^ 2) / (4 * m) =
      -(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm0]
  ring

private lemma specBlock1_r0_eq {m : ℕ} (hm : 0 < m) (eps : ℂ) (p : ℤ) (τ z : ℂ) :
    cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        (∑' j : ℤ, ∑ k ∈ Finset.Icc (0 : ℤ) m, specBlock1Term eps m p τ z j 0 k) =
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        ∑ k ∈ Finset.Icc (0 : ℤ) m, eps ^ k *
          cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1))) *
          (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
  have hterm : ∀ j : ℤ,
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (∑ k ∈ Finset.Icc (0 : ℤ) m, specBlock1Term eps m p τ z j 0 k) =
        thetaMinusTerm (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 j *
          ∑ k ∈ Finset.Icc (0 : ℤ) m, eps ^ k *
            cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
    intro j
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [specBlock1Term_def, ← thetaMinus_shift_r0_eq m p τ j]
    have hexp : cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((0 : ℤ) + 1 / 2) - k +
            2 * m * p) ^ 2) / (4 * m))) =
        cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1))) := by
      rw [← Complex.exp_add, ← mul_add, neg_div, ← sub_eq_add_neg, r0_exponent_eq hm p k]
    calc
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (eps ^ k * (-1 : ℂ) ^ j * cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
              ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
            cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((0 : ℤ) + 1 / 2) - k +
              2 * m * p) ^ 2) / (4 * m))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z))
        = ((-1 : ℂ) ^ j * cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
              ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2))) *
            (eps ^ k * (cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
              cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((0 : ℤ) + 1 / 2) - k +
                2 * m * p) ^ 2) / (4 * m)))) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) := by ring
      _ = _ := by rw [hexp]
  rw [← tsum_mul_left, tsum_congr hterm, thetaMinus_def, ← tsum_mul_right]

private lemma specBlock1_summable_r0 (m : ℕ) (eps : ℂ) (p : ℤ) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun j : ℤ ↦ ∑ k ∈ Finset.Icc (0 : ℤ) m, specBlock1Term eps m p τ z j 0 k := by
  let S : ℂ := ∑ k ∈ Finset.Icc (0 : ℤ) m, eps ^ k *
    cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((0 : ℤ) + 1 / 2) - k +
      2 * m * p) ^ 2) / (4 * m))) * (thetaPlus k m τ z + thetaPlus (-k) m τ z)
  refine (summable_r0_block m p hτ S).congr fun j ↦ ?_
  dsimp only [S]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [specBlock1Term_def]
  ring

private lemma summable_specBlock2_of_eq {m : ℕ} (hm : 0 < m) (eps : ℂ) (p : ℤ) {τ : ℂ}
    (hτ : 0 < τ.im) (z z1 z2 pre : ℂ) (hzs : z1 + z2 = z)
    (hterm : ∀ j r k, pre * prop32Part2Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        specBlock2Term eps m p τ (z1 + z2) j r k) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Ico (0 : ℤ) j,
          ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term eps m p τ z j r k) -
        ∑ r ∈ Finset.Ico j (0 : ℤ),
          ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term eps m p τ z j r k := by
  have hM : 0 < 2 * m := by omega
  have hbase := (summable_prop32Part2 hM hτ z1 z2).mul_left
    (cexp (2 * π * I * τ * (-((m : ℂ) / 4 * (2 * p + 1) ^ 2))) * pre)
  refine hbase.congr fun j ↦ ?_
  have hfac :
      cexp (2 * π * I * τ * (-((m : ℂ) / 4 * (2 * p + 1) ^ 2))) *
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) = 1 := by
    rw [← Complex.exp_add, ← mul_add, neg_add_cancel, mul_zero, Complex.exp_zero]
  have hm_eq : (((2 * m : ℕ) + 1) / 2 : ℕ) = m := by omega
  rw [hm_eq, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc (cexp (2 * π * I * τ * (-((m : ℂ) / 4 * (2 * p + 1) ^ 2)))),
      hterm j r k, hzs, ← mul_assoc, hfac, one_mul]

private lemma summable_specBlock1_of_eq {m : ℕ} (hm : 0 < m) (eps : ℂ) (p : ℤ) {τ : ℂ}
    (hτ : 0 < τ.im) (z z1 z2 pre : ℂ) (hzs : z1 + z2 = z)
    (hterm : ∀ j r k, pre * prop32Part1Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        specBlock1Term eps m p τ (z1 + z2) j r k) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Icc (0 : ℤ) j,
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ),
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k := by
  have hM : 0 < 2 * m := by omega
  have hbase := (summable_prop32Part1 hM hτ z1 z2).mul_left
    (cexp (2 * π * I * τ * (-((m : ℂ) / 4 * (2 * p + 1) ^ 2))) * pre)
  have hbase' : Summable fun j : ℤ ↦
      ((∑ r ∈ Finset.Icc (0 : ℤ) j,
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ),
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
      ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j 0 k := by
    refine hbase.congr fun j ↦ ?_
    have hfac :
        cexp (2 * π * I * τ * (-((m : ℂ) / 4 * (2 * p + 1) ^ 2))) *
          cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) = 1 := by
      rw [← Complex.exp_add, ← mul_add, neg_add_cancel, mul_zero, Complex.exp_zero]
    have hm_eq : ((2 * m / 2 : ℕ) : ℤ) = (m : ℤ) := by omega
    rw [hm_eq, finset_Ioc_sub_shift (fun r ↦ ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ),
        specBlock1Term eps m p τ z j r k) j |>.symm, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc (cexp (2 * π * I * τ * (-((m : ℂ) / 4 * (2 * p + 1) ^ 2)))),
        hterm j r k, hzs, ← mul_assoc, hfac, one_mul]
  simpa using hbase'.add (specBlock1_summable_r0 m eps p hτ z)

/-! ### Outer summability of `specBlock2Term` and `specBlock1Term` -/

/-- Outer $j$-summability of the strict specialization block ($0 < k < m$) in Sections 4, 7, 9. -/
theorem summable_specBlock2 {m : ℕ} (hm : 0 < m) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Ico (0 : ℤ) j,
          ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k) -
        ∑ r ∈ Finset.Ico j (0 : ℤ),
          ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k :=
  let z1 : ℂ := z / 2 + τ / 2 - 1 / 2 + p * τ
  let z2 : ℂ := z / 2 - τ / 2 + 1 / 2 - p * τ
  let pre : ℂ := cexp (π * I * m / (2 * m + 1)) *
    cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2))
  summable_specBlock2_of_eq hm (-1) p hτ z z1 z2 pre (by dsimp [z1, z2]; ring)
    (prop32Part2Term_sub_one_eq hm p τ z1 z2 (by dsimp [z1, z2]; ring))

/-- Outer $j$-summability of the strict specialization block for $\varepsilon = 1$. -/
theorem summable_specBlock2_one {m : ℕ} (hm : 0 < m) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Ico (0 : ℤ) j,
          ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k) -
        ∑ r ∈ Finset.Ico j (0 : ℤ),
          ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k :=
  let z1 : ℂ := z / 2 + τ / 2 + p * τ
  let z2 : ℂ := z / 2 - τ / 2 - p * τ
  let pre : ℂ := cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2))
  summable_specBlock2_of_eq hm 1 p hτ z z1 z2 pre (by dsimp [z1, z2]; ring)
    (prop32Part2Term_zero_eq hm p τ z1 z2 (by dsimp [z1, z2]; ring))

/-- Outer $j$-summability of the inclusive specialization block ($0 \le k \le m$) for
$\varepsilon = -1$. -/
theorem summable_specBlock1 {m : ℕ} (hm : 0 < m) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Icc (0 : ℤ) j,
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ),
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k :=
  let z1 : ℂ := z / 2 + τ / 2 - 1 / 2 + p * τ
  let z2 : ℂ := z / 2 - τ / 2 + 1 / 2 - p * τ
  let pre : ℂ := cexp (π * I * m / (2 * m + 1)) *
    cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2))
  summable_specBlock1_of_eq hm (-1) p hτ z z1 z2 pre (by dsimp [z1, z2]; ring)
    (prop32Part1Term_sub_one_eq hm p τ z1 z2 (by dsimp [z1, z2]; ring))

/-- Outer $j$-summability of the inclusive specialization block ($0 \le k \le m$) for
$\varepsilon = 1$. -/
theorem summable_specBlock1_one {m : ℕ} (hm : 0 < m) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Icc (0 : ℤ) j,
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ),
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k :=
  let z1 : ℂ := z / 2 + τ / 2 + p * τ
  let z2 : ℂ := z / 2 - τ / 2 - p * τ
  let pre : ℂ := cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2))
  summable_specBlock1_of_eq hm 1 p hτ z z1 z2 pre (by dsimp [z1, z2]; ring)
    (prop32Part1Term_zero_eq hm p τ z1 z2 (by dsimp [z1, z2]; ring))

private lemma specBlock2_pre_eq {m : ℕ} (eps : ℂ) (p : ℤ) (τ z z1 z2 pre : ℂ)
    (hzs : z1 + z2 = z)
    (hterm : ∀ j r k, pre * prop32Part2Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        specBlock2Term eps m p τ (z1 + z2) j r k) :
    pre * (∑' j : ℤ,
        ((∑ r ∈ Finset.Ico (0 : ℤ) j,
            ∑ s ∈ Finset.Ioo (0 : ℤ) (((2 * m + 1) / 2 : ℕ) : ℤ),
              prop32Part2Term (m : ℝ) τ z1 z2 j r s) -
          ∑ r ∈ Finset.Ico j (0 : ℤ),
            ∑ s ∈ Finset.Ioo (0 : ℤ) (((2 * m + 1) / 2 : ℕ) : ℤ),
              prop32Part2Term (m : ℝ) τ z1 z2 j r s)) =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term eps m p τ z j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term eps m p τ z j r k)) := by
  have hm_eq : (((2 * m : ℕ) + 1) / 2 : ℕ) = m := by omega
  have hMcast : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [hm_eq, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [hMcast, hzs] using hterm j r k

private lemma specBlock1_pre_eq {m : ℕ} (hm : 0 < m) (eps : ℂ) (p : ℤ) {τ z : ℂ}
    (hτ : 0 < τ.im) (z1 z2 pre : ℂ) (hzs : z1 + z2 = z)
    (hsumm : Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Icc (0 : ℤ) j,
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ),
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k)
    (hterm : ∀ j r k, pre * prop32Part1Term ((2 * m : ℕ) / 2 : ℝ) τ z1 z2 j r k =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        specBlock1Term eps m p τ (z1 + z2) j r k) :
    pre * (∑' j : ℤ,
        ((∑ r ∈ Finset.Ioc (0 : ℤ) j,
            ∑ s ∈ Finset.Icc (0 : ℤ) ((2 * m / 2 : ℕ) : ℤ),
              prop32Part1Term (m : ℝ) τ z1 z2 j r s) -
          ∑ r ∈ Finset.Ioc j (0 : ℤ),
            ∑ s ∈ Finset.Icc (0 : ℤ) ((2 * m / 2 : ℕ) : ℤ),
              prop32Part1Term (m : ℝ) τ z1 z2 j r s)) =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j,
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ),
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k)) -
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), eps ^ k *
            cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
  have hm_eq : ((2 * m / 2 : ℕ) : ℤ) = (m : ℤ) := by omega
  have hMcast : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have hsplit_sum :
      (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j,
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ),
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k)) -
        (∑' j : ℤ, ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j 0 k) =
      ∑' j : ℤ,
        (((∑ r ∈ Finset.Icc (0 : ℤ) j,
            ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ),
            ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j 0 k) :=
    (hsumm.tsum_sub (specBlock1_summable_r0 m eps p hτ z)).symm
  have hcongr :
      pre * (∑' j : ℤ,
          ((∑ r ∈ Finset.Ioc (0 : ℤ) j,
              ∑ s ∈ Finset.Icc (0 : ℤ) ((2 * m / 2 : ℕ) : ℤ),
                prop32Part1Term (m : ℝ) τ z1 z2 j r s) -
            ∑ r ∈ Finset.Ioc j (0 : ℤ),
              ∑ s ∈ Finset.Icc (0 : ℤ) ((2 * m / 2 : ℕ) : ℤ),
                prop32Part1Term (m : ℝ) τ z1 z2 j r s)) =
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          ∑' j : ℤ,
            (((∑ r ∈ Finset.Icc (0 : ℤ) j,
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j 0 k) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [hm_eq, finset_Ioc_sub_shift (fun r ↦ ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ),
        specBlock1Term eps m p τ z j r k) j |>.symm,
      mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simpa [hMcast, hzs] using hterm j r k
  rw [hcongr, ← hsplit_sum, mul_sub, specBlock1_r0_eq hm eps p τ z]

/-! ### Lemmas 4.1 and 4.2 -/

/-- **Lemma 4.1** (`\label{m1:lemma:2022-918a}`, Eq. `\label{m1:eqn:2022-918a}`, repaired):
for $m \in \mathbb{N}_+$, $p \in \mathbb{Z}$, $\mathrm{Im}\,\tau > 0$, and
$\theta_{0, \frac12}(\tau, z) \neq 0$, evaluating Proposition 3.2 at
$z_1 = \frac{z+\tau-1}{2} + p\tau$, $z_2 = \frac{z-\tau+1}{2} - p\tau$ yields the repaired
expansion with $[\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}](\tau, z)$ on the right-hand
side. -/
theorem lemma_4_1 {m : ℕ} (hm : 0 < m) (p : ℤ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        phiAst 1 m 0 τ (z / 2 + τ / 2 - 1 / 2 + p * τ) (z / 2 - τ / 2 + 1 / 2 - p * τ) 0 =
      cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (ModularForm.eta τ ^ 3 / thetaPlus 0 (1 / 2) τ z) *
          (thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) -
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Ico (0 : ℤ) j,
                ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k) -
              ∑ r ∈ Finset.Ico j (0 : ℤ),
                ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k)) -
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Icc (0 : ℤ) j,
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k)) +
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), (-1 : ℂ) ^ k *
            cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
  let z1 : ℂ := z / 2 + τ / 2 - 1 / 2 + p * τ
  let z2 : ℂ := z / 2 - τ / 2 + 1 / 2 - p * τ
  have hz1_eq : z1 = z / 2 + ((2 * (p : ℂ) + 1) * τ - 1) / 2 := by dsimp [z1]; ring
  have hz2_eq : z2 = z / 2 - ((2 * (p : ℂ) + 1) * τ - 1) / 2 := by dsimp [z2]; ring
  have hv1 : vartheta11 τ z1 ≠ 0 := by
    rw [hz1_eq, vartheta11_half_add_sub_one p τ z]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hz
  have hv2 : vartheta11 τ z2 ≠ 0 := by
    rw [hz2_eq, vartheta11_half_sub_sub_one p τ z]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) hz
  have hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hv1 ((vartheta11_eq_zero_iff hτ z1).mpr h)
  have hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hv2 ((vartheta11_eq_zero_iff hτ z2).mpr h)
  have hM : 0 < 2 * m := by omega
  have hsplit := thetaMinus_mul_phiAst_eq_split hM hτ hz1 hz2
  have hzdiff : z1 - z2 = (2 * p + 1) * τ - 1 := by dsimp [z1, z2]; ring
  have hzsum : z1 + z2 = z := by dsimp [z1, z2]; ring
  obtain ⟨hm0, hm1, hm2⟩ := spec_nz_denoms hm
  let pre : ℂ := cexp (π * I * m / (2 * m + 1)) *
    cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2))
  have h32 := congrArg (pre * ·) hsplit
  have hMcast : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hMcast] at h32
  have hlhs : pre * (thetaMinus (1 / 2) ((m : ℝ) + 1 / 2) τ
        ((m : ℝ) * (z1 - z2) / ((m : ℝ) + 1 / 2)) * phiAst 1 m 0 τ z1 z2 0) =
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        phiAst 1 m 0 τ z1 z2 0 := by
    rw [show ((m : ℝ) : ℂ) * (z1 - z2) / (((m : ℝ) : ℂ) + 1 / 2) =
        ((((m : ℝ) * (2 * p + 1) : ℝ) * τ - m) / ((m : ℝ) + 1 / 2)) by
      rw [hzdiff]; push_cast; ring, thetaMinus_shift_half_nat_sub_one m p τ]
    dsimp only [pre]
    have hexp1 : cexp (π * I * m / (2 * m + 1)) * cexp (-(π * I * m / (2 * m + 1))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexp2 :
        cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (-((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2)) = 1 := by
      rw [← Complex.exp_add, ← mul_add]
      have h0 : (m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2 +
          -((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2 = 0 := by ring
      rw [h0, mul_zero, Complex.exp_zero]
    calc
      (cexp (π * I * m / (2 * m + 1)) *
          cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2))) *
          (cexp (-(π * I * m / (2 * m + 1))) *
            cexp (2 * π * I * τ * (-((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2)) *
            thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
            phiAst 1 m 0 τ z1 z2 0)
        = (cexp (π * I * m / (2 * m + 1)) * cexp (-(π * I * m / (2 * m + 1)))) *
            (cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
              cexp (2 * π * I * τ * (-((m : ℂ) ^ 2 / (2 * (2 * m + 1))) *
                (2 * p + 1) ^ 2))) *
            (thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
              phiAst 1 m 0 τ z1 z2 0) := by ring
      _ = _ := by rw [hexp1, hexp2, one_mul, one_mul]
  have hI :
      pre * (I * ModularForm.eta τ ^ 3 *
          (-(thetaMinus (-(1 / 2)) ((m : ℝ) + 1 / 2) τ
              (z1 + z2 + (z1 - z2) / (2 * ((m : ℝ) : ℂ) + 1)) / vartheta11 τ z1) +
            thetaMinus (1 / 2) ((m : ℝ) + 1 / 2) τ
              (z1 + z2 - (z1 - z2) / (2 * ((m : ℝ) : ℂ) + 1)) / vartheta11 τ z2)) =
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (ModularForm.eta τ ^ 3 / thetaPlus 0 (1 / 2) τ z) *
          (thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
    rw [Complex.ofReal_natCast, hzsum, hzdiff]
    have ht1 := thetaMinus_neg_half_shift_add_sub_one (m := (m : ℝ)) (by positivity) p τ z
    have ht2 := thetaMinus_half_shift_sub_sub_one (m := (m : ℝ)) (by positivity) p τ z
    have hv1' := vartheta11_half_add_sub_one p τ z
    have hv2' := vartheta11_half_sub_sub_one p τ z
    rw [← hz1_eq] at hv1'
    rw [← hz2_eq] at hv2'
    push_cast at ht1 ht2 hv1' hv2'
    rw [ht1, ht2, hv1', hv2']
    have hphase : I * (cexp (π * I * m / (2 * m + 1)) * cexp (π * I / (2 * (2 * m + 1)))) = -1 := by
      rw [← Complex.exp_add]
      have hex : π * I * m / (2 * m + 1) + π * I / (2 * (2 * m + 1)) = π / 2 * I := by
        have hm2' : 2 * (2 * (m : ℂ) + 1) ≠ 0 := mul_ne_zero two_ne_zero hm2
        rw [div_add_div _ _ hm2 hm2', div_eq_iff (mul_ne_zero hm2 hm2')]
        ring
      rw [hex, Complex.exp_pi_div_two_mul_I, I_mul_I]
    have hq_exp :
        cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 / (16 * ((m : ℂ) + 1 / 2))))) /
          cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) =
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      field_simp [hm1, hm2]
      ring
    have he1 : cexp (-(π * I / 2 * (2 * p + 1) * z)) ≠ 0 := Complex.exp_ne_zero _
    have he2 : cexp (π * I / 2 * (2 * p + 1) * z) ≠ 0 := Complex.exp_ne_zero _
    have hqe : cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) ≠ 0 :=
      Complex.exp_ne_zero _
    dsimp only [pre]
    calc
      cexp (π * I * m / (2 * m + 1)) *
          cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          (I * ModularForm.eta τ ^ 3 * (-(cexp (π * I / (2 * (2 * m + 1))) *
              cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 / (16 * ((m : ℂ) + 1 / 2))))) *
              cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaPlus p ((m : ℝ) + 1 / 2) τ z /
              (cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
                cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaPlus 0 (1 / 2) τ z)) +
            cexp (π * I / (2 * (2 * m + 1))) *
              cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 / (16 * ((m : ℂ) + 1 / 2))))) *
              cexp (π * I / 2 * (2 * p + 1) * z) * thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z /
              (-cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
                cexp (π * I / 2 * (2 * p + 1) * z) * thetaPlus 0 (1 / 2) τ z)))
        = -(I * (cexp (π * I * m / (2 * m + 1)) * cexp (π * I / (2 * (2 * m + 1))))) *
            (cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
              cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 / (16 * ((m : ℂ) + 1 / 2))))) /
              cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2))) *
            (ModularForm.eta τ ^ 3 / thetaPlus 0 (1 / 2) τ z) *
            (thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
          field_simp [he1, he2, hqe, hz]
          ring
      _ = _ := by rw [hphase, hq_exp]; ring
  have hB2 := specBlock2_pre_eq (-1) p τ z z1 z2 pre hzsum
    (prop32Part2Term_sub_one_eq hm p τ z1 z2 hzdiff)
  have hB1 := specBlock1_pre_eq hm (-1) p hτ z1 z2 pre hzsum (summable_specBlock1 hm p hτ z)
    (prop32Part1Term_sub_one_eq hm p τ z1 z2 hzdiff)
  rw [hlhs, mul_sub, mul_sub, hI, hB2, hB1] at h32
  rw [h32]
  ring

/-- **Lemma 4.2** (`\label{m1:lemma:2022-918b}`, Eq. `\label{m1:eqn:2022-918d}`, repaired):
for $m \in \mathbb{N}_+$, $p \in \mathbb{Z}$, $\mathrm{Im}\,\tau > 0$, and
$\theta_{0, \frac12}^{(-)}(\tau, z) \neq 0$, evaluating Proposition 3.2 at
$z_1 = \frac{z+\tau}{2} + p\tau$, $z_2 = \frac{z-\tau}{2} - p\tau$ yields the repaired
expansion with $z/2 - \tau/2 - p\tau$ on the left-hand side and
$[\theta_{p, m+\frac12}^{(-)} + \theta_{-p, m+\frac12}^{(-)}](\tau, z)$ on the right-hand side. -/
theorem lemma_4_2 {m : ℕ} (hm : 0 < m) (p : ℤ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) τ z ≠ 0) :
    thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        phiAst 1 m 0 τ (z / 2 + τ / 2 + p * τ) (z / 2 - τ / 2 - p * τ) 0 =
      (-1 : ℂ) ^ p * cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
          (thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) -
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Ico (0 : ℤ) j,
                ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k) -
              ∑ r ∈ Finset.Ico j (0 : ℤ),
                ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k)) -
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Icc (0 : ℤ) j,
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k)) +
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ),
            cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
  let z1 : ℂ := z / 2 + τ / 2 + p * τ
  let z2 : ℂ := z / 2 - τ / 2 - p * τ
  have hz1_eq : z1 = z / 2 + ((p : ℂ) + 1 / 2) * τ := by dsimp [z1]; ring
  have hz2_eq : z2 = z / 2 - ((p : ℂ) + 1 / 2) * τ := by dsimp [z2]; ring
  have hv1 : vartheta11 τ z1 ≠ 0 := by
    rw [hz1_eq, vartheta11_half_add_shift p τ z]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (zpow_ne_zero p (by norm_num))) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) hz
  have hv2 : vartheta11 τ z2 ≠ 0 := by
    rw [hz2_eq, vartheta11_half_sub_shift p τ z]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero
      (zpow_ne_zero p (by norm_num))) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) hz
  have hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hv1 ((vartheta11_eq_zero_iff hτ z1).mpr h)
  have hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hv2 ((vartheta11_eq_zero_iff hτ z2).mpr h)
  have hM : 0 < 2 * m := by omega
  have hsplit := thetaMinus_mul_phiAst_eq_split hM hτ hz1 hz2
  have hzdiff : z1 - z2 = (2 * p + 1) * τ := by dsimp [z1, z2]; ring
  have hzsum : z1 + z2 = z := by dsimp [z1, z2]; ring
  obtain ⟨hm0, hm1, hm2⟩ := spec_nz_denoms hm
  let pre : ℂ := cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2))
  have h32 := congrArg (pre * ·) hsplit
  have hMcast : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hMcast] at h32
  have hlhs : pre * (thetaMinus (1 / 2) ((m : ℝ) + 1 / 2) τ
        ((m : ℝ) * (z1 - z2) / ((m : ℝ) + 1 / 2)) * phiAst 1 m 0 τ z1 z2 0) =
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        phiAst 1 m 0 τ z1 z2 0 := by
    rw [show ((m : ℝ) : ℂ) * (z1 - z2) / (((m : ℝ) : ℂ) + 1 / 2) =
        ((((m : ℝ) * (2 * p + 1) : ℝ) * τ) / ((m : ℝ) + 1 / 2)) by
      rw [hzdiff]; push_cast; ring, thetaMinus_shift_half_nat m p τ]
    dsimp only [pre]
    have hexp2 :
        cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (-((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2)) = 1 := by
      rw [← Complex.exp_add, ← mul_add]
      have h0 : (m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2 +
          -((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2 = 0 := by ring
      rw [h0, mul_zero, Complex.exp_zero]
    calc
      cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          (cexp (2 * π * I * τ * (-((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2)) *
            thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
            phiAst 1 m 0 τ z1 z2 0)
        = (cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
            cexp (2 * π * I * τ * (-((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2))) *
            (thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
              phiAst 1 m 0 τ z1 z2 0) := by ring
      _ = _ := by rw [hexp2, one_mul]
  have hI :
      pre * (I * ModularForm.eta τ ^ 3 *
          (-(thetaMinus (-(1 / 2)) ((m : ℝ) + 1 / 2) τ
              (z1 + z2 + (z1 - z2) / (2 * ((m : ℝ) : ℂ) + 1)) / vartheta11 τ z1) +
            thetaMinus (1 / 2) ((m : ℝ) + 1 / 2) τ
              (z1 + z2 - (z1 - z2) / (2 * ((m : ℝ) : ℂ) + 1)) / vartheta11 τ z2)) =
        (-1 : ℂ) ^ p * cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
          (thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
    rw [Complex.ofReal_natCast, hzsum, hzdiff]
    have ht1 := thetaMinus_neg_half_shift_add (m := (m : ℝ)) (by positivity) p τ z
    have ht2 := thetaMinus_half_shift_sub (m := (m : ℝ)) (by positivity) p τ z
    have hv1' := vartheta11_half_add_shift p τ z
    have hv2' := vartheta11_half_sub_shift p τ z
    rw [← hz1_eq] at hv1'
    rw [← hz2_eq] at hv2'
    push_cast at ht1 ht2 hv1' hv2'
    rw [ht1, ht2, hv1', hv2']
    have hq_exp :
        cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 / (16 * ((m : ℂ) + 1 / 2))))) /
          cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) =
        cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      field_simp [hm1, hm2]
      ring
    have he1 : cexp (-(π * I / 2 * (2 * p + 1) * z)) ≠ 0 := Complex.exp_ne_zero _
    have he2 : cexp (π * I / 2 * (2 * p + 1) * z) ≠ 0 := Complex.exp_ne_zero _
    have hqe : cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hp_nz : (-1 : ℂ) ^ p ≠ 0 := zpow_ne_zero p (by norm_num)
    have hpm : (-1 : ℂ) ^ p * ((-1 : ℂ) ^ p)⁻¹ = 1 := mul_inv_cancel₀ hp_nz
    dsimp only [pre]
    calc
      cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
          (I * ModularForm.eta τ ^ 3 * (-(cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 /
                (16 * ((m : ℂ) + 1 / 2))))) * cexp (-(π * I / 2 * (2 * p + 1) * z)) *
              thetaMinus p ((m : ℝ) + 1 / 2) τ z /
              (-I * (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
                cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaMinus 0 (1 / 2) τ z)) +
            cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 / (16 * ((m : ℂ) + 1 / 2))))) *
              cexp (π * I / 2 * (2 * p + 1) * z) * thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z /
              (I * (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
                cexp (π * I / 2 * (2 * p + 1) * z) * thetaMinus 0 (1 / 2) τ z)))
        = (-1 : ℂ) ^ p * (((-1 : ℂ) ^ p)⁻¹ * ((-1 : ℂ) ^ p)⁻¹) * (-(I * I)) *
            (cexp (2 * π * I * τ * ((m : ℂ) ^ 2 / (2 * (2 * m + 1)) * (2 * p + 1) ^ 2)) *
              cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 / (16 * ((m : ℂ) + 1 / 2))))) /
              cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2))) *
            (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
            (thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
          field_simp [he1, he2, hqe, hz, I_ne_zero, hp_nz]
          ring_nf
          rw [I_sq]
          ring
      _ = _ := by
          have hpp : (-1 : ℂ) ^ p * (((-1 : ℂ) ^ p)⁻¹ * ((-1 : ℂ) ^ p)⁻¹) = (-1 : ℂ) ^ p := by
            have hsq : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
              rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show p + p = 2 * p by ring,
                zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
            calc
              (-1 : ℂ) ^ p * (((-1 : ℂ) ^ p)⁻¹ * ((-1 : ℂ) ^ p)⁻¹)
                = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) * (-1 : ℂ) ^ p *
                    (((-1 : ℂ) ^ p)⁻¹ * ((-1 : ℂ) ^ p)⁻¹) := by rw [hsq, one_mul]
              _ = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ p * ((-1 : ℂ) ^ p)⁻¹) *
                    ((-1 : ℂ) ^ p * ((-1 : ℂ) ^ p)⁻¹) := by ring
              _ = (-1 : ℂ) ^ p := by rw [hpm, mul_one, mul_one]
          rw [hpp, I_mul_I, neg_neg, mul_one, hq_exp]
  have hB2 := specBlock2_pre_eq 1 p τ z z1 z2 pre hzsum
    (prop32Part2Term_zero_eq hm p τ z1 z2 hzdiff)
  have hB1 := specBlock1_pre_eq hm 1 p hτ z1 z2 pre hzsum (summable_specBlock1_one hm p hτ z)
    (prop32Part1Term_zero_eq hm p τ z1 z2 hzdiff)
  simp only [one_zpow, one_mul] at hB1
  rw [hlhs, mul_sub, mul_sub, hI, hB2, hB1] at h32
  rw [h32]
  ring

end Papers.arxiv_2210_02280
