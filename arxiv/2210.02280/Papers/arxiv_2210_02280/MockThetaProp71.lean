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

public import Papers.arxiv_2210_02280.MockThetaSpecializations
public import Papers.arxiv_2210_02280.MockThetaZwegersShift

/-!
# Specializations of $\widetilde{\Phi}^{[m,0]\,\ast}$ (Section 7)

This module formalizes Section 7 of Minoru Wakimoto, *Mock theta functions and indefinite modular
forms II* (`arXiv:2210.02280v1`):

- **Proposition 7.1, part 1** (`\label{m1:prop:2022-921b}`, Eq. `\label{m1:eqn:2022-921b}`,
  repaired): explicit theta-quotient and indefinite double-sum expansion of
  $(-1)^p q^{-\frac{m}{4}} \theta_{p-m-\frac12, m+\frac12}^{(-)}(\tau, 0) \,
  \widetilde{\Phi}^{[m,0]\,\ast}(\tau, \frac{z+\tau-1}{2}, \frac{z-\tau+1}{2}, 0)$.
- **Proposition 7.1, part 2** (`\label{m1:prop:2022-921b}`, Eq. `\label{m1:eqn:2022-921c}`,
  repaired): explicit theta-quotient and indefinite double-sum expansion of
  $(-1)^p q^{-\frac{m}{4}} \theta_{-p+m+\frac12, m+\frac12}^{(-)}(\tau, 0) \,
  \widetilde{\Phi}^{[m,0]\,\ast}(\tau, \frac{z+\tau}{2}, \frac{z-\tau}{2}, 0)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 7,
lines 3171--3980.

## Formalization Notes

Proposition 7.1 (`\label{m1:prop:2022-921b}`, lines 3194 and 3268) carries over the omitted
argument $(\tau, 0)$ from Lemmas 4.1--4.2 in $[\theta_{p, m+\frac12}^{(\pm)} +
\theta_{-p, m+\frac12}^{(\pm)}]$ instead of $(\tau, z)$. See `Papers/arxiv_2210_02280/Errata2.lean`
for compiling counterexamples on genuine carriers.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

private lemma prop_7_1_tail_combine {m : ℕ} (hm : 0 < m) (p : ℕ) (τ z eps : ℂ) :
    let th : ℂ := thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0
    th * (∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), eps ^ k *
        cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1) -
          (m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
        (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
      th * (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ),
        eps ^ k * cexp (2 * π * I * τ *
          (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4)) *
          (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
      th * (eps ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
        cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4))) *
        thetaPlus m m τ z) =
      -th * (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ),
        eps ^ k * cexp (2 * π * I * τ *
          (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
          (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
      eps ^ m * th * (∑ r ∈ Finset.Ioo (-(p : ℤ)) p,
        cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))) * thetaPlus m m τ z := by
  intro th
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_R : ((m : ℝ) + 1 / 2 : ℝ) ≠ 0 := by positivity
  have hIcc_k :
      (∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), eps ^ k *
          cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1) -
            (m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
        (∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ), eps ^ k *
            cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (m * (2 * (-(p : ℤ)) - 1) + k) ^ 2)) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z)) +
          2 * eps ^ m * cexp (2 * π * I * τ * (-(m : ℂ) * p ^ 2)) * thetaPlus m m τ z := by
    have hset : Finset.Icc (0 : ℤ) (m : ℤ) = insert (m : ℤ) (Finset.Ico (0 : ℤ) (m : ℤ)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have hm_th : thetaPlus (-(m : ℝ)) m τ z = thetaPlus m m τ z := by
      rw [show (-(m : ℝ)) = (m : ℝ) + 2 * (-1 : ℤ) * m by push_cast; ring]
      exact thetaPlus_shift_index (m : ℝ) (Nat.cast_ne_zero.mpr hm.ne') (-1) τ z
    have hm_exp : -(m : ℂ) ^ 2 / (4 * m) + (m : ℂ) / 2 * (2 * p + 1) -
        (m : ℂ) / 4 * (2 * p + 1) ^ 2 = -(m : ℂ) * p ^ 2 := by
      field_simp [hmC]; ring
    have hk_eq : ∀ k ∈ Finset.Ico (0 : ℤ) (m : ℤ),
        -(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1) - (m : ℂ) / 4 * (2 * p + 1) ^ 2 =
          -(1 : ℂ) / (4 * m) * (m * (2 * (-(p : ℤ)) - 1) + k) ^ 2 := fun k _ ↦ by
      push_cast; field_simp [hmC]; ring
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hk_eq k hk]]
    push_cast at hm_th ⊢
    rw [hm_th, hm_exp, zpow_natCast]
    ring
  have hIB :
      (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ),
          eps ^ k * cexp (2 * π * I * τ *
            (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4)) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
        (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ),
            eps ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) +
          (∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ), eps ^ k *
              cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (m * (2 * (-(p : ℤ)) - 1) + k) ^ 2)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) := by
    have hset : Finset.Icc (-(p : ℤ)) p = insert (-(p : ℤ)) (Finset.Ioc (-(p : ℤ)) p) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hrew : ∀ r k : ℤ,
        -(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4 =
          -(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2 := fun r k ↦ by
      field_simp [hmC]; ring
    simp_rw [hrew]
    rw [hset, Finset.sum_insert (by simp)]
    push_cast
    ring
  have hmm :
      th * (2 * eps ^ m * cexp (2 * π * I * τ * (-(m : ℂ) * p ^ 2)) * thetaPlus m m τ z) -
        th * (eps ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
          cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4))) *
          thetaPlus m m τ z) =
        -eps ^ m * th * (∑ r ∈ Finset.Ioo (-(p : ℤ)) p,
          cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))) * thetaPlus m m τ z := by
    have hexp_r : ∀ r : ℤ,
        -(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4 = -(m : ℂ) * r ^ 2 := fun r ↦ by
      ring
    simp_rw [hexp_r]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hth0 : th = 0 := by
        dsimp [th]
        simp only [Nat.cast_zero, mul_zero, zero_add]
        exact thetaMinus_self_zero hm_R τ
      rw [hth0]; ring
    · have hset : Finset.Icc (-(p : ℤ)) p =
          insert (-(p : ℤ)) (insert (p : ℤ) (Finset.Ioo (-(p : ℤ)) p)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
      have hne_neg : -(p : ℤ) ∉ insert (p : ℤ) (Finset.Ioo (-(p : ℤ)) p) := by
        simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [hset, Finset.sum_insert hne_neg, Finset.sum_insert (by simp)]
      push_cast
      rw [show -(m : ℂ) * (-(p : ℂ)) ^ 2 = -(m : ℂ) * (p : ℂ) ^ 2 by ring]
      ring
  rw [hIcc_k, hIB]
  linear_combination hmm

/-- **Proposition 7.1, part 1** (`\label{m1:prop:2022-921b}`, Eq. `\label{m1:eqn:2022-921b}`,
repaired with $(\tau, z)$ in the first term): for $m \in \mathbb{N}_+$, $p \in \mathbb{N}$,
$\mathrm{Im}\,\tau > 0$, and $\theta_{0, \frac12}(\tau, z) \neq 0$,
$$(-1)^p q^{-\frac{m}{4}} \theta_{p-m-\frac12, m+\frac12}^{(-)}(\tau, 0) \,
\widetilde{\Phi}^{[m,0]\,\ast}\Big(\tau, \frac{z+\tau-1}{2}, \frac{z-\tau+1}{2}, 0\Big) =
\cdots.$$ -/
theorem prop_7_1_part1 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
        phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) =
      (ModularForm.eta τ ^ 3 / thetaPlus 0 (1 / 2) τ z) *
          (thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k)) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j,
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ),
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k)) -
        (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
            (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) +
        2 * (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) *
          thetaPlus 0 m τ z -
        (-1 : ℂ) ^ (m + p) * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))) *
          thetaPlus m m τ z := by
  have h41 := lemma_4_1 hm p hτ hz
  have h61 := lemma_6_1 hm p hτ hz
  dsimp only at h61
  push_cast at h41
  rw [h61] at h41
  set scale : ℂ := cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * p + 1) ^ 2))
  have hscaled := congrArg (scale * ·) h41
  have hsc_pos : scale * cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) = 1 := by
    dsimp [scale]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hsc_61 : scale * cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) =
      cexp (2 * π * I * τ * (-(m : ℂ) / 4)) := by
    dsimp [scale]; rw [← Complex.exp_add]; congr 1; ring
  have hth_eq : (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 := by
    simpa [zpow_natCast] using thetaMinus_half_p_sub_eq m p τ
  set th : ℂ := thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0
  have htail := prop_7_1_tail_combine hm p τ z (-1)
  dsimp only at htail
  have hsplit_lhs :
      scale * (th * (cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) *
          (phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) +
            (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
                (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
                  (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
                  (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
              2 * (∑ r ∈ Finset.range p,
                  cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
              (-1 : ℂ) ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
                  cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
                thetaPlus m m τ z))) =
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) * th *
            phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) +
          th * (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
              (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4)) *
                (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
          2 * th * (∑ r ∈ Finset.range p,
              cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) * thetaPlus 0 m τ z +
          th * ((-1 : ℂ) ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
              cexp (2 * π * I * τ *
                (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4))) *
              thetaPlus m m τ z) := by
    rw [mul_left_comm scale th,
      ← mul_assoc scale (cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1)))), hsc_61]
    have hexp_a : ∀ (r : ℤ) (k : ℤ),
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            ((-1 : ℂ) ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
          (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4)) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := fun r k ↦ by
      rw [← mul_assoc (cexp _), ← mul_assoc (cexp _),
        mul_comm (cexp (2 * π * I * τ * (-(m : ℂ) / 4))) ((-1 : ℂ) ^ k),
        mul_assoc ((-1 : ℂ) ^ k), ← Complex.exp_add]
      congr 2; congr 1; ring
    have hexp_b : ∀ r : ℕ,
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1))) =
          cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := fun r ↦ by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp_c : ∀ r : ℤ,
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1))) =
          cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4)) :=
      fun r ↦ by rw [← Complex.exp_add]; congr 1; ring
    have hA :
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
              (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
                (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
          ∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
            (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hexp_a r k
    have hB :
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            (2 * (∑ r ∈ Finset.range p,
              cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z) =
          2 * (∑ r ∈ Finset.range p,
            cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) * thetaPlus 0 m τ z := by
      rw [← mul_assoc (cexp _), mul_left_comm (cexp _) 2, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun r _ ↦ hexp_b r
    have hC :
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            ((-1 : ℂ) ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
              cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
              thetaPlus m m τ z) =
          (-1 : ℂ) ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
            cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4))) *
            thetaPlus m m τ z := by
      rw [← mul_assoc (cexp _), mul_left_comm (cexp _) ((-1 : ℂ) ^ m), Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun r _ ↦ hexp_c r
    rw [mul_add (cexp (2 * π * I * τ * (-(m : ℂ) / 4))),
      mul_sub (cexp (2 * π * I * τ * (-(m : ℂ) / 4))),
      mul_add (cexp (2 * π * I * τ * (-(m : ℂ) / 4))), hA, hB, hC]
    ring
  have hsplit_rhs :
      scale * ((cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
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
                  ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k))) +
          th * (∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), (-1 : ℂ) ^ k *
            cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z))) =
        (ModularForm.eta τ ^ 3 / thetaPlus 0 (1 / 2) τ z) *
            (thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) -
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Ico (0 : ℤ) j,
                ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k) -
              ∑ r ∈ Finset.Ico j (0 : ℤ),
                ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k)) -
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Icc (0 : ℤ) j,
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k)) +
          th * (∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), (-1 : ℂ) ^ k *
            cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1) -
              (m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z)) := by
    rw [mul_add, mul_sub, mul_sub,
      mul_assoc (cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)))
        (ModularForm.eta τ ^ 3 / thetaPlus 0 (1 / 2) τ z),
      ← mul_assoc scale (cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2))),
      ← mul_assoc scale (cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2))),
      ← mul_assoc scale (cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2))),
      hsc_pos, one_mul, one_mul, one_mul]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [scale]
    rw [← mul_assoc (cexp _), ← mul_assoc (cexp _),
      mul_comm (cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * p + 1) ^ 2))) ((-1 : ℂ) ^ k),
      mul_assoc ((-1 : ℂ) ^ k), ← Complex.exp_add]
    congr 2; congr 1; ring
  change scale * (th * _) = scale * _ at hscaled
  rw [hsplit_lhs, hsplit_rhs] at hscaled
  have hth_lhs :
      (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
          thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
          phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) =
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) * th *
          phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) := by
    calc
      _ = cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            ((-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0) *
            phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) := by ring
      _ = _ := by rw [hth_eq]
  have hth_t2 :
      2 * (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 = 2 * th := by
    rw [mul_assoc (2 : ℂ), hth_eq]
  have hth_t3 :
      (-1 : ℂ) ^ (m + p) * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
        (-1 : ℂ) ^ m * th := by
    rw [pow_add, mul_assoc, hth_eq]
  rw [hth_lhs, hth_t2, hth_eq, hth_t3]
  linear_combination hscaled + htail

/-- **Proposition 7.1, part 2** (`\label{m1:prop:2022-921b}`, Eq. `\label{m1:eqn:2022-921c}`,
repaired with $(\tau, z)$ in the first term): for $m \in \mathbb{N}_+$, $p \in \mathbb{N}$,
$\mathrm{Im}\,\tau > 0$, and $\theta_{0, \frac12}^{(-)}(\tau, z) \neq 0$,
$$(-1)^p q^{-\frac{m}{4}} \theta_{-p+m+\frac12, m+\frac12}^{(-)}(\tau, 0) \,
\widetilde{\Phi}^{[m,0]\,\ast}\Big(\tau, \frac{z+\tau}{2}, \frac{z-\tau}{2}, 0\Big) =
\cdots.$$ -/
theorem prop_7_1_part2 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) τ z ≠ 0) :
    (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        thetaMinus (-p + (m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
        phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) =
      (-1 : ℂ) ^ p * (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
          (thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k)) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j,
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ),
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k)) -
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) +
        2 * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) *
          thetaPlus 0 m τ z -
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))) *
          thetaPlus m m τ z := by
  have h42 := lemma_4_2 hm p hτ hz
  have h62 := lemma_6_2 hm p hτ hz
  dsimp only at h62
  push_cast at h42
  rw [h62] at h42
  set scale : ℂ := cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * p + 1) ^ 2))
  have hscaled := congrArg (scale * ·) h42
  have hsc_pos : scale * cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) = 1 := by
    dsimp [scale]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hsc_62 : scale * cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) =
      cexp (2 * π * I * τ * (-(m : ℂ) / 4)) := by
    dsimp [scale]; rw [← Complex.exp_add]; congr 1; ring
  have hth_eq : (-1 : ℂ) ^ p * thetaMinus (-p + (m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 := by
    simpa [zpow_natCast] using thetaMinus_half_neg_p_add_eq m p τ
  set th : ℂ := thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0
  have htail := prop_7_1_tail_combine hm p τ z 1
  dsimp only at htail
  simp only [one_zpow, one_mul, one_pow] at htail
  have hsplit_lhs :
      scale * (th * (cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) *
          (phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) +
            (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
                cexp (2 * π * I * τ *
                  (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
                  (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
              2 * (∑ r ∈ Finset.range p,
                  cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
              (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
                  cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
                thetaPlus m m τ z))) =
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) * th *
            phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) +
          th * (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
              cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4)) *
                (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
          2 * th * (∑ r ∈ Finset.range p,
              cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) * thetaPlus 0 m τ z +
          th * ((∑ r ∈ Finset.Icc (-(p : ℤ)) p,
              cexp (2 * π * I * τ *
                (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4))) *
              thetaPlus m m τ z) := by
    rw [mul_left_comm scale th,
      ← mul_assoc scale (cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1)))), hsc_62]
    have hexp_a : ∀ (r : ℤ) (k : ℤ),
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            (cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
          cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4)) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := fun r k ↦ by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hexp_b : ∀ r : ℕ,
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1))) =
          cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := fun r ↦ by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp_c : ∀ r : ℤ,
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1))) =
          cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4)) :=
      fun r ↦ by rw [← Complex.exp_add]; congr 1; ring
    have hA :
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
              cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
                (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
          ∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
            cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k) - (m : ℂ) / 4)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hexp_a r k
    have hB :
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            (2 * (∑ r ∈ Finset.range p,
              cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z) =
          2 * (∑ r ∈ Finset.range p,
            cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) * thetaPlus 0 m τ z := by
      rw [← mul_assoc (cexp _), mul_left_comm (cexp _) 2, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun r _ ↦ hexp_b r
    have hC :
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            ((∑ r ∈ Finset.Icc (-(p : ℤ)) p,
              cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
              thetaPlus m m τ z) =
          (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
            cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) - (m : ℂ) / 4))) *
            thetaPlus m m τ z := by
      rw [← mul_assoc (cexp _), Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ hexp_c r
    rw [mul_add (cexp (2 * π * I * τ * (-(m : ℂ) / 4))),
      mul_sub (cexp (2 * π * I * τ * (-(m : ℂ) / 4))),
      mul_add (cexp (2 * π * I * τ * (-(m : ℂ) / 4))), hA, hB, hC]
    ring
  have hsplit_rhs :
      scale * (((-1 : ℂ) ^ (p : ℤ) * cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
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
                  ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k))) +
          th * (∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ),
            cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z))) =
        (-1 : ℂ) ^ p * (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
            (thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) -
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Ico (0 : ℤ) j,
                ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k) -
              ∑ r ∈ Finset.Ico j (0 : ℤ),
                ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k)) -
          (∑' j : ℤ,
            ((∑ r ∈ Finset.Icc (0 : ℤ) j,
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k)) +
          th * (∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ),
            cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m) + k / 2 * (2 * p + 1) -
              (m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z)) := by
    rw [mul_add, mul_sub, mul_sub,
      show scale * ((-1 : ℂ) ^ (p : ℤ) * cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2)) *
          (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
          (thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z)) =
        (-1 : ℂ) ^ p * (scale * cexp (2 * π * I * τ * ((m : ℂ) / 4 * (2 * p + 1) ^ 2))) *
          (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
          (thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) by
        rw [zpow_natCast]; ring,
      ← mul_assoc scale (cexp _), ← mul_assoc scale (cexp _), hsc_pos, mul_one, one_mul, one_mul]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [scale]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  change scale * (th * _) = scale * _ at hscaled
  rw [hsplit_lhs, hsplit_rhs] at hscaled
  have hth_lhs :
      (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
          thetaMinus (-p + (m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
          phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) =
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) * th *
          phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) := by
    calc
      _ = cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
            ((-1 : ℂ) ^ p * thetaMinus (-p + (m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0) *
            phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) := by ring
      _ = _ := by rw [hth_eq]
  rw [hth_lhs]
  linear_combination hscaled + htail

end Papers.arxiv_2210_02280
