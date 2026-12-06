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

public import Papers.arxiv_2210_02280.MockThetaShifts
public import Papers.arxiv_2210_02280.ZwegersR

import Papers.arxiv_2210_02280.ThetaDerivative

/-!
# Zwegers Completion $\widetilde{\Phi}^{[m,0]\,\ast}$ and Shift Formulas (Section 6)

This module formalizes Section 6 of Minoru Wakimoto, *Mock theta functions and indefinite modular
forms II* (`arXiv:2210.02280v1`):

- **Modified Appell--Lerch sum $\widetilde{\Phi}^{[m,0]\,\ast}$**: `phiTildeAst`, defined as
  `phiAst 1 m 0 τ z1 z2 0 + phiAdd m τ z1 z2`, and its antisymmetric variable-swap invariance
  `phiTildeAst_neg_swap`.
- **Period-lattice non-membership and shifted-theta index helpers**: linking
  $\theta_{0, \frac12}(\tau, z) \neq 0$ and $\theta_{0, \frac12}^{(-)}(\tau, z) \neq 0$ to
  lattice avoidance, and `thetaMinus_half_p_sub_eq` / `thetaMinus_half_neg_p_add_eq`.
- **Lemma 6.1** (`\label{m1:lemma:2022-919a}`, Eq. `\label{m1:eqn:2022-919a}`, repaired for
  $p \in \mathbb{Z}_{\ge 0}$): expression for
  $\Phi^{[m,0]\,\ast}(\tau, \frac{z+\tau-1}{2} + p\tau, \frac{z-\tau+1}{2} - p\tau, 0)$ in terms
  of $\widetilde{\Phi}^{[m,0]\,\ast}(\tau, \frac{z+\tau-1}{2}, \frac{z-\tau+1}{2}, 0)$.
- **Lemma 6.2** (`\label{m1:lemma:2022-920a}`, Eq. `\label{m1:eqn:2022-920a}`, repaired for
  $p \in \mathbb{Z}_{\ge 0}$): expression for
  $\Phi^{[m,0]\,\ast}(\tau, \frac{z+\tau}{2} + p\tau, \frac{z-\tau}{2} - p\tau, 0)$ in terms of
  $\widetilde{\Phi}^{[m,0]\,\ast}(\tau, \frac{z+\tau}{2}, \frac{z-\tau}{2}, 0)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 6,
lines 2324--3168.

## Formalization Notes

Lemmas 6.1 and 6.2 (`\label{m1:lemma:2022-919a}`, lines 2341 and
2768) state $p \in \mathbb{Z}$ instead of $p \in \mathbb{Z}_{\ge 0}$; at $p = -1$ the finite
sum over $r \in [-p, p]$ is empty whereas the left-hand side does not match the right-hand side.
See `Papers/arxiv_2210_02280/Errata2.lean`.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Zwegers modified Appell--Lerch function $\widetilde{\Phi}^{[m,0]\,\ast}$ -/

/-- Zwegers's modified Appell--Lerch sum
$\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0) = \Phi^{[m,0]\,\ast}(\tau, z_1, z_2, 0) +
\Phi_{\rm add}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ for $m \in \mathbb{N}_+$. -/
noncomputable def phiTildeAst (m : ℕ) (τ z1 z2 : ℂ) : ℂ :=
  phiAst 1 m 0 τ z1 z2 0 + phiAdd m τ z1 z2

theorem phiTildeAst_def (m : ℕ) (τ z1 z2 : ℂ) :
    phiTildeAst m τ z1 z2 = phiAst 1 m 0 τ z1 z2 0 + phiAdd m τ z1 z2 := by
  rfl

/-- Symmetry of $\Phi_{\rm add}^{[m,0]\,\ast}$ under $(z_1, z_2) \mapsto (-z_2, -z_1)$. -/
theorem phiAdd_neg_swap (m : ℕ) (τ z1 z2 : ℂ) :
    phiAdd m τ (-z2) (-z1) = phiAdd m τ z1 z2 := by
  rw [phiAdd_def, phiAdd_def, show (-z2 - -z1) / 2 = (z1 - z2) / 2 by ring,
    show (-z2 + -z1 : ℂ) = -(z1 + z2) by ring]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← thetaPlus_neg_index (j : ℝ) m τ (z1 + z2),
    ← thetaPlus_neg_index (-j : ℝ) m τ (z1 + z2), neg_neg, add_comm (thetaPlus (-j) m τ _)]

/-- Symmetry of $\widetilde{\Phi}^{[m,0]\,\ast}$ under $(z_1, z_2) \mapsto (-z_2, -z_1)$. -/
theorem phiTildeAst_neg_swap (m : ℕ) (τ z1 z2 : ℂ) :
    phiTildeAst m τ (-z2) (-z1) = phiTildeAst m τ z1 z2 := by
  rw [phiTildeAst_def, phiTildeAst_def, phiAst_def, phiAst_def, phi2_def, phi2_def, neg_neg,
    neg_neg, add_comm (phi1 1 m 0 τ (-z2) (-z1) 0), phiAdd_neg_swap]

/-! ### Period-lattice non-membership and shifted-theta index helpers -/

/-- When $\theta_{0, \frac12}(\tau, z) \neq 0$, $\frac{z}{2} + \frac{\tau}{2} - \frac12 \notin
\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem notMem_lattice_half_add_sub_one_of_thetaPlus_ne_zero {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    z / 2 + τ / 2 - 1 / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  have hv : vartheta11 τ (z / 2 + τ / 2 - 1 / 2) ≠ 0 := by
    rw [show z / 2 + τ / 2 - 1 / 2 = z / 2 + ((2 * (0 : ℤ) + 1) * τ - 1) / 2 by push_cast; ring,
      vartheta11_half_add_sub_one 0 τ z]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hz
  exact hv ((vartheta11_eq_zero_iff hτ _).mpr hmem)

/-- When $\theta_{0, \frac12}(\tau, z) \neq 0$, $\frac{z}{2} - \frac{\tau}{2} + \frac12 \notin
\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem notMem_lattice_half_sub_add_one_of_thetaPlus_ne_zero {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    z / 2 - τ / 2 + 1 / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  have hv : vartheta11 τ (z / 2 - τ / 2 + 1 / 2) ≠ 0 := by
    rw [show z / 2 - τ / 2 + 1 / 2 = z / 2 - ((2 * (0 : ℤ) + 1) * τ - 1) / 2 by push_cast; ring,
      vartheta11_half_sub_sub_one 0 τ z]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) hz
  exact hv ((vartheta11_eq_zero_iff hτ _).mpr hmem)

/-- When $\theta_{0, \frac12}^{(-)}(\tau, z) \neq 0$, $\frac{z}{2} + \frac{\tau}{2} \notin
\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem notMem_lattice_half_add_of_thetaMinus_ne_zero {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) τ z ≠ 0) :
    z / 2 + τ / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  have hv : vartheta11 τ (z / 2 + τ / 2) ≠ 0 := by
    rw [show z / 2 + τ / 2 = z / 2 + (((0 : ℤ) : ℂ) + 1 / 2) * τ by push_cast; ring,
      vartheta11_half_add_shift 0 τ z]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (zpow_ne_zero 0 (by norm_num))) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) hz
  exact hv ((vartheta11_eq_zero_iff hτ _).mpr hmem)

/-- When $\theta_{0, \frac12}^{(-)}(\tau, z) \neq 0$, $\frac{z}{2} - \frac{\tau}{2} \notin
\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem notMem_lattice_half_sub_of_thetaMinus_ne_zero {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) τ z ≠ 0) :
    z / 2 - τ / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  have hv : vartheta11 τ (z / 2 - τ / 2) ≠ 0 := by
    rw [show z / 2 - τ / 2 = z / 2 - (((0 : ℤ) : ℂ) + 1 / 2) * τ by push_cast; ring,
      vartheta11_half_sub_shift 0 τ z]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero
      (zpow_ne_zero 0 (by norm_num))) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) hz
  exact hv ((vartheta11_eq_zero_iff hτ _).mpr hmem)

/-- $(-1)^p \theta_{p - m - \frac12, m + \frac12}^{(-)}(\tau, 0) =
\theta_{2mp + m + \frac12, m + \frac12}^{(-)}(\tau, 0)$. -/
theorem thetaMinus_half_p_sub_eq (m : ℕ) (p : ℤ) (τ : ℂ) :
    (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 := by
  have hm_pos : ((m : ℝ) + 1 / 2 : ℝ) ≠ 0 := by positivity
  have hsh := thetaMinus_shift_index (-(2 * (m : ℝ) * p + ((m : ℝ) + 1 / 2))) hm_pos p τ 0
  rw [show -(2 * (m : ℝ) * p + ((m : ℝ) + 1 / 2)) + 2 * (p : ℤ) * ((m : ℝ) + 1 / 2) =
      p - (m : ℝ) - 1 / 2 by ring,
    thetaMinus_neg_index _ _ τ 0, neg_zero] at hsh
  rw [hsh, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show p + p = 2 * p by ring,
    zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]

/-- $(-1)^p \theta_{-p + m + \frac12, m + \frac12}^{(-)}(\tau, 0) =
\theta_{2mp + m + \frac12, m + \frac12}^{(-)}(\tau, 0)$. -/
theorem thetaMinus_half_neg_p_add_eq (m : ℕ) (p : ℤ) (τ : ℂ) :
    (-1 : ℂ) ^ p * thetaMinus (-p + (m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 := by
  rw [show (-p : ℝ) + (m : ℝ) + 1 / 2 = -(p - (m : ℝ) - 1 / 2) by ring,
    thetaMinus_neg_index _ _ τ 0, neg_zero, thetaMinus_half_p_sub_eq]

/-! ### Section 6 shift identities (`lemma_6_1` and `lemma_6_2`) -/

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma unit_pm_pow_2m_add {eps : ℂ} (heps : eps = 1 ∨ eps = -1) (m : ℕ) (r k : ℤ) :
    eps ^ (2 * (m : ℤ) * r + k) = eps ^ k := by
  have heps_ne : eps ≠ 0 := by rcases heps with rfl | rfl <;> norm_num
  have heps_sq : eps ^ (2 : ℤ) = 1 := by rcases heps with rfl | rfl <;> norm_num
  rw [zpow_add₀ heps_ne, mul_assoc, zpow_mul, heps_sq, one_zpow, one_mul]

private lemma unit_pm_pow_2m_sub {eps : ℂ} (heps : eps = 1 ∨ eps = -1) (m : ℕ) (k : ℤ) :
    eps ^ (2 * (m : ℤ) - k) = eps ^ k := by
  rw [show 2 * (m : ℤ) - k = 2 * (m : ℤ) * 1 + (-k) by ring, unit_pm_pow_2m_add heps, zpow_neg]
  rcases heps with rfl | rfl
  · simp
  · rw [← inv_zpow, inv_neg, inv_one]

private lemma sum_Ico_neg_shift (p : ℕ) (f : ℤ → ℂ) :
    (∑ r ∈ Finset.Ico (0 : ℤ) p, f (-r - 2)) =
      ∑ r' ∈ Finset.Ico (-(p : ℤ) - 1) (-1), f r' := by
  refine Finset.sum_bij (fun r _ ↦ -r - 2) (fun r hr ↦ ?_) ?_ ?_ (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Ico] at hr ⊢; omega
  · intro a _ b _ h; omega
  · intro r' hr'
    simp only [Finset.mem_Ico] at hr'
    exact ⟨-r' - 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma sum_Icc_neg (p : ℕ) (f : ℤ → ℂ) :
    (∑ r ∈ Finset.Icc (-(p : ℤ)) p, f (-r)) = ∑ r ∈ Finset.Icc (-(p : ℤ)) p, f r := by
  refine Finset.sum_bij (fun r _ ↦ -r) (fun r hr ↦ ?_) ?_ ?_ (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Icc] at hr ⊢; omega
  · intro a _ b _ h; omega
  · intro r' hr'
    simp only [Finset.mem_Icc] at hr'
    exact ⟨-r', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma shift_I_AB_combine {m : ℕ} (hm : 0 < m) (p : ℕ) (τ z eps : ℂ)
    (heps : eps = 1 ∨ eps = -1) :
    (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (p : ℤ) * m),
        eps ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (k ^ 2 + 2 * m * k))) *
          (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
      (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)),
          eps ^ k * cexp (2 * π * I * τ *
            (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
            thetaPlus k m τ z) -
        (∑ k ∈ Finset.Icc (0 : ℤ) (2 * (m : ℤ)),
          eps ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (-2 * m + k) * k)) *
            thetaPlus k m τ z) +
        cexp (2 * π * I * τ * (-((m : ℂ) * p * (p + 1)))) * thetaPlus 0 m τ z := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have heps_sq : eps ^ (2 : ℤ) = 1 := by rcases heps with rfl | rfl <;> norm_num
  have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
  let T1 : ℤ → ℤ → ℂ := fun r k ↦
    eps ^ k * cexp (2 * π * I * τ *
      (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r + 1) + k))) * thetaPlus k m τ z
  let T2 : ℤ → ℤ → ℂ := fun r k ↦
    eps ^ k * cexp (2 * π * I * τ *
      (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r + 1) + k))) * thetaPlus (-k) m τ z
  have hreidx :
      (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (p : ℤ) * m),
          eps ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (k ^ 2 + 2 * m * k))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
        (∑ r ∈ Finset.Ico (0 : ℤ) p, ∑ k' ∈ Finset.Icc (1 : ℤ) (2 * (m : ℤ)), T1 r k') +
          (∑ r ∈ Finset.Ico (0 : ℤ) p, ∑ k' ∈ Finset.Icc (1 : ℤ) (2 * (m : ℤ)), T2 r k') := by
    rw [← Finset.sum_add_distrib]
    have hsum_add : (∑ r ∈ Finset.Ico (0 : ℤ) p,
        ((∑ k' ∈ Finset.Icc (1 : ℤ) (2 * (m : ℤ)), T1 r k') +
          (∑ k' ∈ Finset.Icc (1 : ℤ) (2 * (m : ℤ)), T2 r k'))) =
        ∑ x ∈ Finset.Ico (0 : ℤ) p ×ˢ Finset.Icc (1 : ℤ) (2 * (m : ℤ)),
          (T1 x.1 x.2 + T2 x.1 x.2) := by
      simp_rw [← Finset.sum_add_distrib]
      exact (Finset.sum_product (Finset.Ico (0 : ℤ) p) (Finset.Icc (1 : ℤ) (2 * (m : ℤ)))
        (fun x ↦ T1 x.1 x.2 + T2 x.1 x.2)).symm
    rw [hsum_add]
    refine (Finset.sum_bij (fun x _ ↦ 2 * (m : ℤ) * x.1 + x.2) ?_ ?_ ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
      constructor <;> nlinarith
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hx₁ hx₂
      have h1 : (x₁.1 - x₂.1) * (2 * (m : ℤ)) = x₂.2 - x₁.2 := by linarith
      have hbd1 : -(2 * (m : ℤ)) < x₂.2 - x₁.2 := by omega
      have hbd2 : x₂.2 - x₁.2 < 2 * (m : ℤ) := by omega
      have h0 : x₁.1 = x₂.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      rw [h0] at h1
      exact Prod.ext h0 (by linarith)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨((k - 1) / (2 * m), (k - 1) % (2 * m) + 1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]
        have hdiv0 : 0 ≤ (k - 1) / (2 * m) := Int.ediv_nonneg (by omega) h2m_pos.le
        have hdivp : (k - 1) / (2 * m) < p := by
          rw [Int.ediv_lt_iff_lt_mul h2m_pos]; linarith
        have hmod0 : 0 ≤ (k - 1) % (2 * m) := Int.emod_nonneg _ h2m_pos.ne'
        have hmodm : (k - 1) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ h2m_pos
        exact ⟨⟨hdiv0, hdivp⟩, ⟨by omega, by omega⟩⟩
      · have hq := Int.mul_ediv_add_emod (k - 1) (2 * m); linarith
    · intro x _
      have hth1 : thetaPlus ((2 * (m : ℤ) * x.1 + x.2 : ℤ) : ℝ) m τ z = thetaPlus x.2 m τ z := by
        rw [show ((2 * (m : ℤ) * x.1 + x.2 : ℤ) : ℝ) = (x.2 : ℝ) + 2 * x.1 * m by push_cast; ring,
          thetaPlus_shift_index (x.2 : ℝ) hm0 x.1 τ z]
      have hth2 : thetaPlus (-((2 * (m : ℤ) * x.1 + x.2 : ℤ) : ℝ)) m τ z =
          thetaPlus (-x.2 : ℝ) m τ z := by
        rw [show -((2 * (m : ℤ) * x.1 + x.2 : ℤ) : ℝ) =
            (-x.2 : ℝ) + 2 * (-x.1 : ℤ) * m by push_cast; ring,
          thetaPlus_shift_index (-x.2 : ℝ) hm0 (-x.1) τ z]
      dsimp only [T1, T2]
      rw [hth1, hth2, unit_pm_pow_2m_add heps]
      have hexp :
          -(1 : ℂ) / (4 * m) * ((2 * (m : ℤ) * x.1 + x.2 : ℤ) ^ 2 +
              2 * m * (2 * (m : ℤ) * x.1 + x.2 : ℤ)) =
            -(1 : ℂ) / (4 * m) * (2 * m * x.1 + x.2) * (2 * m * (x.1 + 1) + x.2) := by
        push_cast; field_simp [hmC]; ring
      rw [hexp]
      ring
  have hA :
      (∑ r ∈ Finset.Ico (0 : ℤ) p, ∑ k' ∈ Finset.Icc (1 : ℤ) (2 * (m : ℤ)), T1 r k') =
        (∑ r ∈ Finset.Ico (0 : ℤ) p, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 r k) +
          (cexp (2 * π * I * τ * (-((m : ℂ) * p * (p + 1)))) - 1) * thetaPlus 0 m τ z := by
    have hinner : ∀ r ∈ Finset.Ico (0 : ℤ) p,
        (∑ k' ∈ Finset.Icc (1 : ℤ) (2 * (m : ℤ)), T1 r k') =
          (∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 r k) -
            cexp (2 * π * I * τ * (-((m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
            cexp (2 * π * I * τ * (-((m : ℂ) * (r + 1) * ((r + 1) + 1)))) *
              thetaPlus 0 m τ z := by
      intro r _
      have hIcc : Finset.Icc (1 : ℤ) (2 * (m : ℤ)) =
          insert (2 * (m : ℤ)) (Finset.Ico (1 : ℤ) (2 * (m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hIco : Finset.Ico (0 : ℤ) (2 * (m : ℤ)) =
          insert (0 : ℤ) (Finset.Ico (1 : ℤ) (2 * (m : ℤ))) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp)]
      have h0 : T1 r 0 =
          cexp (2 * π * I * τ * (-((m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z := by
        dsimp only [T1]
        simp only [zpow_zero, one_mul, Int.cast_zero, add_zero]
        congr 2; congr 1; field_simp [hmC]; ring
      have h2m : T1 r (2 * (m : ℤ)) =
          cexp (2 * π * I * τ * (-((m : ℂ) * (r + 1) * ((r + 1) + 1)))) *
            thetaPlus 0 m τ z := by
        have hth : thetaPlus ((2 * (m : ℤ) : ℤ) : ℝ) m τ z = thetaPlus 0 m τ z := by
          rw [show ((2 * (m : ℤ) : ℤ) : ℝ) = 0 + 2 * (1 : ℤ) * m by push_cast; ring,
            thetaPlus_shift_index 0 hm0 1 τ z]
        have he1 : eps ^ (2 * (m : ℤ)) = 1 := by rw [zpow_mul, heps_sq, one_zpow]
        dsimp only [T1]
        rw [hth, he1, one_mul]
        congr 2; congr 1; push_cast; field_simp [hmC]; ring
      rw [h0, h2m]
      ring
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have htele :
        (∑ r ∈ Finset.Ico (0 : ℤ) p,
            cexp (2 * π * I * τ * (-((m : ℂ) * (r + 1) * ((r + 1) + 1)))) * thetaPlus 0 m τ z) -
          (∑ r ∈ Finset.Ico (0 : ℤ) p,
            cexp (2 * π * I * τ * (-((m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z) =
          (cexp (2 * π * I * τ * (-((m : ℂ) * p * (p + 1)))) - 1) * thetaPlus 0 m τ z := by
      have hnat : ∀ (N : ℕ),
          (∑ r ∈ Finset.Ico (0 : ℤ) N,
              cexp (2 * π * I * τ * (-((m : ℂ) * (r + 1) * ((r + 1) + 1)))) *
                thetaPlus 0 m τ z) -
            (∑ r ∈ Finset.Ico (0 : ℤ) N,
              cexp (2 * π * I * τ * (-((m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z) =
            (cexp (2 * π * I * τ * (-((m : ℂ) * N * (N + 1)))) - 1) * thetaPlus 0 m τ z := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          have hIco : Finset.Ico (0 : ℤ) ((N + 1 : ℕ) : ℤ) =
              insert (N : ℤ) (Finset.Ico (0 : ℤ) (N : ℤ)) := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          push_cast
          linear_combination ih
      exact hnat p
    linear_combination htele
  have hB :
      (∑ r ∈ Finset.Ico (0 : ℤ) p, ∑ k' ∈ Finset.Icc (1 : ℤ) (2 * (m : ℤ)), T2 r k') =
        (∑ r' ∈ Finset.Ico (-(p : ℤ) - 1) 0, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 r' k) -
          (∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)),
            eps ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (-2 * m + k) * k)) *
              thetaPlus k m τ z) := by
    have hreidx_k : ∀ r ∈ Finset.Ico (0 : ℤ) p,
        (∑ k' ∈ Finset.Icc (1 : ℤ) (2 * (m : ℤ)), T2 r k') =
          ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 (-r - 2) k := by
      intro r _
      refine Finset.sum_bij (fun k' _ ↦ 2 * (m : ℤ) - k') (fun k' hk' ↦ ?_) ?_ ?_ (fun k' _ ↦ ?_)
      · simp only [Finset.mem_Icc, Finset.mem_Ico] at hk' ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        exact ⟨2 * (m : ℤ) - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · have hth : thetaPlus (-k' : ℝ) m τ z = thetaPlus ((2 * (m : ℤ) - k' : ℤ) : ℝ) m τ z := by
          rw [show ((2 * (m : ℤ) - k' : ℤ) : ℝ) = (-k' : ℝ) + 2 * (1 : ℤ) * m by push_cast; ring,
            thetaPlus_shift_index (-k' : ℝ) hm0 1 τ z]
        dsimp only [T1, T2]
        rw [← unit_pm_pow_2m_sub heps m k', hth]
        congr 2; congr 1
        push_cast; field_simp [hmC]; ring
    rw [Finset.sum_congr rfl hreidx_k,
      sum_Ico_neg_shift p (fun r ↦ ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 r k)]
    have hIco_neg : Finset.Ico (-(p : ℤ) - 1) 0 =
        insert (-1 : ℤ) (Finset.Ico (-(p : ℤ) - 1) (-1)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco_neg, Finset.sum_insert (by simp)]
    have hm1_term :
        (∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 (-1) k) =
          ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)),
            eps ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (-2 * m + k) * k)) *
              thetaPlus k m τ z := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [T1]
      have hexp : -(1 : ℂ) / (4 * m) * (2 * m * (-1 : ℤ) + k) * (2 * m * ((-1 : ℤ) + 1) + k) =
          -(1 : ℂ) / (4 * m) * (-2 * m + k) * k := by push_cast; ring
      rw [hexp]
    rw [hm1_term]
    ring
  have hmerge_r :
      (∑ r ∈ Finset.Ico (0 : ℤ) p, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 r k) +
        (∑ r' ∈ Finset.Ico (-(p : ℤ) - 1) 0, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 r' k) =
        ∑ r ∈ Finset.Ico (-(p : ℤ) - 1) p, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 r k := by
    have hdisj : Disjoint (Finset.Ico (-(p : ℤ) - 1) 0) (Finset.Ico (0 : ℤ) p) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_Ico] at h1 h2; omega
    have hunion : Finset.Ico (-(p : ℤ) - 1) 0 ∪ Finset.Ico (0 : ℤ) p =
        Finset.Ico (-(p : ℤ) - 1) p := by
      ext r; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    rw [add_comm, ← Finset.sum_union hdisj, hunion]
  have hcomb :
      (∑ r ∈ Finset.Ico (-(p : ℤ) - 1) p, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), T1 r k) =
        ∑ r' ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)),
          eps ^ k * cexp (2 * π * I * τ *
            (-(1 : ℂ) / (4 * m) * (2 * m * r' + k) * (2 * m * (r' - 1) + k))) *
            thetaPlus k m τ z := by
    refine Finset.sum_bij (fun r _ ↦ r + 1) (fun r hr ↦ ?_) ?_ ?_ (fun r _ ↦ ?_)
    · simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega
    · intro a _ b _ h; omega
    · intro r' hr'
      simp only [Finset.mem_Icc] at hr'
      exact ⟨r' - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [T1]
      congr 3; congr 1
      push_cast; field_simp [hmC]; ring
  have hIcc_add :
      (∑ k ∈ Finset.Icc (0 : ℤ) (2 * (m : ℤ)),
          eps ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (-2 * m + k) * k)) *
            thetaPlus k m τ z) =
        (∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)),
          eps ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (-2 * m + k) * k)) *
            thetaPlus k m τ z) + thetaPlus 0 m τ z := by
    have hset : Finset.Icc (0 : ℤ) (2 * (m : ℤ)) =
        insert (2 * (m : ℤ)) (Finset.Ico (0 : ℤ) (2 * (m : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have h2m : eps ^ (2 * (m : ℤ)) * cexp (2 * π * I * τ *
        (-(1 : ℂ) / (4 * m) * (-2 * m + (2 * m : ℤ)) * (2 * m : ℤ))) *
        thetaPlus ((2 * (m : ℤ) : ℤ) : ℝ) m τ z = thetaPlus 0 m τ z := by
      have he1 : eps ^ (2 * (m : ℤ)) = 1 := by rw [zpow_mul, heps_sq, one_zpow]
      have hth : thetaPlus ((2 * (m : ℤ) : ℤ) : ℝ) m τ z = thetaPlus 0 m τ z := by
        rw [show ((2 * (m : ℤ) : ℤ) : ℝ) = 0 + 2 * (1 : ℤ) * m by push_cast; ring,
          thetaPlus_shift_index 0 hm0 1 τ z]
      have hexp : -(1 : ℂ) / (4 * m) * (-2 * m + ((2 * (m : ℤ) : ℤ) : ℂ)) *
          ((2 * (m : ℤ) : ℤ) : ℂ) = 0 := by push_cast; ring
      rw [he1, one_mul, hth, hexp, mul_zero, Complex.exp_zero, one_mul]
    rw [h2m]; ring
  rw [hreidx, hA, hB]
  linear_combination hmerge_r + hcomb + hIcc_add

private lemma shift_II_split {m : ℕ} (hm : 0 < m) (p : ℕ) (τ z eps : ℂ)
    (heps : eps = 1 ∨ eps = -1) :
    (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)),
          eps ^ k * cexp (2 * π * I * τ *
            (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
            thetaPlus k m τ z) +
        cexp (2 * π * I * τ * (-((m : ℂ) * p * (p + 1)))) * thetaPlus 0 m τ z =
      (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ),
          eps ^ k * cexp (2 * π * I * τ *
            (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
        2 * (∑ r ∈ Finset.range p,
            cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
        eps ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
            cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
          thetaPlus m m τ z := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let S1 : ℤ → ℤ → ℂ := fun r k ↦
    eps ^ k * cexp (2 * π * I * τ *
      (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) * thetaPlus k m τ z
  let S2 : ℤ → ℤ → ℂ := fun r k ↦
    eps ^ k * cexp (2 * π * I * τ *
      (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) * thetaPlus (-k) m τ z
  have hsplit_r : ∀ r : ℤ,
      (∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), S1 r k) =
        (∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ), S1 r k) +
          eps ^ m * cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1))) *
            thetaPlus m m τ z +
          (∑ k ∈ Finset.Ioo (m : ℤ) (2 * (m : ℤ)), S1 r k) := by
    intro r
    have hdisj1 : Disjoint (Finset.Ico (0 : ℤ) (m : ℤ)) (Finset.Ioo (m : ℤ) (2 * (m : ℤ))) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Ico, Finset.mem_Ioo] at h1 h2; omega
    have hdisj : Disjoint (insert (m : ℤ) (Finset.Ico (0 : ℤ) (m : ℤ)))
        (Finset.Ioo (m : ℤ) (2 * (m : ℤ))) :=
      Finset.disjoint_insert_left.mpr ⟨by simp, hdisj1⟩
    have hunion : Finset.Ico (0 : ℤ) (2 * (m : ℤ)) =
        insert (m : ℤ) (Finset.Ico (0 : ℤ) (m : ℤ)) ∪ Finset.Ioo (m : ℤ) (2 * (m : ℤ)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
    have hm_eq : -(1 : ℂ) / (4 * m) * (2 * m * r + (m : ℤ)) * (2 * m * (r - 1) + (m : ℤ)) =
        -(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1) := by
      push_cast; field_simp [hmC]; ring
    dsimp only [S1]
    rw [hm_eq, zpow_natCast]
    push_cast
    ring
  change (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (2 * (m : ℤ)), S1 r k) + _ = _
  rw [Finset.sum_congr rfl fun r _ ↦ hsplit_r r]
  simp only [Finset.sum_add_distrib]
  have hB :
      (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ioo (m : ℤ) (2 * (m : ℤ)), S1 r k) =
        (∑ r' ∈ Finset.Icc (-(p : ℤ)) p, ∑ k' ∈ Finset.Ico (0 : ℤ) (m : ℤ), S2 r' k') -
          (∑ r' ∈ Finset.Icc (-(p : ℤ)) p,
            cexp (2 * π * I * τ * (-(m : ℂ) * r' * (r' - 1))) * thetaPlus 0 m τ z) := by
    have hreidx_k : ∀ r : ℤ,
        (∑ k ∈ Finset.Ioo (m : ℤ) (2 * (m : ℤ)), S1 r k) =
          ∑ k' ∈ Finset.Ioo (0 : ℤ) (m : ℤ), S2 (-r) k' := by
      intro r
      refine Finset.sum_bij (fun k _ ↦ 2 * (m : ℤ) - k) (fun k hk ↦ ?_) ?_ ?_ (fun k _ ↦ ?_)
      · simp only [Finset.mem_Ioo] at hk ⊢; omega
      · intro a _ b _ h; omega
      · intro k' hk'
        simp only [Finset.mem_Ioo] at hk'
        exact ⟨2 * (m : ℤ) - k', Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · have hth : thetaPlus (k : ℝ) m τ z = thetaPlus (-((2 * (m : ℤ) - k : ℤ) : ℝ)) m τ z := by
          rw [show -((2 * (m : ℤ) - k : ℤ) : ℝ) = (k : ℝ) + 2 * (-1 : ℤ) * m by push_cast; ring,
            thetaPlus_shift_index (k : ℝ) hm0 (-1) τ z]
        dsimp only [S1, S2]
        rw [← unit_pm_pow_2m_sub heps m k, hth]
        congr 2; congr 1
        push_cast; field_simp [hmC]; ring
    rw [Finset.sum_congr rfl fun r _ ↦ hreidx_k r,
      sum_Icc_neg p (fun r ↦ ∑ k' ∈ Finset.Ioo (0 : ℤ) (m : ℤ), S2 r k')]
    have hIco : Finset.Ico (0 : ℤ) (m : ℤ) = insert 0 (Finset.Ioo (0 : ℤ) (m : ℤ)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
    have h0term : ∀ r' : ℤ, S2 r' 0 =
        cexp (2 * π * I * τ * (-(m : ℂ) * r' * (r' - 1))) * thetaPlus 0 m τ z := fun r' ↦ by
      dsimp only [S2]
      simp only [zpow_zero, one_mul, Int.cast_zero, add_zero, neg_zero]
      congr 2; congr 1; field_simp [hmC]; ring
    have hsplit0 : ∀ r' : ℤ,
        (∑ k' ∈ Finset.Ioo (0 : ℤ) (m : ℤ), S2 r' k') =
          (∑ k' ∈ Finset.Ico (0 : ℤ) (m : ℤ), S2 r' k') -
            cexp (2 * π * I * τ * (-(m : ℂ) * r' * (r' - 1))) * thetaPlus 0 m τ z := fun r' ↦ by
      rw [hIco, Finset.sum_insert (by simp), h0term r']; ring
    simp_rw [hsplit0, Finset.sum_sub_distrib]
  have hsym :
      (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
          cexp (2 * π * I * τ * (-(m : ℂ) * r * (r - 1))) * thetaPlus 0 m τ z) =
        2 * (∑ r ∈ Finset.range p,
            cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
          cexp (2 * π * I * τ * (-((m : ℂ) * p * (p + 1)))) * thetaPlus 0 m τ z := by
    have hnat : ∀ (N : ℕ),
        (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
            cexp (2 * π * I * τ * (-(m : ℂ) * r * (r - 1))) * thetaPlus 0 m τ z) =
          2 * (∑ r ∈ Finset.range N,
              cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
            cexp (2 * π * I * τ * (-((m : ℂ) * N * (N + 1)))) * thetaPlus 0 m τ z := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
            insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
          Finset.sum_range_succ, ih]
        push_cast
        rw [show -(m : ℂ) * -((N : ℂ) + 1) * (-((N : ℂ) + 1) - 1) =
              -((m : ℂ) * ((N : ℂ) + 1) * (((N : ℂ) + 1) + 1)) by ring,
            show -(m : ℂ) * ((N : ℂ) + 1) * (((N : ℂ) + 1) - 1) =
              -(m : ℂ) * (N : ℂ) * ((N : ℂ) + 1) by ring,
            show -((m : ℂ) * (N : ℂ) * ((N : ℂ) + 1)) =
              -(m : ℂ) * (N : ℂ) * ((N : ℂ) + 1) by ring]
        ring
    exact hnat p
  have hadd_lr :
      (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ), S1 r k) +
        (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ), S2 r k) =
        ∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ),
          eps ^ k * cexp (2 * π * I * τ *
            (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [S1, S2]; ring
  have hsum_m :
      (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
          eps ^ m * cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1))) *
            thetaPlus m m τ z) =
        eps ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
            cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
          thetaPlus m m τ z := by
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum]
  rw [hB, hsym, hsum_m]
  linear_combination hadd_lr

/-- **Lemma 6.1** (`\label{m1:lemma:2022-919a}`, Eq. `\label{m1:eqn:2022-919a}`, repaired for
$p \in \mathbb{Z}_{\ge 0}$): for $m \in \mathbb{N}_+$, $p \in \mathbb{N}$, $\mathrm{Im}\,\tau > 0$,
and $\theta_{0, \frac12}(\tau, z) \neq 0$,
$$\Phi^{[m,0]\,\ast}\Big(\tau, \frac{z+\tau-1}{2} + p\tau, \frac{z-\tau+1}{2} - p\tau, 0\Big) =
q^{mp(p+1)} \Big\{ \widetilde{\Phi}^{[m,0]\,\ast}\Big(\tau, \frac{z+\tau-1}{2},
\frac{z-\tau+1}{2}, 0\Big) + \cdots \Big\}.$$ -/
theorem lemma_6_1 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    let z1 : ℂ := z / 2 + τ / 2 - 1 / 2
    let z2 : ℂ := z / 2 - τ / 2 + 1 / 2
    phiAst 1 m 0 τ (z1 + p * τ) (z2 - p * τ) 0 =
      cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) *
        (phiTildeAst m τ z1 z2 +
          (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
              (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
                (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
            2 * (∑ r ∈ Finset.range p,
                cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
            (-1 : ℂ) ^ m * (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
                cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
              thetaPlus m m τ z) := by
  intro z1 z2
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    notMem_lattice_half_add_sub_one_of_thetaPlus_ne_zero hτ hz
  have hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    notMem_lattice_half_sub_add_one_of_thetaPlus_ne_zero hτ hz
  have hzdiff : z1 - z2 = τ - 1 := by dsimp [z1, z2]; ring
  have hzsum : z1 + z2 = z := by dsimp [z1, z2]; ring
  have h22 := phiAst_pos_shift_z_tau_nat (M := 2 * m) (by omega) 0 p hτ hz1 hz2
  have hMcast : (((2 * m : ℕ) : ℝ) / 2 : ℝ) = (m : ℝ) := by push_cast; ring
  rw [hMcast, hzdiff, hzsum] at h22
  push_cast at h22
  simp only [sub_zero] at h22
  have hpre : cexp (2 * π * I * m * p * (τ - 1)) * cexp (2 * π * I * τ * (m * p ^ 2)) =
      cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) := by
    rw [← Complex.exp_add]
    refine cexp_eq_cexp_of_add_int (-(m : ℤ) * p) ?_
    push_cast; ring
  have hI_rw :
      (∑ k ∈ Finset.Icc (1 : ℤ) (p * (2 * m)),
          cexp (-π * I * k * (τ - 1)) *
            cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
        ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (p : ℤ) * m),
          (-1 : ℂ) ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (k ^ 2 + 2 * m * k))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
    rw [show ((p : ℕ) : ℤ) * (2 * (m : ℤ)) = 2 * (p : ℤ) * m by ring]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg1 : cexp (π * I * (k : ℂ)) = (-1 : ℂ) ^ k := by
      rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hexp : cexp (-π * I * k * (τ - 1)) *
        cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) =
        (-1 : ℂ) ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (k ^ 2 + 2 * m * k))) := by
      rw [← hneg1, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp [hmC]; ring
    rw [hexp]
  have hAB := shift_I_AB_combine hm p τ z (-1) (Or.inr rfl)
  have hII := shift_II_split hm p τ z (-1) (Or.inr rfl)
  have hadd := lemma_5_3_part1 hm hτ z
  have hadd_eq :
      -(∑ k ∈ Finset.Icc (0 : ℤ) (2 * (m : ℤ)),
          (-1 : ℂ) ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (-2 * m + k) * k)) *
            thetaPlus k m τ z) = phiAdd m τ z1 z2 := by
    change phiAdd m τ z1 z2 = -∑ j ∈ Finset.Icc (0 : ℤ) (2 * (m : ℤ)), _ at hadd
    rw [hadd]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; congr 1; field_simp [hmC]; ring
  rw [hpre, hI_rw] at h22
  rw [h22]
  congr 1
  rw [phiTildeAst_def]
  linear_combination hAB + hII + hadd_eq

/-- **Lemma 6.2** (`\label{m1:lemma:2022-920a}`, Eq. `\label{m1:eqn:2022-920a}`, repaired for
$p \in \mathbb{Z}_{\ge 0}$): for $m \in \mathbb{N}_+$, $p \in \mathbb{N}$, $\mathrm{Im}\,\tau > 0$,
and $\theta_{0, \frac12}^{(-)}(\tau, z) \neq 0$,
$$\Phi^{[m,0]\,\ast}\Big(\tau, \frac{z+\tau}{2} + p\tau, \frac{z-\tau}{2} - p\tau, 0\Big) =
q^{mp(p+1)} \Big\{ \widetilde{\Phi}^{[m,0]\,\ast}\Big(\tau, \frac{z+\tau}{2},
\frac{z-\tau}{2}, 0\Big) + \cdots \Big\}.$$ -/
theorem lemma_6_2 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) τ z ≠ 0) :
    let z1 : ℂ := z / 2 + τ / 2
    let z2 : ℂ := z / 2 - τ / 2
    phiAst 1 m 0 τ (z1 + p * τ) (z2 - p * τ) 0 =
      cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) *
        (phiTildeAst m τ z1 z2 +
          (∑ r ∈ Finset.Icc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
              cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (2 * m * r + k) * (2 * m * (r - 1) + k))) *
                (thetaPlus k m τ z + thetaPlus (-k) m τ z)) -
            2 * (∑ r ∈ Finset.range p,
                cexp (2 * π * I * τ * (-(m : ℂ) * r * (r + 1)))) * thetaPlus 0 m τ z +
            (∑ r ∈ Finset.Icc (-(p : ℤ)) p,
                cexp (2 * π * I * τ * (-(m : ℂ) / 4 * (2 * r + 1) * (2 * r - 1)))) *
              thetaPlus m m τ z) := by
  intro z1 z2
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    notMem_lattice_half_add_of_thetaMinus_ne_zero hτ hz
  have hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    notMem_lattice_half_sub_of_thetaMinus_ne_zero hτ hz
  have hzdiff : z1 - z2 = τ := by dsimp [z1, z2]; ring
  have hzsum : z1 + z2 = z := by dsimp [z1, z2]; ring
  have h22 := phiAst_pos_shift_z_tau_nat (M := 2 * m) (by omega) 0 p hτ hz1 hz2
  have hMcast : (((2 * m : ℕ) : ℝ) / 2 : ℝ) = (m : ℝ) := by push_cast; ring
  rw [hMcast, hzdiff, hzsum] at h22
  push_cast at h22
  simp only [sub_zero] at h22
  have hpre : cexp (2 * π * I * m * p * τ) * cexp (2 * π * I * τ * (m * p ^ 2)) =
      cexp (2 * π * I * τ * ((m : ℂ) * p * (p + 1))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hI_rw :
      (∑ k ∈ Finset.Icc (1 : ℤ) (p * (2 * m)),
          cexp (-π * I * k * τ) *
            cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
        ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (p : ℤ) * m),
          (1 : ℂ) ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (k ^ 2 + 2 * m * k))) *
            (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
    rw [show ((p : ℕ) : ℤ) * (2 * (m : ℤ)) = 2 * (p : ℤ) * m by ring]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_zpow, one_mul, ← Complex.exp_add]
    congr 1; congr 1; field_simp [hmC]; ring
  have hAB := shift_I_AB_combine hm p τ z 1 (Or.inl rfl)
  have hII := shift_II_split hm p τ z 1 (Or.inl rfl)
  have hadd := lemma_5_3_part2 hm hτ z
  have hadd_eq :
      -(∑ k ∈ Finset.Icc (0 : ℤ) (2 * (m : ℤ)),
          (1 : ℂ) ^ k * cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (-2 * m + k) * k)) *
            thetaPlus k m τ z) = phiAdd m τ z1 z2 := by
    change phiAdd m τ z1 z2 = -∑ j ∈ Finset.Icc (0 : ℤ) (2 * (m : ℤ)), _ at hadd
    rw [hadd]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_zpow, one_mul]
    congr 2; congr 1; field_simp [hmC]; ring
  simp only [one_zpow, one_mul, one_pow] at hAB hII hadd_eq
  rw [hpre, hI_rw] at h22
  simp only [one_zpow, one_mul] at h22
  rw [h22]
  congr 1
  rw [phiTildeAst_def]
  linear_combination hAB + hII + hadd_eq

end Papers.arxiv_2210_02280
