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

public import Papers.arxiv_2210_02280.MockThetaEta
public import Papers.arxiv_2210_02280.MockThetaShifts
public import Papers.arxiv_2210_02280.MockThetaW2022d

/-!
# Proposition 3.1: Explicit Formula for $\Phi^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$

This module proves **Proposition 3.1** (`\label{m1:prop:2022-917a}`, Eq. `\label{m1:eqn:2022-917d}`)
of Minoru Wakimoto, *Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v1`):
for $m = M/2 \in \frac12\mathbb{N}_+$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$$\theta_{\frac12, m+\frac12}^{(-)}\Big(\tau, \frac{m(z_1-z_2)}{m+\frac12}\Big)
\Phi^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$$
is expressed in terms of finite $\theta$-corrections and $\eta(\tau)^3 / \vartheta_{11}(\tau, z_i)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 3,
lines 444--878.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-- Inner $(j, k)$-summand appearing in Proposition 3.1. -/
noncomputable def prop31Summand (m : ℝ) (τ z1 z2 : ℂ) (j k : ℤ) : ℂ :=
  (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2)) *
    cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m))) *
    cexp (2 * π * I * m * (j + 1 / (4 * (m + 1 / 2))) * (z1 - z2)) *
    cexp (-π * I * k * (z1 - z2)) * (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2))

@[simp]
theorem prop31Summand_def (m : ℝ) (τ z1 z2 : ℂ) (j k : ℤ) :
    prop31Summand m τ z1 z2 j k =
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2)) *
        cexp (2 * π * I * τ * (-(k : ℂ) ^ 2 / (4 * m))) *
        cexp (2 * π * I * m * (j + 1 / (4 * (m + 1 / 2))) * (z1 - z2)) *
        cexp (-π * I * k * (z1 - z2)) *
        (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
  rfl

private lemma add_half_ne_zero {m : ℝ} (hm : 0 < m) : (m : ℂ) + 1 / 2 ≠ 0 := by
  have h : (m : ℂ) + 1 / 2 = (((m + 1 / 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [h]
  exact Complex.ofReal_ne_zero.mpr (by linarith)

private lemma two_mul_add_one_ne_zero {m : ℝ} (hm : 0 < m) : 2 * (m : ℂ) + 1 ≠ 0 := by
  have h : 2 * (m : ℂ) + 1 = (((2 * m + 1 : ℝ) : ℂ)) := by push_cast; ring
  rw [h]
  exact Complex.ofReal_ne_zero.mpr (by linarith)

private lemma prop31_rhs1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    cexp (-π * I * z1) *
        (∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
          cexp (-2 * π * I * k * m * (z1 + z2)) *
          phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * k * τ) 0) =
      -I * cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
        cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) *
        thetaMinus (-(1 / 2)) (m + 1 / 2) τ (z1 + z2 + (z1 - z2) / (2 * m + 1)) *
        (ModularForm.eta τ ^ 3 / vartheta11 τ z1) := by
  have hm1 := add_half_ne_zero hm
  have hm2 := two_mul_add_one_ne_zero hm
  have hsub : (∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
        cexp (-2 * π * I * k * m * (z1 + z2)) *
        phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * k * τ) 0) =
      (-I * (ModularForm.eta τ ^ 3 / vartheta11 τ z1)) *
        ∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
          cexp (-2 * π * I * k * (m * (z1 + z2) + z1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [phi1_neg_one_half_half_add_two_mul_tau hτ hz1 k]
    have hexp : cexp (-2 * π * I * k * (m * (z1 + z2) + z1)) =
        cexp (-2 * π * I * k * m * (z1 + z2)) * cexp (-2 * π * I * k * z1) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]
    ring
  rw [hsub]
  have hth : thetaMinus (-(1 / 2)) (m + 1 / 2) τ (z1 + z2 + (z1 - z2) / (2 * m + 1)) =
      thetaMinus (1 / 2) (m + 1 / 2) τ (-(z1 + z2 + (z1 - z2) / (2 * m + 1))) := by
    rw [thetaMinus_neg_index]
  rw [hth, thetaMinus_def, ← tsum_mul_left, ← tsum_mul_left]
  have hfact : ∀ k : ℤ,
      cexp (-π * I * z1) * ((-I * (ModularForm.eta τ ^ 3 / vartheta11 τ z1)) *
        ((-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
          cexp (-2 * π * I * k * (m * (z1 + z2) + z1)))) =
      (-I * cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
        cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) *
        thetaMinusTerm (1 / 2) (m + 1 / 2) τ (-(z1 + z2 + (z1 - z2) / (2 * m + 1))) k) *
        (ModularForm.eta τ ^ 3 / vartheta11 τ z1) := by
    intro k
    rw [thetaMinusTerm_def, thetaPlusTerm_def]
    have hexp :
        cexp (-π * I * z1) * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
          cexp (-2 * π * I * k * (m * (z1 + z2) + z1)) =
        cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
          cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) *
          cexp (2 * π * I * τ * (m + 1 / 2) *
              (k + (1 / 2 : ℝ) / (2 * ((m + 1 / 2 : ℝ) : ℂ))) ^ 2 +
            2 * π * I * (m + 1 / 2) * (k + (1 / 2 : ℝ) / (2 * ((m + 1 / 2 : ℝ) : ℂ))) *
              -(z1 + z2 + (z1 - z2) / (2 * m + 1))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hm1, hm2]
      ring
    calc
      cexp (-π * I * z1) * ((-I * (ModularForm.eta τ ^ 3 / vartheta11 τ z1)) *
          ((-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
            cexp (-2 * π * I * k * (m * (z1 + z2) + z1))))
        = -I * (-1 : ℂ) ^ k * (ModularForm.eta τ ^ 3 / vartheta11 τ z1) *
            (cexp (-π * I * z1) * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
              cexp (-2 * π * I * k * (m * (z1 + z2) + z1))) := by ring
      _ = _ := by rw [hexp]; push_cast; ring
  rw [tsum_congr hfact, tsum_mul_right, ← tsum_mul_left]

private lemma prop31_rhs2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z2 : ℂ} (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z1 : ℂ) :
    cexp (π * I * z2) *
        (∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
          cexp (2 * π * I * k * m * (z1 + z2)) *
          phi1 (-1) (1 / 2) (1 / 2) τ (-z2) (z2 + 2 * k * τ) 0) =
      I * cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
        cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) *
        thetaMinus (1 / 2) (m + 1 / 2) τ (z1 + z2 - (z1 - z2) / (2 * m + 1)) *
        (ModularForm.eta τ ^ 3 / vartheta11 τ z2) := by
  have hz2' : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have hm1 := add_half_ne_zero hm
  have hm2 := two_mul_add_one_ne_zero hm
  have hsub : (∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
        cexp (2 * π * I * k * m * (z1 + z2)) *
        phi1 (-1) (1 / 2) (1 / 2) τ (-z2) (z2 + 2 * k * τ) 0) =
      (I * (ModularForm.eta τ ^ 3 / vartheta11 τ z2)) *
        ∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
          cexp (2 * π * I * k * (m * (z1 + z2) + z2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hphi := phi1_neg_one_half_half_add_two_mul_tau hτ hz2' k
    rw [neg_neg, vartheta11_neg] at hphi
    rw [hphi]
    have hexp : cexp (2 * π * I * k * (m * (z1 + z2) + z2)) =
        cexp (2 * π * I * k * m * (z1 + z2)) * cexp (-2 * π * I * k * (-z2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]
    ring
  rw [hsub, thetaMinus_def, ← tsum_mul_left, ← tsum_mul_left]
  have hfact : ∀ k : ℤ,
      cexp (π * I * z2) * ((I * (ModularForm.eta τ ^ 3 / vartheta11 τ z2)) *
        ((-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
          cexp (2 * π * I * k * (m * (z1 + z2) + z2)))) =
      (I * cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
        cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) *
        thetaMinusTerm (1 / 2) (m + 1 / 2) τ (z1 + z2 - (z1 - z2) / (2 * m + 1)) k) *
        (ModularForm.eta τ ^ 3 / vartheta11 τ z2) := by
    intro k
    rw [thetaMinusTerm_def, thetaPlusTerm_def]
    have hexp :
        cexp (π * I * z2) * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
          cexp (2 * π * I * k * (m * (z1 + z2) + z2)) =
        cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
          cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) *
          cexp (2 * π * I * τ * (m + 1 / 2) *
              (k + (1 / 2 : ℝ) / (2 * ((m + 1 / 2 : ℝ) : ℂ))) ^ 2 +
            2 * π * I * (m + 1 / 2) * (k + (1 / 2 : ℝ) / (2 * ((m + 1 / 2 : ℝ) : ℂ))) *
              (z1 + z2 - (z1 - z2) / (2 * m + 1))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hm1, hm2]
      ring
    calc
      cexp (π * I * z2) * ((I * (ModularForm.eta τ ^ 3 / vartheta11 τ z2)) *
          ((-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
            cexp (2 * π * I * k * (m * (z1 + z2) + z2))))
        = I * (-1 : ℂ) ^ k * (ModularForm.eta τ ^ 3 / vartheta11 τ z2) *
            (cexp (π * I * z2) * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
              cexp (2 * π * I * k * (m * (z1 + z2) + z2))) := by ring
      _ = _ := by rw [hexp]; push_cast; ring
  rw [tsum_congr hfact, tsum_mul_right, ← tsum_mul_left]

private lemma prop31_lhs_split (M : ℕ) (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    let m : ℝ := (M : ℝ) / 2
    cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
        cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
        (∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
          cexp (2 * π * I * j * m * (z1 + z2)) * phiAst 1 m 0 τ z1 (z2 + 2 * j * τ) 0) =
      thetaMinus (1 / 2) (m + 1 / 2) τ (m * (z1 - z2) / (m + 1 / 2)) *
          phiAst 1 m 0 τ z1 z2 0 +
        ∑' j : ℤ,
          ((∑ k ∈ Finset.Ioc (0 : ℤ) (j * M), prop31Summand m τ z1 z2 j k) -
            ∑ k ∈ Finset.Ioc (j * M) (0 : ℤ), prop31Summand m τ z1 z2 j k) := by
  intro m
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 := add_half_ne_zero hm
  have hm2 := two_mul_add_one_ne_zero hm
  let pre : ℂ := cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
    cexp (π * I * m / (2 * m + 1) * (z1 - z2))
  let mainTerm : ℤ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
      cexp (-2 * π * I * j * m * (z1 - z2)) * phiAst 1 m 0 τ z1 z2 0
  let corrTerm : ℤ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
      cexp (-2 * π * I * j * m * (z1 - z2)) *
      ((∑ k ∈ Finset.Ico (0 : ℤ) (j * M),
          cexp (π * I * k * (z1 - z2)) * cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
            (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2))) -
        ∑ k ∈ Finset.Ico (j * M) (0 : ℤ),
          cexp (π * I * k * (z1 - z2)) * cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
            (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)))
  have hmain_eq : ∀ j : ℤ,
      pre * mainTerm (-j) =
        thetaMinusTerm (1 / 2) (m + 1 / 2) τ (m * (z1 - z2) / (m + 1 / 2)) j *
          phiAst 1 m 0 τ z1 z2 0 := fun j ↦ by
    dsimp only [pre, mainTerm]
    rw [thetaMinusTerm_def, thetaPlusTerm_def]
    have hpow : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hexp :
        cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
          cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
          cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 - 1 / 2 * (-j : ℤ))) *
          cexp (-2 * π * I * (-j : ℤ) * m * (z1 - z2)) =
        cexp (2 * π * I * τ * (m + 1 / 2) *
            (j + (1 / 2 : ℝ) / (2 * ((m + 1 / 2 : ℝ) : ℂ))) ^ 2 +
          2 * π * I * (m + 1 / 2) * (j + (1 / 2 : ℝ) / (2 * ((m + 1 / 2 : ℝ) : ℂ))) *
            (m * (z1 - z2) / (m + 1 / 2))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hm1, hm2]
      ring
    rw [hpow]
    calc
      cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
          cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
          ((-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 - 1 / 2 * (-j : ℤ))) *
            cexp (-2 * π * I * (-j : ℤ) * m * (z1 - z2)) * phiAst 1 m 0 τ z1 z2 0)
        = (-1 : ℂ) ^ j * (cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
            cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
            cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 - 1 / 2 * (-j : ℤ))) *
            cexp (-2 * π * I * (-j : ℤ) * m * (z1 - z2))) * phiAst 1 m 0 τ z1 z2 0 := by ring
      _ = _ := by rw [hexp]; push_cast; ring
  have hmain_sum : Summable mainTerm := by
    have h1 : Summable fun j : ℤ ↦ pre * mainTerm (-j) := by
      have hth := (summable_thetaMinus_term (1 / 2) (by linarith : 0 < m + 1 / 2) hτ
        (m * (z1 - z2) / (m + 1 / 2))).mul_right (phiAst 1 m 0 τ z1 z2 0)
      exact hth.congr fun j ↦ (hmain_eq j).symm
    have h2 : Summable fun j : ℤ ↦ pre⁻¹ * (pre * mainTerm (-j)) := h1.mul_left pre⁻¹
    have hpre0 : pre ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have h3 : Summable fun j : ℤ ↦ mainTerm (-j) := h2.congr fun j ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hpre0, one_mul]
    exact (Equiv.neg ℤ).summable_iff.mp h3
  have hphi_sum : Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
        cexp (2 * π * I * j * m * (z1 + z2)) * phiAst 1 m 0 τ z1 (z2 + 2 * j * τ) 0 :=
    summable_eq_3_2_lhs hm hτ hz1 hz2
  have hterm_eq : ∀ j : ℤ,
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
        cexp (2 * π * I * j * m * (z1 + z2)) * phiAst 1 m 0 τ z1 (z2 + 2 * j * τ) 0 =
      mainTerm j - corrTerm j := fun j ↦ by
    have hr : ((j * (M : ℤ) : ℤ) : ℝ) = m * (2 * j : ℤ) := by
      dsimp [m]; push_cast; ring
    have hzexp : cexp (2 * π * I * j * m * (z1 + z2)) *
        cexp (-2 * π * I * m * ((2 * j : ℤ) : ℂ) * z1) =
        cexp (-2 * π * I * j * m * (z1 - z2)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    by_cases hj : 0 ≤ j
    · have h2j : (0 : ℤ) ≤ 2 * j := by omega
      have hsh := phiAst_pos_add_tau_mul_nonneg hm 0 h2j (j * M) hr hτ hz1 hz2
      have hIco1 : (∑ k ∈ Finset.range (j * M).toNat,
            cexp (π * I * ((0 : ℝ) + k) * (z1 - z2)) *
              cexp (2 * π * I * τ * (-(((0 : ℝ) + k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus ((0 : ℝ) + k) m τ (z1 + z2) +
                thetaPlus (-((0 : ℝ) + k)) m τ (z1 + z2))) =
          ∑ k ∈ Finset.Ico (0 : ℤ) (j * M),
            cexp (π * I * k * (z1 - z2)) * cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
        refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k₁ _ k₂ _ heq; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; simp
      have hIco2 : Finset.Ico (j * M) (0 : ℤ) = ∅ := Finset.Ico_eq_empty_of_le (by nlinarith)
      rw [show (z2 + 2 * (j : ℂ) * τ) = z2 + ((2 * j : ℤ) : ℂ) * τ by push_cast; ring, hsh,
        hIco1]
      simp only [corrTerm, hIco2, Finset.sum_empty, sub_zero, mainTerm]
      set P : ℂ := (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j))
      set S1 : ℂ := ∑ k ∈ Finset.Ico (0 : ℤ) (j * M),
        cexp (π * I * k * (z1 - z2)) * cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2))
      linear_combination (P * (phiAst 1 m 0 τ z1 z2 0 - S1)) * hzexp
    · have h2j : 2 * j < 0 := by omega
      have hsh := phiAst_pos_add_tau_mul_neg hm 0 h2j (j * M) hr hτ hz1 hz2
      have hIco1 : Finset.Ico (0 : ℤ) (j * M) = ∅ := Finset.Ico_eq_empty_of_le (by nlinarith)
      have hIco2 : (∑ k ∈ Finset.Ico (j * M) (0 : ℤ),
            cexp (π * I * ((0 : ℝ) + k) * (z1 - z2)) *
              cexp (2 * π * I * τ * (-(((0 : ℝ) + k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus ((0 : ℝ) + k) m τ (z1 + z2) +
                thetaPlus (-((0 : ℝ) + k)) m τ (z1 + z2))) =
          ∑ k ∈ Finset.Ico (j * M) (0 : ℤ),
            cexp (π * I * k * (z1 - z2)) * cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [show (z2 + 2 * (j : ℂ) * τ) = z2 + ((2 * j : ℤ) : ℂ) * τ by push_cast; ring, hsh,
        hIco2]
      simp only [corrTerm, hIco1, Finset.sum_empty, zero_sub, mul_neg, sub_neg_eq_add, mainTerm]
      set P : ℂ := (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j))
      set S2 : ℂ := ∑ k ∈ Finset.Ico (j * M) (0 : ℤ),
        cexp (π * I * k * (z1 - z2)) * cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2))
      linear_combination (P * (phiAst 1 m 0 τ z1 z2 0 + S2)) * hzexp
  have hcorr_sum : Summable corrTerm := by
    have hceq : corrTerm = fun j ↦ mainTerm j -
        (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
          cexp (2 * π * I * j * m * (z1 + z2)) * phiAst 1 m 0 τ z1 (z2 + 2 * j * τ) 0 := by
      ext j; rw [hterm_eq j]; ring
    rw [hceq]
    exact hmain_sum.sub hphi_sum
  have hmain_val : pre * (∑' j : ℤ, mainTerm j) =
      thetaMinus (1 / 2) (m + 1 / 2) τ (m * (z1 - z2) / (m + 1 / 2)) *
        phiAst 1 m 0 τ z1 z2 0 := by
    rw [← (Equiv.neg ℤ).tsum_eq mainTerm, ← tsum_mul_left]
    simp only [Equiv.neg_apply]
    rw [tsum_congr hmain_eq, tsum_mul_right, thetaMinus_def]
  have hcorr_val : -(pre * (∑' j : ℤ, corrTerm j)) =
      ∑' j : ℤ,
        ((∑ k ∈ Finset.Ioc (0 : ℤ) (j * M), prop31Summand m τ z1 z2 j k) -
          ∑ k ∈ Finset.Ioc (j * M) (0 : ℤ), prop31Summand m τ z1 z2 j k) := by
    rw [← (Equiv.neg ℤ).tsum_eq corrTerm, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.neg_apply]
    dsimp only [corrTerm, pre]
    have hpow : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hexp :
        cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
          cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
          ((-1 : ℂ) ^ (-j) *
            cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 - 1 / 2 * (-j : ℤ))) *
            cexp (-2 * π * I * (-j : ℤ) * m * (z1 - z2))) =
        (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2)) *
          cexp (2 * π * I * m * (j + 1 / (4 * (m + 1 / 2))) * (z1 - z2)) := by
      rw [hpow]
      have he : cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
            cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
            (cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 - 1 / 2 * (-j : ℤ))) *
              cexp (-2 * π * I * (-j : ℤ) * m * (z1 - z2))) =
          cexp (2 * π * I * τ * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2)) *
            cexp (2 * π * I * m * (j + 1 / (4 * (m + 1 / 2))) * (z1 - z2)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp [hm1, hm2]
        ring
      calc
        cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
            cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
            ((-1 : ℂ) ^ j *
              cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 - 1 / 2 * (-j : ℤ))) *
              cexp (-2 * π * I * (-j : ℤ) * m * (z1 - z2)))
          = (-1 : ℂ) ^ j * (cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
              cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
              (cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 - 1 / 2 * (-j : ℤ))) *
                cexp (-2 * π * I * (-j : ℤ) * m * (z1 - z2)))) := by ring
        _ = _ := by rw [he]; ring
    have hswap (a b : ℤ) :
        (∑ k ∈ Finset.Ico a b,
            cexp (π * I * k * (z1 - z2)) * cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2))) =
          ∑ k ∈ Finset.Ioc (-b) (-a),
            cexp (-π * I * k * (z1 - z2)) * cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
      refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro k hk; rw [Finset.mem_Ioc] at hk
        exact ⟨-k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, neg_neg k⟩
      · intro k _
        have hkr : ((-k : ℤ) : ℝ) = -(k : ℝ) := by push_cast; ring
        have hkC : ((-k : ℤ) : ℂ) = -(k : ℂ) := by push_cast; ring
        rw [hkr, neg_neg, add_comm (thetaPlus (-k : ℝ) m τ (z1 + z2)), hkC]
        congr 2
        · congr 1; ring
        · congr 2; ring
    have hI1 := hswap 0 ((-j) * M)
    have hI2 := hswap ((-j) * M) 0
    rw [show -((-j) * (M : ℤ)) = j * (M : ℤ) by ring, neg_zero] at hI1 hI2
    have hneg_swap (A S1 S2 : ℂ) : -(A * (S1 - S2)) = A * (S2 - S1) := by ring
    rw [← mul_assoc, hneg_swap, hexp, hI1, hI2, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
      · dsimp only [prop31Summand]; ring
  rw [tsum_congr hterm_eq, hmain_sum.tsum_sub hcorr_sum, mul_sub, hmain_val,
    sub_eq_add_neg, hcorr_val]

/-- **Proposition 3.1** (`\label{m1:prop:2022-917a}`, Eq. `\label{m1:eqn:2022-917d}`):
for $m = M/2 \in \frac12\mathbb{N}_+$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$$\theta_{\frac12, m+\frac12}^{(-)}\Big(\tau, \frac{m(z_1-z_2)}{m+\frac12}\Big)
\Phi^{[m,0]\,\ast}(\tau, z_1, z_2, 0) =$$
$$-\,\Bigg[\sum_{\substack{j, k \in \mathbb{Z} \\ 0 < k \le 2mj}} -
\sum_{\substack{j, k \in \mathbb{Z} \\ 2mj < k \le 0}}\Bigg]
(-1)^j q^{(m+\frac12)(j+\frac{1}{4(m+\frac12)})^2} q^{-\frac{k^2}{4m}}
e^{2\pi i m (j+\frac{1}{4(m+\frac12)})(z_1-z_2)} e^{-\pi i k (z_1-z_2)}
[\theta_{k,m} + \theta_{-k,m}](\tau, z_1+z_2)$$
$$+ i\eta(\tau)^3 \left\{ -\frac{
\theta_{-\frac12, m+\frac12}^{(-)}(\tau, z_1+z_2+\frac{z_1-z_2}{2m+1})}
{\vartheta_{11}(\tau, z_1)}
+ \frac{\theta_{\frac12, m+\frac12}^{(-)}(\tau, z_1+z_2-\frac{z_1-z_2}{2m+1})}
{\vartheta_{11}(\tau, z_2)} \right\}.$$ -/
theorem thetaMinus_mul_phiAst_eq {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    let m : ℝ := (M : ℝ) / 2
    thetaMinus (1 / 2) (m + 1 / 2) τ (m * (z1 - z2) / (m + 1 / 2)) *
        phiAst 1 m 0 τ z1 z2 0 =
      -(∑' j : ℤ,
          ((∑ k ∈ Finset.Ioc (0 : ℤ) (j * M), prop31Summand m τ z1 z2 j k) -
            ∑ k ∈ Finset.Ioc (j * M) (0 : ℤ), prop31Summand m τ z1 z2 j k)) +
        I * ModularForm.eta τ ^ 3 *
          (-(thetaMinus (-(1 / 2)) (m + 1 / 2) τ (z1 + z2 + (z1 - z2) / (2 * m + 1)) /
              vartheta11 τ z1) +
            thetaMinus (1 / 2) (m + 1 / 2) τ (z1 + z2 - (z1 - z2) / (2 * m + 1)) /
              vartheta11 τ z2) := by
  intro m
  have hm : 0 < m := by dsimp [m]; positivity
  have hL := prop31_lhs_split M hM hτ hz1 hz2
  have heq32 := phiAst_sum_eq_phi1_half_sum hm hτ hz1 hz2
  have hr1 := prop31_rhs1 hm hτ hz1 (z2 := z2)
  have hr2 := prop31_rhs2 hm hτ hz2 z1
  have hpre :
      (cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
          cexp (π * I * m / (2 * m + 1) * (z1 - z2))) *
        (cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
          cexp (-(π * I * m / (2 * m + 1) * (z1 - z2)))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  have htot := congrArg
    (cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
      cexp (π * I * m / (2 * m + 1) * (z1 - z2)) * ·) heq32
  rw [hL, mul_add, hr1, hr2] at htot
  have hR_simp :
      cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
          cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
          (-I * cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
            cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) *
            thetaMinus (-(1 / 2)) (m + 1 / 2) τ (z1 + z2 + (z1 - z2) / (2 * m + 1)) *
            (ModularForm.eta τ ^ 3 / vartheta11 τ z1)) +
        cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
          cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
          (I * cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
            cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) *
            thetaMinus (1 / 2) (m + 1 / 2) τ (z1 + z2 - (z1 - z2) / (2 * m + 1)) *
            (ModularForm.eta τ ^ 3 / vartheta11 τ z2)) =
      I * ModularForm.eta τ ^ 3 *
        (-(thetaMinus (-(1 / 2)) (m + 1 / 2) τ (z1 + z2 + (z1 - z2) / (2 * m + 1)) /
            vartheta11 τ z1) +
          thetaMinus (1 / 2) (m + 1 / 2) τ (z1 + z2 - (z1 - z2) / (2 * m + 1)) /
            vartheta11 τ z2) := by
    have ha (A B : ℂ) :
        cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
          cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
          (-I * cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
            cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) * A * B) =
        ((cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
            cexp (π * I * m / (2 * m + 1) * (z1 - z2))) *
          (cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
            cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))))) * (-I * A * B) := by ring
    have hb (C D : ℂ) :
        cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
          cexp (π * I * m / (2 * m + 1) * (z1 - z2)) *
          (I * cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
            cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))) * C * D) =
        ((cexp (2 * π * I * τ * (1 / (16 * (m + 1 / 2)))) *
            cexp (π * I * m / (2 * m + 1) * (z1 - z2))) *
          (cexp (2 * π * I * τ * (-(1 : ℂ) / (16 * (m + 1 / 2)))) *
            cexp (-(π * I * m / (2 * m + 1) * (z1 - z2))))) * (I * C * D) := by ring
    rw [ha, hb, hpre, one_mul, one_mul]
    ring
  rw [hR_simp] at htot
  dsimp only [m]
  rw [← htot]
  ring

end Papers.arxiv_2210_02280
