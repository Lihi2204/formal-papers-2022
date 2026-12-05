module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Uysal, Ilker Inam, Engin Ozkan, "A
   Short Note on the Pell-Lucas-Eisenstein Series", arXiv:2207.06762,
   https://arxiv.org/abs/2207.06762, DOI: https://doi.org/10.1142/S1793557122502199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Pell–Lucas–Eisenstein Series Definitions and Domain

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the definitions and elementary denominator identities for the Pell–Lucas–Eisenstein series studied
in Mine Uysal, Ilker Inam, and Engin Özkan, *A Short Note on the Pell-Lucas-Eisenstein Series*
(`arXiv:2207.06762v1`), built directly on the canonical two-sided integer Pell–Lucas sequence
`Int.pellLucas` from `PaperLib.NumberTheory.FibonacciPolynomial.Lucas`:

* `pellLucasDenom`: the linear denominator $Q_j z + Q_{j - 1}$ for $j \in \mathbb{Z}$ and
  $z \in \mathbb{C}$, together with its imaginary-part lower bound and its evaluation at $z = 2$.
* `pellLucasEisensteinTerm` and `pellLucasEisenstein`: the individual summands
  $(Q_j z + Q_{j - 1})^{-m}$ and the two-sided series
  $Q_m(z) = \sum_{j = -\infty}^{\infty} (Q_j z + Q_{j - 1})^{-m}$, along with its upper half-plane
  restriction `pellLucasEisensteinUpper` and its nonpositive/positive index halves
  `pellLucasEisensteinNeg` and `pellLucasEisensteinPos`.
* `pellLucasDomain`: the domain of complex parameters $z \in \mathbb{C}$ avoiding all denominator
  zeros $Q_j z + Q_{j - 1} = 0$ as well as the Pell–Lucas characteristic roots $1 \pm \sqrt{2}$.
-/

public section

namespace Papers.arxiv_2207_06762

/-- The linear Pell–Lucas denominator $Q_j z + Q_{j - 1}$ for $j \in \mathbb{Z}$ and
$z \in \mathbb{C}$. -/
def pellLucasDenom (j : ℤ) (z : ℂ) : ℂ :=
  (Int.pellLucas j : ℂ) * z + (Int.pellLucas (j - 1) : ℂ)

/-- Definitional unfolding of `pellLucasDenom`. -/
theorem pellLucasDenom_def (j : ℤ) (z : ℂ) :
    pellLucasDenom j z = (Int.pellLucas j : ℂ) * z + (Int.pellLucas (j - 1) : ℂ) := by
  rfl

/-- Simplification rule for `pellLucasDenom`. -/
@[simp, grind =]
theorem pellLucasDenom_apply (j : ℤ) (z : ℂ) :
    pellLucasDenom j z = (Int.pellLucas j : ℂ) * z + (Int.pellLucas (j - 1) : ℂ) := by
  rfl

/-- The $j$-th summand $(Q_j z + Q_{j - 1})^{-m}$ of the Pell–Lucas–Eisenstein series of
integer weight $m \in \mathbb{Z}$. -/
noncomputable def pellLucasEisensteinTerm (m : ℤ) (z : ℂ) (j : ℤ) : ℂ :=
  (pellLucasDenom j z) ^ (-m)

/-- Definitional unfolding of `pellLucasEisensteinTerm`. -/
theorem pellLucasEisensteinTerm_def (m : ℤ) (z : ℂ) (j : ℤ) :
    pellLucasEisensteinTerm m z j = (pellLucasDenom j z) ^ (-m) := by
  rfl

/-- Simplification rule for `pellLucasEisensteinTerm`. -/
@[simp, grind =]
theorem pellLucasEisensteinTerm_apply (m : ℤ) (z : ℂ) (j : ℤ) :
    pellLucasEisensteinTerm m z j = (pellLucasDenom j z) ^ (-m) := by
  rfl

/-- The two-sided Pell–Lucas–Eisenstein series
$Q_m(z) = \sum_{j = -\infty}^{\infty} (Q_j z + Q_{j - 1})^{-m}$ on $\mathbb{C}$. -/
noncomputable def pellLucasEisenstein (m : ℤ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, pellLucasEisensteinTerm m z j

/-- Definitional unfolding of `pellLucasEisenstein`. -/
theorem pellLucasEisenstein_def (m : ℤ) (z : ℂ) :
    pellLucasEisenstein m z = ∑' j : ℤ, pellLucasEisensteinTerm m z j := by
  rfl

/-- Restriction of the Pell–Lucas–Eisenstein series $Q_m$ to the upper half-plane $\mathbb{H}$. -/
noncomputable def pellLucasEisensteinUpper (m : ℤ) (τ : UpperHalfPlane) : ℂ :=
  pellLucasEisenstein m (τ : ℂ)

/-- Definitional unfolding of `pellLucasEisensteinUpper`. -/
theorem pellLucasEisensteinUpper_def (m : ℤ) (τ : UpperHalfPlane) :
    pellLucasEisensteinUpper m τ = pellLucasEisenstein m (τ : ℂ) := by
  rfl

/-- Simplification rule for `pellLucasEisensteinUpper`. -/
@[simp, grind =]
theorem pellLucasEisensteinUpper_apply (m : ℤ) (τ : UpperHalfPlane) :
    pellLucasEisensteinUpper m τ = pellLucasEisenstein m (τ : ℂ) := by
  rfl

/-- The nonpositive-index half $\sum_{j \le 0} (Q_j z + Q_{j - 1})^{-m}$ of the
Pell–Lucas–Eisenstein series. -/
noncomputable def pellLucasEisensteinNeg (m : ℤ) (z : ℂ) : ℂ :=
  ∑' j : {n : ℤ // n ≤ 0}, pellLucasEisensteinTerm m z j.1

/-- Definitional unfolding of `pellLucasEisensteinNeg`. -/
theorem pellLucasEisensteinNeg_def (m : ℤ) (z : ℂ) :
    pellLucasEisensteinNeg m z = ∑' j : {n : ℤ // n ≤ 0}, pellLucasEisensteinTerm m z j.1 := by
  rfl

private def negIntEquivNat : ℕ ≃ {n : ℤ // n ≤ 0} where
  toFun k := ⟨-(k : ℤ), by omega⟩
  invFun j := (-j.1).toNat
  left_inv k := by simp
  right_inv j := by
    ext
    dsimp
    have hj := j.2
    omega

/-- Reindexing the nonpositive-index half of the Pell–Lucas–Eisenstein series over $\mathbb{N}$ via
$k \mapsto -k$. -/
theorem pellLucasEisensteinNeg_eq_tsum_nat (m : ℤ) (z : ℂ) :
    pellLucasEisensteinNeg m z = ∑' k : ℕ, pellLucasEisensteinTerm m z (-(k : ℤ)) := by
  rw [pellLucasEisensteinNeg_def, ← negIntEquivNat.tsum_eq]
  rfl

/-- The positive-index half $\sum_{j \ge 1} (Q_j z + Q_{j - 1})^{-m}$ of the
Pell–Lucas–Eisenstein series. -/
noncomputable def pellLucasEisensteinPos (m : ℤ) (z : ℂ) : ℂ :=
  ∑' j : {n : ℤ // 1 ≤ n}, pellLucasEisensteinTerm m z j.1

/-- Definitional unfolding of `pellLucasEisensteinPos`. -/
theorem pellLucasEisensteinPos_def (m : ℤ) (z : ℂ) :
    pellLucasEisensteinPos m z = ∑' j : {n : ℤ // 1 ≤ n}, pellLucasEisensteinTerm m z j.1 := by
  rfl

private def posIntEquivNat : ℕ ≃ {n : ℤ // 1 ≤ n} where
  toFun k := ⟨((k + 1 : ℕ) : ℤ), by omega⟩
  invFun j := (j.1 - 1).toNat
  left_inv k := by simp
  right_inv j := by
    ext
    dsimp
    have hj := j.2
    omega

/-- Reindexing the positive-index half of the Pell–Lucas–Eisenstein series over $\mathbb{N}$ via
$k \mapsto k + 1$. -/
theorem pellLucasEisensteinPos_eq_tsum_nat (m : ℤ) (z : ℂ) :
    pellLucasEisensteinPos m z = ∑' k : ℕ, pellLucasEisensteinTerm m z ((k + 1 : ℕ) : ℤ) := by
  rw [pellLucasEisensteinPos_def, ← posIntEquivNat.tsum_eq]
  rfl

/-- The domain of complex numbers $z \in \mathbb{C}$ where every Pell–Lucas denominator
$Q_j z + Q_{j - 1}$ is nonzero and $z \ne 1 \pm \sqrt{2}$. -/
def pellLucasDomain : Set ℂ :=
  {z : ℂ |
    (∀ j : ℤ, pellLucasDenom j z ≠ 0) ∧
      z ≠ ((1 - Real.sqrt 2 : ℝ) : ℂ) ∧ z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ)}

/-- Definitional unfolding of `pellLucasDomain`. -/
theorem pellLucasDomain_def :
    pellLucasDomain =
      {z : ℂ |
        (∀ j : ℤ, pellLucasDenom j z ≠ 0) ∧
          z ≠ ((1 - Real.sqrt 2 : ℝ) : ℂ) ∧ z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ)} := by
  rfl

/-- Membership characterization for `pellLucasDomain`. -/
theorem mem_pellLucasDomain_iff {z : ℂ} :
    z ∈ pellLucasDomain ↔
      (∀ j : ℤ, pellLucasDenom j z ≠ 0) ∧
        z ≠ ((1 - Real.sqrt 2 : ℝ) : ℂ) ∧ z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
  rw [pellLucasDomain_def]
  rfl

/-- The imaginary part of $Q_j z + Q_{j - 1}$ equals $Q_j \mathrm{Im}(z)$. -/
theorem pellLucasDenom_im (j : ℤ) (z : ℂ) :
    (pellLucasDenom j z).im = (Int.pellLucas j : ℝ) * z.im := by
  simp [pellLucasDenom_apply]

/-- Lower bound $|Q_j| |\mathrm{Im}(z)| \le \|Q_j z + Q_{j - 1}\|$ from the imaginary part
of the Pell–Lucas denominator. -/
theorem abs_mul_im_le_norm_pellLucasDenom (j : ℤ) (z : ℂ) :
    |(Int.pellLucas j : ℝ)| * |z.im| ≤ ‖pellLucasDenom j z‖ := by
  calc
    |(Int.pellLucas j : ℝ)| * |z.im| = |(Int.pellLucas j : ℝ) * z.im| := (abs_mul _ _).symm
    _ = |(pellLucasDenom j z).im| := by rw [pellLucasDenom_im]
    _ ≤ ‖pellLucasDenom j z‖ := Complex.abs_im_le_norm _

/-- Evaluation of the Pell–Lucas denominator at $z = 2$:
$Q_j \cdot 2 + Q_{j - 1} = Q_{j + 1}$. -/
theorem pellLucasDenom_two (j : ℤ) :
    pellLucasDenom j 2 = (Int.pellLucas (j + 1) : ℂ) := by
  have h := congrArg (Int.cast : ℤ → ℂ) (Int.pellLucas_add_one j)
  push_cast at h
  rw [pellLucasDenom_apply, h]
  ring

end Papers.arxiv_2207_06762

end
