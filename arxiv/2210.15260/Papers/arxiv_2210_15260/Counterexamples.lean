module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15260.Biorthogonality
public import Papers.arxiv_2210_15260.AdjointOperators
public import Papers.arxiv_2210_15260.PastroAlgebra

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Source Discrepancies and Intended-Domain Non-Vacuity Witnesses

Compiling real-field (`ℝ`) counterexamples at generic real $q$ with nonzero parameters $a \ne 0$,
$b \ne 0$ documenting the three errata items in `README.md#formalization-notes` for
`main.tex` (`arXiv:2210.15260v1`), together with concrete
intended-domain joint non-vacuity witnesses at $(N, q, a, b) = (3, 2, 1/4, 1/3)$ over `ℝ`, proved
under standard Lean axioms.

## Main declarations

* **Parameter non-degeneracy counterexamples at generic $q = 2 \in \mathbb{R}$**:
  `Papers.arxiv_2210_15260.qPochhammer_two_self_ne_zero`,
  `Papers.arxiv_2210_15260.not_exists_monic_deg_one_gevp_at_b_eq_one`,
  `Papers.arxiv_2210_15260.monic_deg_one_gevp_at_a_eq_one_b_eq_one`,
  `Papers.arxiv_2210_15260.exists_ne_monic_deg_one_gevp_at_a_eq_one_b_eq_one`,
  `Papers.arxiv_2210_15260.not_exists_monic_deg_two_gevp_at_bq_eq_one`,
  `Papers.arxiv_2210_15260.qPochhammer_half_two_two_eq_zero`,
  `Papers.arxiv_2210_15260.three_term_rec_denom_zero_at_bq_eq_one`.
* **Finite-grid $b$-parameter degeneracies under $a = q^{1 - N} \ne 0$ and $b \ne 0$**:
  `Papers.arxiv_2210_15260.not_exists_monic_deg_one_gevp_at_trunc_b_eq_one`,
  `Papers.arxiv_2210_15260.not_exists_monic_deg_two_gevp_at_trunc_bq_eq_one`,
  `Papers.arxiv_2210_15260.qPochhammer_weight_denom_zero_at_b_eq_one`,
  `Papers.arxiv_2210_15260.qPochhammer_weight_denom_zero_at_trunc_bq_eq_one`,
  `Papers.arxiv_2210_15260.qPochhammer_partner_denom_zero_at_b_eq_q`,
  `Papers.arxiv_2210_15260.qPochhammer_partner_prefactor_zero_at_b_eq_q`.
* **Terminating $q$-binomial upper-parameter sign discrepancy at $q = 1/2, z = 1/4, n = 1$**:
  `Papers.arxiv_2210_15260.qPochhammer_half_self_ne_zero`,
  `Papers.arxiv_2210_15260.basicHypergeom_pow_one_eval`,
  `Papers.arxiv_2210_15260.qPochhammer_inv_half_mul_quarter`,
  `Papers.arxiv_2210_15260.basicHypergeom_pow_one_ne_qPochhammer`,
  `Papers.arxiv_2210_15260.basicHypergeom_zpow_neg_one_eval`,
  `Papers.arxiv_2210_15260.basicHypergeom_zpow_neg_one_eq_qPochhammer`.
* **Intended-domain non-vacuity witnesses at $(N, q, a, b) = (3, 2, 1/4, 1/3)$**:
  `Papers.arxiv_2210_15260.qPochhammer_witness_b_ext_ne_zero`,
  `Papers.arxiv_2210_15260.qPochhammer_witness_b_ne_zero`,
  `Papers.arxiv_2210_15260.qPochhammer_witness_z_ne_zero`,
  `Papers.arxiv_2210_15260.pastroWeight_witness_ne_zero`,
  `Papers.arxiv_2210_15260.pastroNorm_witness_ne_zero`,
  `Papers.arxiv_2210_15260.qGrid_witness_injective`,
  `Papers.arxiv_2210_15260.opXScaled_mul_opYScaled_ne_witness`,
  `Papers.arxiv_2210_15260.pastroX_mul_pastroY_ne_witness`,
  `Papers.arxiv_2210_15260.intended_domain_nonvacuity_witness`.

## Source correspondence

* `main.tex` (`arXiv:2210.15260v1`, under standard Lean axioms):
  `\label{GEVP XY}`,
  and `\label{bin trm}` counterexamples and real-line intended-domain witnesses.

## Formalization Notes

* Documents Notes 1–3 of `README.md#formalization-notes` with compiling counterexamples over
  `ℝ` under all standing paper assumptions ($q$ generic real, $a \ne 0$, $b \ne 0$).
-/

public section

namespace Papers.arxiv_2210_15260

noncomputable section

/-! ### 1. Generic Real $q$ and Parameter Non-Degeneracy Counterexamples -/

/-- The real parameter `q = 2` is generic: `(2; 2)_m ≠ 0` for every natural number `m`. -/
theorem qPochhammer_two_self_ne_zero (m : ℕ) : TauCeti.qPochhammer (2 : ℝ) 2 m ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ hk ↦ ?_
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  linarith

private lemma monic_natDegree_one_eq {p : Polynomial ℝ} (hm : p.Monic) (hd : p.natDegree = 1) :
    p = Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext k
  rcases k with _ | _ | k
  · simp
  · have hlead : p.coeff 1 = 1 := by
      rw [← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]
    simp [hlead]
  · have hzero : p.coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hzero, Polynomial.coeff_X]

private lemma monic_natDegree_two_eq {p : Polynomial ℝ} (hm : p.Monic) (hd : p.natDegree = 2) :
    p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
  ext k
  rcases k with _ | _ | _ | k
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · have hlead : p.coeff 2 = 1 := by
      rw [← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]
    simp [hlead, Polynomial.coeff_X_pow]
  · have hzero : p.coeff (k + 3) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hzero, Polynomial.coeff_X_pow]

private lemma opXPoly_one_real (b q : ℝ) :
    opXPoly b q (1 : Polynomial ℝ) = Polynomial.C (1 - b) * Polynomial.X := by
  have h := opXPoly_X_pow b q 0
  simpa using h

private lemma opYPoly_one_real (a b q : ℝ) :
    opYPoly a b q (1 : Polynomial ℝ) = Polynomial.C (1 - b⁻¹) * Polynomial.X := by
  have h := opYPoly_X_pow a b q 0
  simpa using h

private lemma opXPoly_C_real (b q c : ℝ) :
    opXPoly b q (Polynomial.C c) = Polynomial.C (c * (1 - b)) * Polynomial.X := by
  have hc : Polynomial.C c = c • (1 : Polynomial ℝ) := by
    rw [Polynomial.smul_eq_C_mul, mul_one]
  rw [hc, map_smul, opXPoly_one_real, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]

private lemma opYPoly_C_real (a b q c : ℝ) :
    opYPoly a b q (Polynomial.C c) = Polynomial.C (c * (1 - b⁻¹)) * Polynomial.X := by
  have hc : Polynomial.C c = c • (1 : Polynomial ℝ) := by
    rw [Polynomial.smul_eq_C_mul, mul_one]
  rw [hc, map_smul, opYPoly_one_real, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]

private lemma opXPoly_X_real (b q : ℝ) :
    opXPoly b q Polynomial.X =
      Polynomial.C (q⁻¹ - b) * Polynomial.X ^ 2 +
        Polynomial.C (q * (1 - q⁻¹)) * Polynomial.X := by
  have h := opXPoly_X_pow b q 1
  simpa using h

private lemma opYPoly_X_real (a b q : ℝ) :
    opYPoly a b q Polynomial.X =
      Polynomial.C (q - b⁻¹) * Polynomial.X ^ 2 +
        Polynomial.C (a⁻¹ * q * (1 - q)) * Polynomial.X := by
  have h := opYPoly_X_pow a b q 1
  simpa using h

private lemma opXPoly_X_add_C_at_b_one (c : ℝ) :
    opXPoly (1 : ℝ) 2 (Polynomial.X + Polynomial.C c) =
      Polynomial.C (-(1 / 2 : ℝ)) * Polynomial.X ^ 2 + Polynomial.X := by
  rw [map_add, opXPoly_X_real, opXPoly_C_real]
  norm_num

private lemma opYPoly_X_add_C_at_b_one (a c : ℝ) :
    opYPoly a (1 : ℝ) 2 (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ 2 + Polynomial.C (-(2 * a⁻¹)) * Polynomial.X := by
  rw [map_add, opYPoly_X_real, opYPoly_C_real]
  have h1 : (2 : ℝ) - (1 : ℝ)⁻¹ = 1 := by norm_num
  have h2 : a⁻¹ * (2 : ℝ) * (1 - 2) = -(2 * a⁻¹) := by ring
  have h3 : c * (1 - (1 : ℝ)⁻¹) = 0 := by norm_num
  rw [h1, h2, h3, map_one, one_mul, map_zero, zero_mul, add_zero]

/-- At generic real `q = 2` with degenerate parameter `b = 1` and `a = 3`, no monic degree-`1`
real polynomial solves the generalized eigenvalue problem `opYPoly 3 1 2 p = lam • opXPoly 1 2 p`
for any real eigenvalue `lam`. -/
theorem not_exists_monic_deg_one_gevp_at_b_eq_one :
    ¬ ∃ (p : Polynomial ℝ) (lam : ℝ), p.Monic ∧ p.natDegree = 1 ∧
      opYPoly (3 : ℝ) 1 2 p = lam • opXPoly (1 : ℝ) 2 p := by
  rintro ⟨p, lam, hm, hd, hgevp⟩
  have hp := monic_natDegree_one_eq hm hd
  rw [hp, opYPoly_X_add_C_at_b_one, opXPoly_X_add_C_at_b_one] at hgevp
  have h2 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 2) hgevp
  have h1 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 1) hgevp
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul] at h2 h1
  norm_num at h2 h1
  linarith

/-- At generic real `q = 2` with resonant parameters `a = 1` and `b = 1`, every monic linear
polynomial `X + C c` (`c : ℝ`) is a degree-`1` solution of the generalized eigenvalue problem with
eigenvalue `pastroEigenvalue 1 2 1 = -2`. -/
theorem monic_deg_one_gevp_at_a_eq_one_b_eq_one (c : ℝ) :
    (Polynomial.X + Polynomial.C c).Monic ∧
      (Polynomial.X + Polynomial.C c).natDegree = 1 ∧
      opYPoly (1 : ℝ) 1 2 (Polynomial.X + Polynomial.C c) =
        pastroEigenvalue (1 : ℝ) 2 1 • opXPoly (1 : ℝ) 2 (Polynomial.X + Polynomial.C c) := by
  refine ⟨Polynomial.monic_X_add_C c, Polynomial.natDegree_X_add_C c, ?_⟩
  rw [opYPoly_X_add_C_at_b_one, opXPoly_X_add_C_at_b_one, pastroEigenvalue_def,
    Polynomial.smul_eq_C_mul, mul_add, ← mul_assoc, ← map_mul]
  have h1 : (-(1 : ℝ)⁻¹ * (2 : ℝ) ^ (1 : ℕ)) * (-(1 / 2 : ℝ)) = 1 := by norm_num
  have h2 : -((2 : ℝ) * (1 : ℝ)⁻¹) = -(1 : ℝ)⁻¹ * (2 : ℝ) ^ (1 : ℕ) := by norm_num
  rw [h1, h2, map_one, one_mul]

/-- Failure of monic GEVP uniqueness at generic real `q = 2` when `a = 1` and `b = 1`: there exist
two distinct monic degree-`1` real polynomials solving the generalized eigenvalue problem for
`pastroEigenvalue 1 2 1`. -/
theorem exists_ne_monic_deg_one_gevp_at_a_eq_one_b_eq_one :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁ ≠ p₂ ∧ p₁.Monic ∧ p₂.Monic ∧ p₁.natDegree = 1 ∧ p₂.natDegree = 1 ∧
        opYPoly (1 : ℝ) 1 2 p₁ = pastroEigenvalue (1 : ℝ) 2 1 • opXPoly (1 : ℝ) 2 p₁ ∧
        opYPoly (1 : ℝ) 1 2 p₂ = pastroEigenvalue (1 : ℝ) 2 1 • opXPoly (1 : ℝ) 2 p₂ := by
  refine ⟨Polynomial.X + Polynomial.C 0, Polynomial.X + Polynomial.C 1, ?_,
    (monic_deg_one_gevp_at_a_eq_one_b_eq_one 0).1,
    (monic_deg_one_gevp_at_a_eq_one_b_eq_one 1).1,
    (monic_deg_one_gevp_at_a_eq_one_b_eq_one 0).2.1,
    (monic_deg_one_gevp_at_a_eq_one_b_eq_one 1).2.1,
    (monic_deg_one_gevp_at_a_eq_one_b_eq_one 0).2.2,
    (monic_deg_one_gevp_at_a_eq_one_b_eq_one 1).2.2⟩
  intro heq
  have h0 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 0) heq
  simp at h0

/-- At generic real `q = 2` with `b = 1 / 2` and `a = 3` (where `1 - b * q ^ 1 = 0`), no monic
degree-`2` real polynomial solves the generalized eigenvalue problem
`opYPoly 3 (1 / 2) 2 p = lam • opXPoly (1 / 2) 2 p` for any real eigenvalue `lam`. -/
theorem not_exists_monic_deg_two_gevp_at_bq_eq_one :
    ¬ ∃ (p : Polynomial ℝ) (lam : ℝ), p.Monic ∧ p.natDegree = 2 ∧
      opYPoly (3 : ℝ) (1 / 2) 2 p = lam • opXPoly (1 / 2 : ℝ) 2 p := by
  rintro ⟨p, lam, hm, hd, hgevp⟩
  have hp := monic_natDegree_two_eq hm hd
  set c₁ : ℝ := p.coeff 1
  set c₀ : ℝ := p.coeff 0
  have hX : opXPoly (1 / 2 : ℝ) 2 p =
      Polynomial.C (-(1 / 4 : ℝ)) * Polynomial.X ^ 3 +
        Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (c₁ + (1 / 2 : ℝ) * c₀) * Polynomial.X := by
    rw [hp, map_add, map_add, ← Polynomial.smul_eq_C_mul, map_smul, opXPoly_X_pow, opXPoly_X_real,
      opXPoly_C_real, Polynomial.smul_eq_C_mul]
    have ha : ((2 : ℝ) ^ (2 : ℕ))⁻¹ - (1 / 2 : ℝ) = -(1 / 4 : ℝ) := by norm_num
    have hb : (2 : ℝ) * (1 - ((2 : ℝ) ^ (2 : ℕ))⁻¹) = (3 / 2 : ℝ) := by norm_num
    have hc : (2 : ℝ)⁻¹ - (1 / 2 : ℝ) = 0 := by norm_num
    have hd' : (2 : ℝ) * (1 - (2 : ℝ)⁻¹) = 1 := by norm_num
    have he : c₀ * (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) * c₀ := by ring
    rw [ha, hb, hc, hd', he, map_zero, zero_mul, zero_add, map_one, one_mul, map_add, add_mul,
      add_assoc]
  have hY : opYPoly (3 : ℝ) (1 / 2) 2 p =
      Polynomial.C (2 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (-(2 : ℝ)) * Polynomial.X ^ 2 +
        Polynomial.C (-(2 / 3 : ℝ) * c₁ - c₀) * Polynomial.X := by
    rw [hp, map_add, map_add, ← Polynomial.smul_eq_C_mul, map_smul, opYPoly_X_pow, opYPoly_X_real,
      opYPoly_C_real, Polynomial.smul_eq_C_mul]
    have ha : (2 : ℝ) ^ (2 : ℕ) - (1 / 2 : ℝ)⁻¹ = (2 : ℝ) := by norm_num
    have hb : (3 : ℝ)⁻¹ * (2 : ℝ) * (1 - (2 : ℝ) ^ (2 : ℕ)) = -(2 : ℝ) := by norm_num
    have hc : (2 : ℝ) - (1 / 2 : ℝ)⁻¹ = 0 := by norm_num
    have hd' : (3 : ℝ)⁻¹ * (2 : ℝ) * (1 - (2 : ℝ)) = -(2 / 3 : ℝ) := by norm_num
    have he : c₀ * (1 - (1 / 2 : ℝ)⁻¹) = -c₀ := by norm_num
    rw [ha, hb, hc, hd', he, map_zero, zero_mul, zero_add]
    simp only [map_sub, map_neg, map_mul]
    ring
  rw [hX, hY] at hgevp
  have h3 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 3) hgevp
  have h2 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 2) hgevp
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul] at h3 h2
  norm_num at h3 h2
  linarith

/-- At `b = 1 / 2` and `q = 2`, the length-`2` $q$-Pochhammer symbol `(b; q)_2` vanishes. -/
theorem qPochhammer_half_two_two_eq_zero : TauCeti.qPochhammer (1 / 2 : ℝ) 2 2 = 0 := by
  rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
  norm_num

/-- At `b = 1 / 2` and `q = 2`, the denominator factor `1 - b * q ^ 1` appearing in the
three-term recurrence coefficients vanishes. -/
theorem three_term_rec_denom_zero_at_bq_eq_one : 1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (1 : ℕ) = 0 := by
  norm_num

/-! ### 2. Finite-Grid $b$-Parameter Degeneracies under $a = q^{1 - N} \ne 0$ and $b \ne 0$ -/

/-- Under the truncation relation `a = 2 ^ (1 - 2) = 1 / 2` (`N = 2`, generic real `q = 2`) with
nonzero `b = 1`, no monic degree-`1` real polynomial solves the generalized eigenvalue problem
`opYPoly (1 / 2) 1 2 p = lam • opXPoly 1 2 p` for any real eigenvalue `lam`. -/
theorem not_exists_monic_deg_one_gevp_at_trunc_b_eq_one :
    ¬ ∃ (p : Polynomial ℝ) (lam : ℝ), p.Monic ∧ p.natDegree = 1 ∧
      opYPoly (1 / 2 : ℝ) 1 2 p = lam • opXPoly (1 : ℝ) 2 p := by
  rintro ⟨p, lam, hm, hd, hgevp⟩
  have hp := monic_natDegree_one_eq hm hd
  rw [hp, opYPoly_X_add_C_at_b_one, opXPoly_X_add_C_at_b_one] at hgevp
  have h2 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 2) hgevp
  have h1 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 1) hgevp
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul] at h2 h1
  norm_num at h2 h1
  linarith

/-- Under the truncation relation `a = 2 ^ (1 - 3) = 1 / 4` (`N = 3`, generic real `q = 2`) with
nonzero `b = 1 / 2` (`b ≠ 1`, `b ≠ a`), no monic degree-`2` (`2 < N`) real polynomial solves the
generalized eigenvalue problem `opYPoly (1 / 4) (1 / 2) 2 p = lam • opXPoly (1 / 2) 2 p` for any
real eigenvalue `lam`. -/
theorem not_exists_monic_deg_two_gevp_at_trunc_bq_eq_one :
    ¬ ∃ (p : Polynomial ℝ) (lam : ℝ), p.Monic ∧ p.natDegree = 2 ∧
      opYPoly (1 / 4 : ℝ) (1 / 2) 2 p = lam • opXPoly (1 / 2 : ℝ) 2 p := by
  rintro ⟨p, lam, hm, hd, hgevp⟩
  have hp := monic_natDegree_two_eq hm hd
  set c₁ : ℝ := p.coeff 1
  set c₀ : ℝ := p.coeff 0
  have hX : opXPoly (1 / 2 : ℝ) 2 p =
      Polynomial.C (-(1 / 4 : ℝ)) * Polynomial.X ^ 3 +
        Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (c₁ + (1 / 2 : ℝ) * c₀) * Polynomial.X := by
    rw [hp, map_add, map_add, ← Polynomial.smul_eq_C_mul, map_smul, opXPoly_X_pow, opXPoly_X_real,
      opXPoly_C_real, Polynomial.smul_eq_C_mul]
    have ha : ((2 : ℝ) ^ (2 : ℕ))⁻¹ - (1 / 2 : ℝ) = -(1 / 4 : ℝ) := by norm_num
    have hb : (2 : ℝ) * (1 - ((2 : ℝ) ^ (2 : ℕ))⁻¹) = (3 / 2 : ℝ) := by norm_num
    have hc : (2 : ℝ)⁻¹ - (1 / 2 : ℝ) = 0 := by norm_num
    have hd' : (2 : ℝ) * (1 - (2 : ℝ)⁻¹) = 1 := by norm_num
    have he : c₀ * (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) * c₀ := by ring
    rw [ha, hb, hc, hd', he, map_zero, zero_mul, zero_add, map_one, one_mul, map_add, add_mul,
      add_assoc]
  have hY : opYPoly (1 / 4 : ℝ) (1 / 2) 2 p =
      Polynomial.C (2 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (-(24 : ℝ)) * Polynomial.X ^ 2 +
        Polynomial.C (-(8 : ℝ) * c₁ - c₀) * Polynomial.X := by
    rw [hp, map_add, map_add, ← Polynomial.smul_eq_C_mul, map_smul, opYPoly_X_pow, opYPoly_X_real,
      opYPoly_C_real, Polynomial.smul_eq_C_mul]
    have ha : (2 : ℝ) ^ (2 : ℕ) - (1 / 2 : ℝ)⁻¹ = (2 : ℝ) := by norm_num
    have hb : (1 / 4 : ℝ)⁻¹ * (2 : ℝ) * (1 - (2 : ℝ) ^ (2 : ℕ)) = -(24 : ℝ) := by norm_num
    have hc : (2 : ℝ) - (1 / 2 : ℝ)⁻¹ = 0 := by norm_num
    have hd' : (1 / 4 : ℝ)⁻¹ * (2 : ℝ) * (1 - (2 : ℝ)) = -(8 : ℝ) := by norm_num
    have he : c₀ * (1 - (1 / 2 : ℝ)⁻¹) = -c₀ := by norm_num
    rw [ha, hb, hc, hd', he, map_zero, zero_mul, zero_add]
    simp only [map_sub, map_neg, map_mul]
    ring
  rw [hX, hY] at hgevp
  have h3 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 3) hgevp
  have h2 := congrArg (fun r : Polynomial ℝ ↦ r.coeff 2) hgevp
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul] at h3 h2
  norm_num at h3 h2
  linarith

/-- At `N = 2`, `b = 1`, and `q = 2`, the discrete weight denominator `(b; q)_{N - 1}`
vanishes. -/
theorem qPochhammer_weight_denom_zero_at_b_eq_one :
    TauCeti.qPochhammer (1 : ℝ) 2 (2 - 1) = 0 := by
  simp [TauCeti.qPochhammer_one]

/-- At `N = 3`, `b = 1 / 2` (`b ≠ 0`, `b ≠ 1`), and `q = 2`, the discrete weight denominator
`(b; q)_{N - 1} = (1 / 2; 2)_2` vanishes. -/
theorem qPochhammer_weight_denom_zero_at_trunc_bq_eq_one :
    TauCeti.qPochhammer (1 / 2 : ℝ) 2 (3 - 1) = 0 :=
  qPochhammer_half_two_two_eq_zero

/-- At `b = q = 2` and `n = 1`, the partner `${}_2\phi_1` denominator factor
`(b⁻¹ * q ^ (2 - n); q)_1` vanishes. -/
theorem qPochhammer_partner_denom_zero_at_b_eq_q :
    TauCeti.qPochhammer ((2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 - (1 : ℤ))) 2 1 = 0 := by
  rw [TauCeti.qPochhammer_one]
  norm_num

/-- At `b = q = 2`, the partner prefactor $q$-Pochhammer symbol `(b * q⁻¹; q)_1` also vanishes. -/
theorem qPochhammer_partner_prefactor_zero_at_b_eq_q :
    TauCeti.qPochhammer ((2 : ℝ) * (2 : ℝ)⁻¹) 2 1 = 0 := by
  rw [TauCeti.qPochhammer_one]
  norm_num

/-! ### 3. Upper-Parameter Sign Discrepancy in the Terminating $q$-Binomial Identity -/

/-- The real parameter `q = 1 / 2` inside the open unit disk is generic: `(1/2; 1/2)_m ≠ 0` for
every natural number `m`. -/
theorem qPochhammer_half_self_ne_zero (m : ℕ) :
    TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m ≠ 0 :=
  QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) m

/-- Evaluation of the positive-exponent series `${}_1\phi_0(q^1; -; q, z)` at `q = 1 / 2` and
`z = 1 / 4`, yielding `1 / (1 - 1 / 4) = 4 / 3`. -/
theorem basicHypergeom_pow_one_eval :
    QCalculus.basicHypergeom ![(1 / 2 : ℝ) ^ (1 : ℕ)] ![] (1 / 2 : ℝ) (1 / 4 : ℝ) = 4 / 3 := by
  rw [QCalculus.basicHypergeom_one_zero_eq_tsum,
    QCalculus.tsum_qBinomial_pow 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      (by norm_num : ‖(1 / 4 : ℝ)‖ < 1),
    TauCeti.qPochhammer_one]
  norm_num

/-- Evaluation of the right-hand side `(q⁻¹ * z; q)_1` at `q = 1 / 2` and `z = 1 / 4`, yielding
`1 / 2`. -/
theorem qPochhammer_inv_half_mul_quarter :
    TauCeti.qPochhammer ((1 / 2 : ℝ)⁻¹ * (1 / 4 : ℝ)) (1 / 2 : ℝ) 1 = 1 / 2 := by
  rw [TauCeti.qPochhammer_one]
  norm_num

/-- Disproof of the positive-exponent identity `${}_1\phi_0(q^n; -; q, z) = (q^{-n} z; q)_n` over
`ℝ` at generic real `q = 1 / 2`, `z = 1 / 4`, and `n = 1` (`4 / 3 ≠ 1 / 2`). -/
theorem basicHypergeom_pow_one_ne_qPochhammer :
    QCalculus.basicHypergeom ![(1 / 2 : ℝ) ^ (1 : ℕ)] ![] (1 / 2 : ℝ) (1 / 4 : ℝ) ≠
      TauCeti.qPochhammer ((1 / 2 : ℝ)⁻¹ * (1 / 4 : ℝ)) (1 / 2 : ℝ) 1 := by
  rw [basicHypergeom_pow_one_eval, qPochhammer_inv_half_mul_quarter]
  norm_num

/-- Evaluation of the repaired terminating series `${}_1\phi_0(q^{-1}; -; q, z)` at `q = 1 / 2`
and `z = 1 / 4`, yielding `1 / 2`. -/
theorem basicHypergeom_zpow_neg_one_eval :
    QCalculus.basicHypergeom ![(1 / 2 : ℝ) ^ (-(1 : ℤ))] ![] (1 / 2 : ℝ) (1 / 4 : ℝ) = 1 / 2 := by
  have hinv : ![(1 / 2 : ℝ) ^ (-(1 : ℤ))] (0 : Fin 1) = ((1 / 2 : ℝ) ^ (1 : ℕ))⁻¹ := by
    simp
  rw [QCalculus.basicHypergeom_eq_sum_range_of_inv_pow ![] (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (1 / 4 : ℝ) 1 0 hinv,
    Finset.sum_range_succ, Finset.sum_range_one, QCalculus.basicHypergeomTerm_zero,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_zero]
  simp only [Matrix.cons_val_zero, Nat.cast_zero, Nat.cast_one, add_zero, sub_self, zpow_zero,
    mul_one, pow_one, zpow_neg, zpow_one, TauCeti.qPochhammer_one]
  norm_num

/-- With the repaired negative upper-parameter exponent `q ^ (-1)`, the terminating $q$-binomial
identity holds at `q = 1 / 2`, `z = 1 / 4`, and `n = 1`. -/
theorem basicHypergeom_zpow_neg_one_eq_qPochhammer :
    QCalculus.basicHypergeom ![(1 / 2 : ℝ) ^ (-(1 : ℤ))] ![] (1 / 2 : ℝ) (1 / 4 : ℝ) =
      TauCeti.qPochhammer ((1 / 2 : ℝ)⁻¹ * (1 / 4 : ℝ)) (1 / 2 : ℝ) 1 := by
  rw [basicHypergeom_zpow_neg_one_eval, qPochhammer_inv_half_mul_quarter]

/-! ### 4. Intended-Domain Non-Vacuity Witnesses at $(N, q, a, b) = (3, 2, 1/4, 1/3)$ -/

/-- Extended parameter nonvanishing `((1 / 3) * 2⁻¹; 2)_4 ≠ 0` at the intended-domain witness
`(N, q, a, b) = (3, 2, 1 / 4, 1 / 3)` over `ℝ`. -/
theorem qPochhammer_witness_b_ext_ne_zero :
    TauCeti.qPochhammer ((1 / 3 : ℝ) * (2 : ℝ)⁻¹) 2 (3 + 1) ≠ 0 := by
  rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_one]
  norm_num

/-- Nonvanishing `(1 / 3; 2)_n ≠ 0` for all `n ≤ 3` at the witness parameters. -/
theorem qPochhammer_witness_b_ne_zero {n : ℕ} (hn : n ≤ 3) :
    TauCeti.qPochhammer (1 / 3 : ℝ) 2 n ≠ 0 :=
  qPochhammer_ne_zero_of_le
    (qPochhammer_ne_zero_of_mul_inv_succ (by norm_num : (2 : ℝ) ≠ 0)
      qPochhammer_witness_b_ext_ne_zero)
    hn

/-- Nonvanishing of `(a⁻¹ * b * q ^ (-n); q)_{n + 1}` for all `n < 3` at the witness parameters
`(a, b, q) = (1 / 4, 1 / 3, 2)`. -/
theorem qPochhammer_witness_z_ne_zero {n : ℕ} (hn : n < 3) :
    TauCeti.qPochhammer ((1 / 4 : ℝ)⁻¹ * (1 / 3 : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) 2 (n + 1) ≠ 0 := by
  interval_cases n
  · rw [TauCeti.qPochhammer_one]; norm_num
  · rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num
  · rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num

/-- Every discrete grid weight `pastroWeight 3 (1 / 3) 2 s` is nonzero on `Fin 3`. -/
theorem pastroWeight_witness_ne_zero (s : Fin 3) :
    pastroWeight 3 (1 / 3 : ℝ) 2 s ≠ 0 :=
  pastroWeight_ne_zero (by norm_num) (qPochhammer_two_self_ne_zero 3) (by norm_num)
    (qPochhammer_pred_ne_zero_of_mul_inv_succ (by norm_num : (2 : ℝ) ≠ 0)
      qPochhammer_witness_b_ext_ne_zero)
    s

/-- Every biorthogonality normalization constant `pastroNorm (1 / 4) (1 / 3) 2 n` is nonzero for
`n < 3`. -/
theorem pastroNorm_witness_ne_zero {n : ℕ} (hn : n < 3) :
    pastroNorm (1 / 4 : ℝ) (1 / 3 : ℝ) 2 n ≠ 0 := by
  have ha : (1 / 4 : ℝ) = (2 : ℝ) ^ (1 - (3 : ℤ)) := by norm_num
  rw [ha]
  exact pastroNorm_trunc_ne_zero (by norm_num) (qPochhammer_two_self_ne_zero 3)
    (qPochhammer_pred_ne_zero_of_mul_inv_succ (by norm_num : (2 : ℝ) ≠ 0)
      qPochhammer_witness_b_ext_ne_zero)
    hn

/-- The `3`-point real $q$-grid `qGrid (2 : ℝ)` on `Fin 3` is injective. -/
theorem qGrid_witness_injective : Function.Injective (qGrid (2 : ℝ) (N := 3)) :=
  qGrid_injective (by norm_num) (qPochhammer_two_self_ne_zero 3)

private lemma qPochhammer_witness_z_one_sub_ne_zero {n : ℕ} (hn : n < 3) :
    TauCeti.qPochhammer ((1 / 4 : ℝ)⁻¹ * (1 / 3 : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ))) 2 n ≠ 0 := by
  interval_cases n
  · rw [TauCeti.qPochhammer_zero]; norm_num
  · rw [TauCeti.qPochhammer_one]; norm_num
  · rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num

/-- Non-commutativity of the concrete $q$-difference operator realization on `LaurentPolynomial ℝ`
at `(a, b, q) = (1 / 4, 1 / 3, 2)`: `opXScaled` and `opYScaled` do not commute. -/
theorem opXScaled_mul_opYScaled_ne_witness :
    opXScaled (1 / 4 : ℝ) (1 / 3) 2 * opYScaled (1 / 4) (1 / 3) 2 ≠
      opYScaled (1 / 4) (1 / 3) 2 * opXScaled (1 / 4) (1 / 3) 2 := by
  intro hcomm
  have hrel := comm_opXScaled_opYScaled (K := ℝ) (a := 1 / 4) (b := 1 / 3) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxy_one :
      opXScaled (1 / 4 : ℝ) (1 / 3) 2 * opYScaled (1 / 4) (1 / 3) 2 = 1 := by
    rw [← hcomm] at hrel
    have hsub :
        (2 : ℝ) • (opXScaled (1 / 4 : ℝ) (1 / 3) 2 * opYScaled (1 / 4) (1 / 3) 2) -
          opXScaled (1 / 4 : ℝ) (1 / 3) 2 * opYScaled (1 / 4) (1 / 3) 2 =
        ((2 : ℝ) - 1) • (opXScaled (1 / 4 : ℝ) (1 / 3) 2 * opYScaled (1 / 4) (1 / 3) 2) := by
      rw [sub_smul, one_smul]
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hsub, h21, one_smul] at hrel
    exact hrel
  have hY0 : opYScaled (1 / 4 : ℝ) (1 / 3) 2 (LaurentPolynomial.T 0) =
      (-(1 / 3 : ℝ)) • LaurentPolynomial.T 1 - (4 / 3 : ℝ) • LaurentPolynomial.T 0 := by
    rw [opYScaled_apply, opYLaurent_T]
    have hc1 : (2 : ℝ) ^ (0 : ℤ) - (1 / 3 : ℝ)⁻¹ = -2 := by norm_num
    have hc0 : (1 / 4 : ℝ)⁻¹ * (2 : ℝ) * (1 - (2 : ℝ) ^ (0 : ℤ)) = 0 := by norm_num
    have hs1 : (1 / 3 : ℝ) * (2 : ℝ)⁻¹ * (-2 : ℝ) = -(1 / 3 : ℝ) := by norm_num
    have hs0 : (1 / 4 : ℝ)⁻¹ * (1 / 3 : ℝ) = (4 / 3 : ℝ) := by norm_num
    rw [hc1, hc0, zero_add, map_zero, zero_mul, add_zero, ← LaurentPolynomial.smul_eq_C_mul,
      smul_smul, hs1, hs0]
  have hX1 : opXLaurent (1 / 3 : ℝ) 2 (LaurentPolynomial.T 1) =
      (1 / 6 : ℝ) • LaurentPolynomial.T 2 + (1 : ℝ) • LaurentPolynomial.T 1 := by
    rw [opXLaurent_T]
    have hc2 : (2 : ℝ) ^ (-(1 : ℤ)) - (1 / 3 : ℝ) = (1 / 6 : ℝ) := by norm_num
    have hc1 : (2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℤ))) = 1 := by norm_num
    rw [hc2, hc1, show (1 : ℤ) + 1 = 2 by norm_num, ← LaurentPolynomial.smul_eq_C_mul,
      ← LaurentPolynomial.smul_eq_C_mul]
  have hX0 : opXLaurent (1 / 3 : ℝ) 2 (LaurentPolynomial.T 0) =
      (2 / 3 : ℝ) • LaurentPolynomial.T 1 := by
    rw [opXLaurent_T]
    have hc1 : (2 : ℝ) ^ (-(0 : ℤ)) - (1 / 3 : ℝ) = (2 / 3 : ℝ) := by norm_num
    have hc0 : (2 : ℝ) * (1 - (2 : ℝ) ^ (-(0 : ℤ))) = 0 := by norm_num
    rw [hc1, hc0, zero_add, map_zero, zero_mul, add_zero, ← LaurentPolynomial.smul_eq_C_mul]
  have hT0 := congrArg (fun L : Module.End ℝ (LaurentPolynomial ℝ) ↦
    (L (LaurentPolynomial.T 0)).coeff 2) hxy_one
  change (opXScaled (1 / 4 : ℝ) (1 / 3) 2
      (opYScaled (1 / 4 : ℝ) (1 / 3) 2 (LaurentPolynomial.T 0))).coeff 2 =
    (LaurentPolynomial.T (R := ℝ) 0).coeff 2 at hT0
  rw [hY0, opXScaled_apply, LinearMap.map_sub, LinearMap.map_smul, LinearMap.map_smul, hX1, hX0]
    at hT0
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, LaurentPolynomial.T_apply] at hT0
  norm_num at hT0

/-- Non-commutativity of the abstract Pastro algebra at `(a, b, q) = (1 / 4, 1 / 3, 2)` over `ℝ`:
the generators `pastroX` and `pastroY` do not commute. -/
theorem pastroX_mul_pastroY_ne_witness :
    (pastroX : PastroAlgebra ℝ 2 (pastroAlpha₁ (1 / 4 : ℝ) (1 / 3) 2)
        (pastroAlpha₂ (1 / 4 : ℝ) (1 / 3) 2)) * pastroY ≠
      pastroY * pastroX := by
  intro hcomm
  let φ := pastroOperatorRealization (K := ℝ) (a := 1 / 4) (b := 1 / 3) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmap := congrArg φ hcomm
  simp only [map_mul, φ, pastroOperatorRealization_pastroX,
    pastroOperatorRealization_pastroY] at hmap
  exact opXScaled_mul_opYScaled_ne_witness hmap

/-- Joint intended-domain non-vacuity witness over `ℝ` at `(N, q, a, b) = (3, 2, 1 / 4, 1 / 3)`:
simultaneously realizes the truncation relation `a = q ^ (1 - N)`, generic `q` and extended
parameter nonvanishing, nonzero discrete weights and norms, injective grid nodes, the monic GEVP
characterization, bispectral $q$-difference and three-term recurrence identities, finite-grid
discrete biorthogonality, adjoint-operator partner recovery, and a non-commutative operator
realization of `PastroAlgebra` on `LaurentPolynomial ℝ`. -/
theorem intended_domain_nonvacuity_witness :
    ((1 / 4 : ℝ) = (2 : ℝ) ^ (1 - (3 : ℤ))) ∧
      TauCeti.qPochhammer (2 : ℝ) 2 3 ≠ 0 ∧
      TauCeti.qPochhammer ((1 / 3 : ℝ) * (2 : ℝ)⁻¹) 2 (3 + 1) ≠ 0 ∧
      Function.Injective (qGrid (2 : ℝ) (N := 3)) ∧
      (∀ s : Fin 3, pastroWeight 3 (1 / 3 : ℝ) 2 s ≠ 0) ∧
      (∀ n : ℕ, n < 3 → pastroNorm (1 / 4 : ℝ) (1 / 3 : ℝ) 2 n ≠ 0) ∧
      (∀ n : ℕ, n < 3 → ∀ (lam : ℝ) (p : Polynomial ℝ),
        (p.Monic ∧ p.natDegree = n ∧
            opYPoly (1 / 4 : ℝ) (1 / 3) 2 p = lam • opXPoly (1 / 3 : ℝ) 2 p) ↔
          lam = pastroEigenvalue (1 / 3 : ℝ) 2 n ∧ p = pastroPoly (1 / 4 : ℝ) (1 / 3) 2 n) ∧
      (∀ n : ℕ, n < 3 → ∀ x : ℝ,
        (x - (1 / 4 : ℝ)⁻¹ * 2) * (pastroPoly (1 / 4 : ℝ) (1 / 3) 2 n).eval (2 * x) +
            ((1 / 4 : ℝ)⁻¹ * 2 - (1 / 3 : ℝ)⁻¹ * x) *
              (pastroPoly (1 / 4 : ℝ) (1 / 3) 2 n).eval x =
          -(1 / 3 : ℝ)⁻¹ * (2 : ℝ) ^ n *
            ((x - 2) * (pastroPoly (1 / 4 : ℝ) (1 / 3) 2 n).eval ((2 : ℝ)⁻¹ * x) +
              (2 - (1 / 3 : ℝ) * x) * (pastroPoly (1 / 4 : ℝ) (1 / 3) 2 n).eval x)) ∧
      (∀ n : ℕ, n < 3 →
        pastroPoly (1 / 4 : ℝ) (1 / 3) 2 (n + 1) +
            Polynomial.C (pastroMu₁ (1 / 4 : ℝ) (1 / 3) 2 n) *
              pastroPoly (1 / 4 : ℝ) (1 / 3) 2 n =
          Polynomial.X *
            (pastroPoly (1 / 4 : ℝ) (1 / 3) 2 n +
              Polynomial.C (pastroMu₂ (1 / 4 : ℝ) (1 / 3) 2 n) *
                pastroPoly (1 / 4 : ℝ) (1 / 3) 2 (n - 1))) ∧
      (∀ m n : ℕ, m < 3 → n < 3 →
        ∑ s : Fin 3,
            pastroWeight 3 (1 / 3 : ℝ) 2 s *
              (pastroPoly (1 / 4 : ℝ) (1 / 3) 2 n).eval (qGrid (2 : ℝ) s) *
              evalLaurent (qGrid (2 : ℝ) s) (pastroPartnerLaurent (1 / 4 : ℝ) (1 / 3) 2 m) =
          if n = m then pastroNorm (1 / 4 : ℝ) (1 / 3) 2 n else 0) ∧
      (∀ (n : ℕ), n < 3 → ∀ s : Fin 3,
        gridOpXAdj 3 (1 / 3 : ℝ) 2
            (((((2 : ℝ) ^ (3 + 1)) ^ n * (2 - (1 / 3 : ℝ) * (2 : ℝ) ^ (3 - n)))⁻¹) •
              tauGrid 3 (2 : ℝ)
                (fun b' t ↦ (pastroPoly ((2 : ℝ) ^ (1 - (3 : ℤ))) b' 2 n).eval (qGrid 2 t))
                (1 / 3)) s =
          evalLaurent (qGrid (2 : ℝ) s) (pastroPartnerLaurent (1 / 4 : ℝ) (1 / 3) 2 n)) ∧
      (∃ φ : PastroAlgebra ℝ 2 (pastroAlpha₁ (1 / 4 : ℝ) (1 / 3) 2)
          (pastroAlpha₂ (1 / 4 : ℝ) (1 / 3) 2) →ₐ[ℝ] Module.End ℝ (LaurentPolynomial ℝ),
        φ pastroX = opXScaled (1 / 4 : ℝ) (1 / 3) 2 ∧
          φ pastroY = opYScaled (1 / 4 : ℝ) (1 / 3) 2 ∧
          φ pastroZ = opZScaled (1 / 4 : ℝ) (1 / 3) 2 ∧
          φ pastroX * φ pastroY ≠ φ pastroY * φ pastroX) := by
  have ha : (1 / 4 : ℝ) = (2 : ℝ) ^ (1 - (3 : ℤ)) := by norm_num
  refine ⟨ha, qPochhammer_two_self_ne_zero 3, qPochhammer_witness_b_ext_ne_zero,
    qGrid_witness_injective, pastroWeight_witness_ne_zero,
    fun _ ↦ pastroNorm_witness_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn lam p
    exact pastroPoly_gevp_iff (by norm_num) (by norm_num) (by norm_num)
      (qPochhammer_witness_b_ne_zero (Nat.succ_le_of_lt hn))
      (qPochhammer_witness_z_one_sub_ne_zero hn) (qPochhammer_two_self_ne_zero n) p
  · intro n hn x
    exact eval_pastroPoly_qDifference_eq (by norm_num) (by norm_num) (by norm_num)
      (qPochhammer_witness_b_ne_zero hn.le) (qPochhammer_witness_z_one_sub_ne_zero hn)
      (qPochhammer_two_self_ne_zero n) x
  · intro n hn
    exact pastroPoly_three_term_rec (by norm_num) (by norm_num)
      (qPochhammer_witness_b_ne_zero (Nat.succ_le_of_lt hn))
      (qPochhammer_witness_z_ne_zero hn)
      (qPochhammer_two_self_ne_zero (n + 1))
  · intro m n hm hn
    rw [ha]
    exact pastro_biorthogonality_real (by decide) (by norm_num) (qPochhammer_two_self_ne_zero 3)
      (by norm_num) qPochhammer_witness_b_ext_ne_zero hm hn
  · intro n hn s
    rw [ha]
    exact gridOpXAdj_scaled_tauGrid_eq_pastroPartnerLaurent (by norm_num)
      (qPochhammer_two_self_ne_zero 3) (by norm_num) qPochhammer_witness_b_ext_ne_zero hn s
  · refine ⟨pastroOperatorRealization (K := ℝ) (a := 1 / 4) (b := 1 / 3) (q := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pastroOperatorRealization_pastroX _ _ _ _,
      pastroOperatorRealization_pastroY _ _ _ _,
      pastroOperatorRealization_pastroZ _ _ _ _, ?_⟩
    rw [pastroOperatorRealization_pastroX, pastroOperatorRealization_pastroY]
    exact opXScaled_mul_opYScaled_ne_witness

end

end Papers.arxiv_2210_15260
