module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v5),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00265.SimilarityReduction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3 (Part II): Kowalewski–Painlevé Balances, Hamiltonian Formulation, and Ramp Seed

This module formalizes Sections 3.4–3.6 (lines 826–874) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v5`).

## Main declarations

* `Papers.arxiv_2201_00265.leadingBalanceExponent`,
  `Papers.arxiv_2201_00265.indicial_nonlinear_balance_iff`,
  `Papers.arxiv_2201_00265.indicial_linear_balance_iff`,
  `Papers.arxiv_2201_00265.int_two_div_one_sub_iff`,
  `Papers.arxiv_2201_00265.int_two_div_one_sub_painleve_cases`,
  `Papers.arxiv_2201_00265.int_two_div_one_sub_nondeg_iff`,
  `Papers.arxiv_2201_00265.similarityPainleveLike_powerLaw_balance`: Kowalewski–Painlevé
  leading-order power-law substitution $P(Z) = \kappa (Z - Z_0)^\mu$, indicial exponent matching
  $\mu = \frac{2}{1 - b}$ vs $\mu = 1$, and selection of $b \in \{2, 3\}$ among nondegenerate
  integers.
* `Papers.arxiv_2201_00265.similarityNonautonomousHam`,
  `Papers.arxiv_2201_00265.similarityNonautonomousHamGradPi`,
  `Papers.arxiv_2201_00265.similarityNonautonomousHamGradP`,
  `Papers.arxiv_2201_00265.similarityConjugateMomentum`,
  `Papers.arxiv_2201_00265.hasDerivAt_similarityNonautonomousHam_pi`,
  `Papers.arxiv_2201_00265.hasDerivAt_similarityNonautonomousHam_P`,
  `Papers.arxiv_2201_00265.IsSimilarityHamiltonianSol`,
  `Papers.arxiv_2201_00265.isSimilarityPainleveLikeSol_of_isSimilarityHamiltonianSol`,
  `Papers.arxiv_2201_00265.isSimilarityHamiltonianSol_similarityConjugateMomentum`,
  `Papers.arxiv_2201_00265.similarityNonautonomousHamBOne`,
  `Papers.arxiv_2201_00265.hasDerivAt_similarityNonautonomousHamBOne_pi`,
  `Papers.arxiv_2201_00265.hasDerivAt_similarityNonautonomousHamBOne_P`,
  `Papers.arxiv_2201_00265.isSimilarityPainleveLikeSol_bOne_iff_hamiltonian`: Okamoto-type
  non-autonomous Hamiltonian formulation and equivalence with, including the $b = 1$ logarithmic
  Hamiltonian.
* `Papers.arxiv_2201_00265.algebraicRampSeedP`,
  `Papers.arxiv_2201_00265.algebraicRampSeedP_pos`,
  `Papers.arxiv_2201_00265.deriv_algebraicRampSeedP`,
  `Papers.arxiv_2201_00265.deriv_deriv_algebraicRampSeedP`,
  `Papers.arxiv_2201_00265.algebraicRampSeedP_solves_painleveLike`,
  `Papers.arxiv_2201_00265.isSimilarityPainleveLikeSol_algebraicRampSeedP`,
  `Papers.arxiv_2201_00265.similarityHodographU_algebraicRampSeedP`,
  `Papers.arxiv_2201_00265.similarityThirdOrderODE_similarityRampU_of_algebraicRampSeedP`:
  the algebraic ramp seed solution $P(Z) = b^{-1/(b+1)} Z^{1/(b+1)}$ and its
  hodograph correspondence with `similarityRampU b 0` solving.

## Source correspondence

* `main.tex` (`arXiv:2201.00265v5`, Section 3, lines 826–874):
  - Kowalewski–Painlevé exponent analysis (lines 826–843).
  - Non-autonomous Hamiltonian (, eq. 3.13, lines 844–866).
  - Algebraic ramp seed solution (, eq. 3.14, lines 867–874).

## Formalization Notes

None in lines 826–874 of Section 3.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2201_00265

/-! ### 3.4 Kowalewski–Painlevé leading-order exponent balances -/

/-- The nonlinear leading-order singularity exponent $\mu = \frac{2}{1 - b}$ for
$P \sim \kappa (Z - Z_0)^\mu$ in (\ref{piiilike}) (line 837). -/
def leadingBalanceExponent (b : ℝ) : ℝ :=
  2 / (1 - b)

@[simp, grind =]
theorem leadingBalanceExponent_apply (b : ℝ) :
    leadingBalanceExponent b = 2 / (1 - b) := by rfl

/-- Indicial balance between $P P_{ZZ} - P_Z^2 \sim (Z - Z_0)^{2\mu - 2}$ and
$P^{b + 1} \sim (Z - Z_0)^{\mu(b + 1)}$: for $b \ne 1$,
$2\mu - 2 = \mu(b + 1) \iff \mu = \frac{2}{1 - b}$. -/
theorem indicial_nonlinear_balance_iff {b μ : ℝ} (hb : b ≠ 1) :
    2 * μ - 2 = μ * (b + 1) ↔ μ = leadingBalanceExponent b := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  rw [leadingBalanceExponent_apply]
  constructor
  · intro h
    have hmul : μ * (1 - b) = 2 := by
      calc
        μ * (1 - b) = (2 * μ - 2) - μ * (b + 1) + 2 := by ring
        _ = 2 := by rw [h, sub_self, zero_add]
    exact eq_div_of_mul_eq h1b hmul
  · rintro rfl
    have hmul : 2 / (1 - b) * (1 - b) = 2 := div_mul_cancel₀ 2 h1b
    calc
      2 * (2 / (1 - b)) - 2 = (2 / (1 - b) * (1 - b) - 2) + 2 / (1 - b) * (b + 1) := by ring
      _ = 2 / (1 - b) * (b + 1) := by rw [hmul, sub_self, zero_add]

/-- Indicial balance between $P P_{ZZ} - P_Z^2 \sim (Z - Z_0)^{2\mu - 2}$ and the constant
forcing term $1$: $2\mu - 2 = 0 \iff \mu = 1$. -/
theorem indicial_linear_balance_iff (μ : ℝ) :
    2 * μ - 2 = 0 ↔ μ = 1 := by
  constructor <;> intro h <;> linarith

/-- **Kowalewski–Painlevé integer exponent characterization (lines 841–843)**: for an integer
$n \ne 1$, $2 / (1 - n)$ is an integer if and only if $n \in \{-1, 0, 2, 3\}$ (leaving
$b \in \{2, 3\}$ once the degenerate cases $b \in \{-1, 0\}$ are excluded). -/
theorem int_two_div_one_sub_iff {n : ℤ} (hn : n ≠ 1) :
    (∃ k : ℤ, (2 : ℝ) / (1 - (n : ℝ)) = k) ↔ n ∈ ({-1, 0, 2, 3} : Set ℤ) := by
  have h1n_real : (1 : ℝ) - (n : ℝ) ≠ 0 := by
    intro h; apply hn; exact_mod_cast (sub_eq_zero.mp h).symm
  have h1n_int : (1 : ℤ) - n ≠ 0 := sub_ne_zero.mpr hn.symm
  constructor
  · rintro ⟨k, hk⟩
    have hmul_real : (k : ℝ) * ((1 : ℝ) - (n : ℝ)) = 2 := by
      rw [← hk, div_mul_cancel₀ 2 h1n_real]
    have hmul : k * (1 - n) = 2 := by exact_mod_cast hmul_real
    have habs : |k| * |1 - n| = 2 := by rw [← abs_mul, hmul]; norm_num
    have hk_le : |k| ≤ 2 := by nlinarith [abs_nonneg k, Int.one_le_abs h1n_int]
    have hk_ne : k ≠ 0 := by intro hk0; simp [hk0] at hmul
    have h1n_le : |1 - n| ≤ 2 := by nlinarith [abs_nonneg (1 - n), Int.one_le_abs hk_ne]
    have hk_b := abs_le.mp hk_le
    have h1n_b := abs_le.mp h1n_le
    simp only [mem_insert_iff, mem_singleton_iff]
    omega
  · intro hn_mem
    simp only [mem_insert_iff, mem_singleton_iff] at hn_mem
    rcases hn_mem with rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨-2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩

/-- Excluding the degenerate cases $n \in \{-1, 0\}$ from $\{-1, 0, 2, 3\}$ leaves precisely
$n \in \{2, 3\}$ (Camassa–Holm and Degasperis–Procesi, lines 841–843). -/
theorem int_two_div_one_sub_painleve_cases {n : ℤ} :
    n ∈ ({-1, 0, 2, 3} : Set ℤ) ∧ n ≠ -1 ∧ n ≠ 0 ↔ n = 2 ∨ n = 3 := by
  simp only [mem_insert_iff, mem_singleton_iff]
  omega

/-- Combined nondegenerate Kowalewski–Painlevé selection: among integers $n \notin \{-1, 0, 1\}$,
$2 / (1 - n)$ is an integer if and only if $n = 2$ or $n = 3$. -/
theorem int_two_div_one_sub_nondeg_iff {n : ℤ} (hn1 : n ≠ 1) (hn_m1 : n ≠ -1) (hn0 : n ≠ 0) :
    (∃ k : ℤ, (2 : ℝ) / (1 - (n : ℝ)) = k) ↔ n = 2 ∨ n = 3 := by
  rw [int_two_div_one_sub_iff hn1]
  exact ⟨fun h ↦ int_two_div_one_sub_painleve_cases.mp ⟨h, hn_m1, hn0⟩,
    fun h ↦ (int_two_div_one_sub_painleve_cases.mpr h).1⟩

/-- **Kowalewski–Painlevé leading-order power-law substitution (lines 830–838)**:
substituting $P(W) = \kappa (W - Z_0)^\mu$ ($\kappa > 0$, $Z > Z_0$, $Z \ne 0$) into the
cleared-denominator form of,
$P P_{ZZ} - P_Z^2 + Z^{-1} P P_Z - Z^{-1}(b P^{b+1} + a P) + 1 = 0$, gives
$P P_{ZZ} = \kappa^2 \mu (\mu - 1)(Z - Z_0)^{2\mu - 2}$,
$P P_{ZZ} - P_Z^2 = -\kappa^2 \mu (Z - Z_0)^{2\mu - 2}$, the exact power-law expansion of
$P (P_{ZZ} - \mathrm{similarityPainleveLikeRHS}\,b\,a\,Z\,P\,P_Z)$, and (for $b \ne 1$) the
indicial exponent equivalence $2\mu - 2 = \mu(b + 1) \lor 2\mu - 2 = 0 \iff
\mu = \frac{2}{1 - b} \lor \mu = 1$. -/
theorem similarityPainleveLike_powerLaw_balance {b a κ Z₀ μ Z : ℝ}
    (hb : b ≠ 1) (hκ : 0 < κ) (hZ₀ : Z₀ < Z) (hZ : Z ≠ 0) :
    let P : ℝ → ℝ := fun W ↦ κ * (W - Z₀) ^ μ
    deriv P Z = κ * μ * (Z - Z₀) ^ (μ - 1) ∧
      deriv (deriv P) Z = κ * μ * (μ - 1) * (Z - Z₀) ^ (μ - 2) ∧
      P Z * deriv (deriv P) Z = κ ^ 2 * μ * (μ - 1) * (Z - Z₀) ^ (2 * μ - 2) ∧
      P Z * deriv (deriv P) Z - (deriv P Z) ^ 2 = -(κ ^ 2 * μ) * (Z - Z₀) ^ (2 * μ - 2) ∧
      P Z * (deriv (deriv P) Z - similarityPainleveLikeRHS b a Z (P Z) (deriv P Z)) =
        -(κ ^ 2 * μ) * (Z - Z₀) ^ (2 * μ - 2) +
          Z⁻¹ * (κ ^ 2 * μ * (Z - Z₀) ^ (2 * μ - 1)) -
          Z⁻¹ * (b * κ ^ (b + 1) * (Z - Z₀) ^ (μ * (b + 1)) + a * κ * (Z - Z₀) ^ μ) + 1 ∧
      (2 * μ - 2 = μ * (b + 1) ∨ 2 * μ - 2 = 0 ↔ μ = leadingBalanceExponent b ∨ μ = 1) := by
  intro P
  have hd_val : ∀ W ∈ Ioi Z₀, deriv P W = κ * μ * (W - Z₀) ^ (μ - 1) := fun W hW ↦ by
    have hW_pos : 0 < W - Z₀ := sub_pos.mpr hW
    have hd : HasDerivAt P (κ * (1 * μ * (W - Z₀) ^ (μ - 1))) W :=
      (((hasDerivAt_id' W).sub_const Z₀).rpow_const (p := μ) (Or.inl hW_pos.ne')).const_mul κ
    simpa [mul_assoc] using hd.deriv
  have hd1 : deriv P Z = κ * μ * (Z - Z₀) ^ (μ - 1) := hd_val Z hZ₀
  have hd2 : deriv (deriv P) Z = κ * μ * (μ - 1) * (Z - Z₀) ^ (μ - 2) := by
    have hZ_pos : 0 < Z - Z₀ := sub_pos.mpr hZ₀
    have hev : deriv P =ᶠ[𝓝 Z] fun W ↦ κ * μ * (W - Z₀) ^ (μ - 1) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hZ₀) hd_val
    have hd : HasDerivAt (fun W ↦ κ * μ * (W - Z₀) ^ (μ - 1))
        (κ * μ * (1 * (μ - 1) * (Z - Z₀) ^ (μ - 1 - 1))) Z :=
      (((hasDerivAt_id' Z).sub_const Z₀).rpow_const (p := μ - 1)
        (Or.inl hZ_pos.ne')).const_mul (κ * μ)
    rw [hev.deriv_eq, hd.deriv]
    have hexp : μ - 1 - 1 = μ - 2 := by ring
    rw [hexp]
    ring
  have hZ_pos : 0 < Z - Z₀ := sub_pos.mpr hZ₀
  have hrpow_mul2 : (Z - Z₀) ^ μ * (Z - Z₀) ^ (μ - 2) = (Z - Z₀) ^ (2 * μ - 2) := by
    rw [← Real.rpow_add hZ_pos]
    congr 1
    ring
  have hrpow_sq : ((Z - Z₀) ^ (μ - 1)) ^ 2 = (Z - Z₀) ^ (2 * μ - 2) := by
    rw [← Real.rpow_natCast ((Z - Z₀) ^ (μ - 1)) 2, ← Real.rpow_mul hZ_pos.le]
    congr 1
    ring
  have hrpow_mul1 : (Z - Z₀) ^ μ * (Z - Z₀) ^ (μ - 1) = (Z - Z₀) ^ (2 * μ - 1) := by
    rw [← Real.rpow_add hZ_pos]
    congr 1
    ring
  have hPPzz : P Z * deriv (deriv P) Z = κ ^ 2 * μ * (μ - 1) * (Z - Z₀) ^ (2 * μ - 2) := by
    dsimp only [P]
    rw [hd2]
    calc
      κ * (Z - Z₀) ^ μ * (κ * μ * (μ - 1) * (Z - Z₀) ^ (μ - 2)) =
          κ ^ 2 * μ * (μ - 1) * ((Z - Z₀) ^ μ * (Z - Z₀) ^ (μ - 2)) := by ring
      _ = κ ^ 2 * μ * (μ - 1) * (Z - Z₀) ^ (2 * μ - 2) := by rw [hrpow_mul2]
  have hdiff_sq :
      P Z * deriv (deriv P) Z - (deriv P Z) ^ 2 = -(κ ^ 2 * μ) * (Z - Z₀) ^ (2 * μ - 2) := by
    rw [hPPzz, hd1]
    calc
      κ ^ 2 * μ * (μ - 1) * (Z - Z₀) ^ (2 * μ - 2) - (κ * μ * (Z - Z₀) ^ (μ - 1)) ^ 2 =
          κ ^ 2 * μ * (μ - 1) * (Z - Z₀) ^ (2 * μ - 2) -
            κ ^ 2 * μ ^ 2 * ((Z - Z₀) ^ (μ - 1)) ^ 2 := by ring
      _ = κ ^ 2 * μ * (μ - 1) * (Z - Z₀) ^ (2 * μ - 2) -
            κ ^ 2 * μ ^ 2 * (Z - Z₀) ^ (2 * μ - 2) := by rw [hrpow_sq]
      _ = -(κ ^ 2 * μ) * (Z - Z₀) ^ (2 * μ - 2) := by ring
  have hP_pos : 0 < P Z := mul_pos hκ (Real.rpow_pos_of_pos hZ_pos μ)
  have hP_ne : P Z ≠ 0 := hP_pos.ne'
  have hPPz : P Z * deriv P Z = κ ^ 2 * μ * (Z - Z₀) ^ (2 * μ - 1) := by
    dsimp only [P]
    rw [hd1]
    calc
      κ * (Z - Z₀) ^ μ * (κ * μ * (Z - Z₀) ^ (μ - 1)) =
          κ ^ 2 * μ * ((Z - Z₀) ^ μ * (Z - Z₀) ^ (μ - 1)) := by ring
      _ = κ ^ 2 * μ * (Z - Z₀) ^ (2 * μ - 1) := by rw [hrpow_mul1]
  have hPb1 : P Z * (P Z) ^ b = κ ^ (b + 1) * (Z - Z₀) ^ (μ * (b + 1)) := by
    have hr1 : P Z * (P Z) ^ b = (P Z) ^ (b + 1) := by
      rw [mul_comm, ← Real.rpow_add_one hP_ne]
    rw [hr1]
    dsimp only [P]
    rw [Real.mul_rpow hκ.le (Real.rpow_pos_of_pos hZ_pos μ).le, ← Real.rpow_mul hZ_pos.le]
  have hfull :
      P Z * (deriv (deriv P) Z - similarityPainleveLikeRHS b a Z (P Z) (deriv P Z)) =
        -(κ ^ 2 * μ) * (Z - Z₀) ^ (2 * μ - 2) +
          Z⁻¹ * (κ ^ 2 * μ * (Z - Z₀) ^ (2 * μ - 1)) -
          Z⁻¹ * (b * κ ^ (b + 1) * (Z - Z₀) ^ (μ * (b + 1)) + a * κ * (Z - Z₀) ^ μ) + 1 := by
    have hsplit :
        P Z * (deriv (deriv P) Z - similarityPainleveLikeRHS b a Z (P Z) (deriv P Z)) =
          (P Z * deriv (deriv P) Z - (deriv P Z) ^ 2) + Z⁻¹ * (P Z * deriv P Z) -
            Z⁻¹ * (b * (P Z * (P Z) ^ b) + a * P Z) + 1 := by
      rw [similarityPainleveLikeRHS_apply]
      field_simp [hZ, hP_ne]
      ring
    rw [hsplit, hdiff_sq, hPPz, hPb1]
    dsimp only [P]
    ring
  have hind :
      (2 * μ - 2 = μ * (b + 1) ∨ 2 * μ - 2 = 0 ↔ μ = leadingBalanceExponent b ∨ μ = 1) := by
    rw [indicial_nonlinear_balance_iff hb, indicial_linear_balance_iff]
  exact ⟨hd1, hd2, hPPzz, hdiff_sq, hfull, hind⟩

/-! ### 3.5 Non-autonomous Hamiltonian formulation -/

/-- The non-autonomous Hamiltonian
$h = r Z^{-1} P^2 \pi^2 + \big(s + (1 - a s) Z^{-1} P\big)\pi - \frac{b}{2 r (b - 1)} P^{b - 1}$
for (\ref{piiilike}) when $b \ne 1$, $r \ne 0$, and $s = \pm 1$. -/
def similarityNonautonomousHam (b a r s Z P π : ℝ) : ℝ :=
  r * Z⁻¹ * P ^ 2 * π ^ 2 + (s + (1 - a * s) * Z⁻¹ * P) * π -
    b / (2 * r * (b - 1)) * P ^ (b - 1)

@[simp, grind =]
theorem similarityNonautonomousHam_apply (b a r s Z P π : ℝ) :
    similarityNonautonomousHam b a r s Z P π =
      r * Z⁻¹ * P ^ 2 * π ^ 2 + (s + (1 - a * s) * Z⁻¹ * P) * π -
        b / (2 * r * (b - 1)) * P ^ (b - 1) := by rfl

/-- Partial derivative $\frac{\partial h}{\partial \pi}$ of `similarityNonautonomousHam`. -/
def similarityNonautonomousHamGradPi (a r s Z P π : ℝ) : ℝ :=
  2 * r * Z⁻¹ * P ^ 2 * π + s + (1 - a * s) * Z⁻¹ * P

@[simp, grind =]
theorem similarityNonautonomousHamGradPi_apply (a r s Z P π : ℝ) :
    similarityNonautonomousHamGradPi a r s Z P π =
      2 * r * Z⁻¹ * P ^ 2 * π + s + (1 - a * s) * Z⁻¹ * P := by rfl

/-- Partial derivative $\frac{\partial h}{\partial P}$ of `similarityNonautonomousHam`. -/
def similarityNonautonomousHamGradP (b a r s Z P π : ℝ) : ℝ :=
  2 * r * Z⁻¹ * P * π ^ 2 + (1 - a * s) * Z⁻¹ * π - b / (2 * r) * P ^ (b - 2)

@[simp, grind =]
theorem similarityNonautonomousHamGradP_apply (b a r s Z P π : ℝ) :
    similarityNonautonomousHamGradP b a r s Z P π =
      2 * r * Z⁻¹ * P * π ^ 2 + (1 - a * s) * Z⁻¹ * π - b / (2 * r) * P ^ (b - 2) := by rfl

/-- Conjugate momentum $\pi(Z) = \frac{Z(P_Z(Z) - s) - (1 - a s) P(Z)}{2 r P(Z)^2}$ determined by
the first Hamilton equation $P_Z = \frac{\partial h}{\partial \pi}$. -/
def similarityConjugateMomentum (a r s : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  (Z * (deriv P Z - s) - (1 - a * s) * P Z) / (2 * r * (P Z) ^ 2)

@[simp, grind =]
theorem similarityConjugateMomentum_apply (a r s : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    similarityConjugateMomentum a r s P Z =
      (Z * (deriv P Z - s) - (1 - a * s) * P Z) / (2 * r * (P Z) ^ 2) := by rfl

/-- Derivative of `similarityNonautonomousHam` with respect to $\pi$. -/
theorem hasDerivAt_similarityNonautonomousHam_pi (b a r s Z P π : ℝ) :
    HasDerivAt (fun q ↦ similarityNonautonomousHam b a r s Z P q)
      (similarityNonautonomousHamGradPi a r s Z P π) π := by
  rw [similarityNonautonomousHamGradPi_apply]
  have hfun : (fun q ↦ similarityNonautonomousHam b a r s Z P q) =
      fun q ↦ r * Z⁻¹ * P ^ 2 * q ^ 2 + (s + (1 - a * s) * Z⁻¹ * P) * q -
        b / (2 * r * (b - 1)) * P ^ (b - 1) :=
    funext fun q ↦ similarityNonautonomousHam_apply b a r s Z P q
  rw [hfun]
  have h1 := (hasDerivAt_pow 2 π).const_mul (r * Z⁻¹ * P ^ 2)
  have h2 := (hasDerivAt_id' π).const_mul (s + (1 - a * s) * Z⁻¹ * P)
  refine ((h1.add h2).sub_const (b / (2 * r * (b - 1)) * P ^ (b - 1))).congr_deriv ?_
  ring

/-- Derivative of `similarityNonautonomousHam` with respect to $P$ for $b \ne 1$, $r \ne 0$, and
$P > 0$. -/
theorem hasDerivAt_similarityNonautonomousHam_P {b a r s Z P π : ℝ} (hb : b ≠ 1) (hr : r ≠ 0)
    (hP : 0 < P) :
    HasDerivAt (fun Q ↦ similarityNonautonomousHam b a r s Z Q π)
      (similarityNonautonomousHamGradP b a r s Z P π) P := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  rw [similarityNonautonomousHamGradP_apply]
  have hfun : (fun Q ↦ similarityNonautonomousHam b a r s Z Q π) =
      fun Q ↦ r * Z⁻¹ * Q ^ 2 * π ^ 2 + (s + (1 - a * s) * Z⁻¹ * Q) * π -
        b / (2 * r * (b - 1)) * Q ^ (b - 1) :=
    funext fun Q ↦ similarityNonautonomousHam_apply b a r s Z Q π
  rw [hfun]
  have h1 := ((hasDerivAt_pow 2 P).const_mul (r * Z⁻¹)).mul_const (π ^ 2)
  have h2 :=
    (((hasDerivAt_const P s).add ((hasDerivAt_id' P).const_mul ((1 - a * s) * Z⁻¹))).mul_const π)
  have h3 :=
    ((hasDerivAt_id' P).rpow_const (p := b - 1) (Or.inl hP.ne')).const_mul (b / (2 * r * (b - 1)))
  refine ((h1.add h2).sub h3).congr_deriv ?_
  rw [show b - 1 - 1 = b - 2 by ring]
  field_simp [hb1, hr]
  ring

/-- A pair $(P, \pi)$ solves the non-autonomous Hamiltonian system on
$S \subseteq \mathbb{R}$ when for each $Z \in S$, $Z \ne 0$, $P(Z) \ne 0$, both $P$ and $\pi$ are
differentiable at $Z$, $P_Z = \partial_\pi h$, and $\pi_Z = -\partial_P h$. -/
def IsSimilarityHamiltonianSol (b a r s : ℝ) (P π : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ Z ∈ S, Z ≠ 0 ∧ P Z ≠ 0 ∧ DifferentiableAt ℝ P Z ∧ DifferentiableAt ℝ π Z ∧
    deriv P Z = similarityNonautonomousHamGradPi a r s Z (P Z) (π Z) ∧
    deriv π Z = -similarityNonautonomousHamGradP b a r s Z (P Z) (π Z)

@[simp, grind =]
theorem isSimilarityHamiltonianSol_iff {b a r s : ℝ} {P π : ℝ → ℝ} {S : Set ℝ} :
    IsSimilarityHamiltonianSol b a r s P π S ↔
      ∀ Z ∈ S, Z ≠ 0 ∧ P Z ≠ 0 ∧ DifferentiableAt ℝ P Z ∧ DifferentiableAt ℝ π Z ∧
        deriv P Z = similarityNonautonomousHamGradPi a r s Z (P Z) (π Z) ∧
        deriv π Z = -similarityNonautonomousHamGradP b a r s Z (P Z) (π Z) := by rfl

private lemma hamilton_first_eq_iff {a r s Z P_val dP π_val : ℝ}
    (hr : r ≠ 0) (hZ : Z ≠ 0) (hP_ne : P_val ≠ 0) :
    dP = 2 * r * Z⁻¹ * P_val ^ 2 * π_val + s + (1 - a * s) * Z⁻¹ * P_val ↔
      π_val = (Z * (dP - s) - (1 - a * s) * P_val) / (2 * r * P_val ^ 2) := by
  constructor
  · intro h
    have hZZ : Z * Z⁻¹ = 1 := mul_inv_cancel₀ hZ
    have hmul : π_val * (2 * r * P_val ^ 2) = Z * (dP - s) - (1 - a * s) * P_val := by
      have hZmul : Z * dP =
          (Z * Z⁻¹) * (2 * r * P_val ^ 2 * π_val + (1 - a * s) * P_val) + Z * s := by
        calc
          Z * dP = Z * (2 * r * Z⁻¹ * P_val ^ 2 * π_val + s + (1 - a * s) * Z⁻¹ * P_val) :=
              congrArg (fun v ↦ Z * v) h
          _ = _ := by ring
      rw [hZZ] at hZmul
      linarith
    exact eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero two_ne_zero hr) (pow_ne_zero 2 hP_ne)) hmul
  · intro h
    rw [h]
    field_simp [hr, hZ, hP_ne]
    ring

private lemma hamilton_second_deriv_identity {b a r s Z P_val dP π_val dπ : ℝ}
    (hr : r ≠ 0) (hs : s ^ 2 = 1) (hZ : Z ≠ 0) (hP_pos : 0 < P_val)
    (h1 : dP = similarityNonautonomousHamGradPi a r s Z P_val π_val) :
    (-2 * r * (Z ^ 2)⁻¹ * P_val ^ 2 * π_val + 4 * r * Z⁻¹ * P_val * dP * π_val +
        2 * r * Z⁻¹ * P_val ^ 2 * dπ - (1 - a * s) * (Z ^ 2)⁻¹ * P_val +
        (1 - a * s) * Z⁻¹ * dP) - similarityPainleveLikeRHS b a Z P_val dP =
      2 * r * Z⁻¹ * P_val ^ 2 *
        (dπ + similarityNonautonomousHamGradP b a r s Z P_val π_val) := by
  have hP_ne : P_val ≠ 0 := hP_pos.ne'
  rw [similarityNonautonomousHamGradPi_apply] at h1
  have hπ_val := (hamilton_first_eq_iff hr hZ hP_ne).mp h1
  have hpow : P_val ^ (b - 2) * P_val ^ 2 = P_val ^ b := by
    rw [← Real.rpow_natCast P_val 2, ← Real.rpow_add hP_pos]
    congr 1
    ring
  rw [similarityPainleveLikeRHS_apply, similarityNonautonomousHamGradP_apply, hπ_val]
  have hdiff :
      (-2 * r * (Z ^ 2)⁻¹ * P_val ^ 2 *
          ((Z * (dP - s) - (1 - a * s) * P_val) / (2 * r * P_val ^ 2)) +
        4 * r * Z⁻¹ * P_val * dP *
          ((Z * (dP - s) - (1 - a * s) * P_val) / (2 * r * P_val ^ 2)) +
        2 * r * Z⁻¹ * P_val ^ 2 * dπ - (1 - a * s) * (Z ^ 2)⁻¹ * P_val +
        (1 - a * s) * Z⁻¹ * dP) -
      (dP ^ 2 / P_val - dP / Z + (b * P_val ^ b + a) / Z - 1 / P_val) -
      2 * r * Z⁻¹ * P_val ^ 2 *
        (dπ + (2 * r * Z⁻¹ * P_val *
            ((Z * (dP - s) - (1 - a * s) * P_val) / (2 * r * P_val ^ 2)) ^ 2 +
          (1 - a * s) * Z⁻¹ *
            ((Z * (dP - s) - (1 - a * s) * P_val) / (2 * r * P_val ^ 2)) -
          b / (2 * r) * P_val ^ (b - 2))) =
      (a * P_val - Z) * (s ^ 2 - 1) / (Z * P_val) -
        b * (P_val ^ b - P_val ^ (b - 2) * P_val ^ 2) / Z := by
    field_simp [hr, hZ, hP_ne]
    ring
  rw [hs, hpow] at hdiff
  simp only [sub_self, mul_zero, zero_div, sub_eq_zero] at hdiff
  exact hdiff

private lemma deriv_gradPi_comp {a r s Z : ℝ} {P π : ℝ → ℝ} (hZ : Z ≠ 0)
    (hP : DifferentiableAt ℝ P Z) (hπ : DifferentiableAt ℝ π Z) :
    HasDerivAt (fun W ↦ similarityNonautonomousHamGradPi a r s W (P W) (π W))
      (-2 * r * (Z ^ 2)⁻¹ * (P Z) ^ 2 * π Z + 4 * r * Z⁻¹ * P Z * deriv P Z * π Z +
        2 * r * Z⁻¹ * (P Z) ^ 2 * deriv π Z - (1 - a * s) * (Z ^ 2)⁻¹ * P Z +
        (1 - a * s) * Z⁻¹ * deriv P Z) Z := by
  have hfun : (fun W ↦ similarityNonautonomousHamGradPi a r s W (P W) (π W)) =
      fun W ↦ 2 * r * W⁻¹ * (P W) ^ 2 * π W + s + (1 - a * s) * W⁻¹ * P W :=
    funext fun W ↦ similarityNonautonomousHamGradPi_apply a r s W (P W) (π W)
  rw [hfun]
  have hinv : HasDerivAt (fun W : ℝ ↦ W⁻¹) (-(Z ^ 2)⁻¹) Z := hasDerivAt_inv hZ
  have hterm1 := (((hinv.const_mul (2 * r)).fun_mul (hP.hasDerivAt.pow 2)).fun_mul hπ.hasDerivAt)
  have hterm2 := (hinv.const_mul (1 - a * s)).fun_mul hP.hasDerivAt
  refine ((hterm1.add_const s).add hterm2).congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

/-- **Hamiltonian to Painlevé-like ODE ( $\Rightarrow$ )**:
for $r \ne 0$, $s^2 = 1$, any solution $(P, \pi)$ of Hamilton's equations on an open set $S$ with
$P > 0$ has $\pi = \mathrm{similarityConjugateMomentum}\,a\,r\,s\,P$ and solves on $S$. -/
theorem isSimilarityPainleveLikeSol_of_isSimilarityHamiltonianSol {b a r s : ℝ}
    (hr : r ≠ 0) (hs : s ^ 2 = 1) {P π : ℝ → ℝ} {S : Set ℝ} (hS_open : IsOpen S)
    (hP_pos : ∀ Z ∈ S, 0 < P Z)
    (hham : IsSimilarityHamiltonianSol b a r s P π S) :
    (∀ Z ∈ S, π Z = similarityConjugateMomentum a r s P Z) ∧
      IsSimilarityPainleveLikeSol b a P S := by
  rw [isSimilarityPainleveLikeSol_iff]
  refine ⟨fun Z hZ_mem ↦ ?_, fun Z hZ_mem ↦ ?_⟩
  · rcases hham Z hZ_mem with ⟨hZ, hP_ne, _, _, h1, _⟩
    rw [similarityNonautonomousHamGradPi_apply] at h1
    rw [similarityConjugateMomentum_apply]
    exact (hamilton_first_eq_iff hr hZ hP_ne).mp h1
  · rcases hham Z hZ_mem with ⟨hZ, hP_ne, hPd, hπd, h1, h2⟩
    have hev : ∀ᶠ W in 𝓝 Z, deriv P W = similarityNonautonomousHamGradPi a r s W (P W) (π W) := by
      filter_upwards [hS_open.mem_nhds hZ_mem] with W hW
      exact (hham W hW).2.2.2.2.1
    have hgrad_d := deriv_gradPi_comp (a := a) (r := r) (s := s) hZ hPd hπd
    have hdP_d : DifferentiableAt ℝ (deriv P) Z :=
      hgrad_d.differentiableAt.congr_of_eventuallyEq hev
    have hddP : deriv (deriv P) Z = _ :=
      (Filter.EventuallyEq.deriv_eq hev).trans hgrad_d.deriv
    have hid := hamilton_second_deriv_identity (b := b) (dπ := deriv π Z)
      hr hs hZ (hP_pos Z hZ_mem) h1
    rw [similarityNonautonomousHamGradP_apply] at h2 hid
    rw [← hddP, h2, neg_add_cancel, mul_zero, sub_eq_zero] at hid
    exact ⟨hZ, hP_ne, hPd, hdP_d, hid⟩

/-- **Painlevé-like ODE to Hamiltonian ( $\Rightarrow$ )**:
for $r \ne 0$, $s^2 = 1$, if $P$ solves on an open set $S$ with $P > 0$,
then $(P, \mathrm{similarityConjugateMomentum}\,a\,r\,s\,P)$ solves Hamilton's equations on $S$. -/
theorem isSimilarityHamiltonianSol_similarityConjugateMomentum {b a r s : ℝ}
    (hr : r ≠ 0) (hs : s ^ 2 = 1) {P : ℝ → ℝ} {S : Set ℝ} (hS_open : IsOpen S)
    (hP_pos : ∀ Z ∈ S, 0 < P Z)
    (hode : IsSimilarityPainleveLikeSol b a P S) :
    IsSimilarityHamiltonianSol b a r s P (similarityConjugateMomentum a r s P) S := by
  rw [isSimilarityPainleveLikeSol_iff] at hode
  intro Z hZ_mem
  rcases hode Z hZ_mem with ⟨hZ, hP_ne, hP_diff, hdP_diff, hodeZ⟩
  have h1Z : deriv P Z =
      similarityNonautonomousHamGradPi a r s Z (P Z) (similarityConjugateMomentum a r s P Z) := by
    rw [similarityNonautonomousHamGradPi_apply, similarityConjugateMomentum_apply]
    exact (hamilton_first_eq_iff hr hZ hP_ne).mpr rfl
  have hπ_diff : DifferentiableAt ℝ (similarityConjugateMomentum a r s P) Z := by
    have hfun : similarityConjugateMomentum a r s P =
        fun W ↦ (W * (deriv P W - s) - (1 - a * s) * P W) / (2 * r * (P W) ^ 2) :=
      funext (similarityConjugateMomentum_apply a r s P)
    rw [hfun]
    exact ((differentiableAt_id.mul (hdP_diff.sub_const s)).sub
      (hP_diff.const_mul (1 - a * s))).div
      ((hP_diff.pow 2).const_mul (2 * r))
      (mul_ne_zero (mul_ne_zero two_ne_zero hr) (pow_ne_zero 2 hP_ne))
  refine ⟨hZ, hP_ne, hP_diff, hπ_diff, h1Z, ?_⟩
  have hev : ∀ᶠ W in 𝓝 Z, deriv P W = similarityNonautonomousHamGradPi a r s W (P W)
      (similarityConjugateMomentum a r s P W) := by
    filter_upwards [hS_open.mem_nhds hZ_mem] with W hW
    rcases hode W hW with ⟨hW0, hPW0, _⟩
    rw [similarityNonautonomousHamGradPi_apply, similarityConjugateMomentum_apply]
    exact (hamilton_first_eq_iff hr hW0 hPW0).mpr rfl
  have hddP : deriv (deriv P) Z = _ :=
    (Filter.EventuallyEq.deriv_eq hev).trans (deriv_gradPi_comp hZ hP_diff hπ_diff).deriv
  have hid := hamilton_second_deriv_identity (b := b)
    (dπ := deriv (similarityConjugateMomentum a r s P) Z)
    hr hs hZ (hP_pos Z hZ_mem) h1Z
  rw [← hddP, hodeZ, sub_self, eq_comm, mul_eq_zero] at hid
  have hfac : 2 * r * Z⁻¹ * (P Z) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) (inv_ne_zero hZ)) (pow_ne_zero 2 hP_ne)
  rw [or_iff_right hfac, add_eq_zero_iff_eq_neg] at hid
  exact hid

/-- The $b = 1$ logarithmic Hamiltonian
$h = r Z^{-1} P^2 \pi^2 + \big(s + (1 - a s) Z^{-1} P\big)\pi - \frac{1}{2 r} \log P$
(line 861). -/
def similarityNonautonomousHamBOne (a r s Z P π : ℝ) : ℝ :=
  r * Z⁻¹ * P ^ 2 * π ^ 2 + (s + (1 - a * s) * Z⁻¹ * P) * π - (1 / (2 * r)) * Real.log P

@[simp, grind =]
theorem similarityNonautonomousHamBOne_apply (a r s Z P π : ℝ) :
    similarityNonautonomousHamBOne a r s Z P π =
      r * Z⁻¹ * P ^ 2 * π ^ 2 + (s + (1 - a * s) * Z⁻¹ * P) * π -
        (1 / (2 * r)) * Real.log P := by rfl

/-- Derivative of `similarityNonautonomousHamBOne` with respect to $\pi$, matching
`similarityNonautonomousHamGradPi a r s Z P π`. -/
theorem hasDerivAt_similarityNonautonomousHamBOne_pi (a r s Z P π : ℝ) :
    HasDerivAt (fun q ↦ similarityNonautonomousHamBOne a r s Z P q)
      (similarityNonautonomousHamGradPi a r s Z P π) π := by
  rw [similarityNonautonomousHamGradPi_apply]
  have hfun : (fun q ↦ similarityNonautonomousHamBOne a r s Z P q) =
      fun q ↦ r * Z⁻¹ * P ^ 2 * q ^ 2 + (s + (1 - a * s) * Z⁻¹ * P) * q -
        (1 / (2 * r)) * Real.log P :=
    funext fun q ↦ similarityNonautonomousHamBOne_apply a r s Z P q
  rw [hfun]
  have h1 := (hasDerivAt_pow 2 π).const_mul (r * Z⁻¹ * P ^ 2)
  have h2 := (hasDerivAt_id' π).const_mul (s + (1 - a * s) * Z⁻¹ * P)
  refine ((h1.add h2).sub_const ((1 / (2 * r)) * Real.log P)).congr_deriv ?_
  ring

/-- Derivative of `similarityNonautonomousHamBOne` with respect to $P$ for $r \ne 0$ and $P > 0$,
matching `similarityNonautonomousHamGradP 1 a r s Z P π`. -/
theorem hasDerivAt_similarityNonautonomousHamBOne_P {a r s Z P π : ℝ} (hr : r ≠ 0) (hP : 0 < P) :
    HasDerivAt (fun Q ↦ similarityNonautonomousHamBOne a r s Z Q π)
      (similarityNonautonomousHamGradP 1 a r s Z P π) P := by
  rw [similarityNonautonomousHamGradP_apply]
  have hfun : (fun Q ↦ similarityNonautonomousHamBOne a r s Z Q π) =
      fun Q ↦ r * Z⁻¹ * Q ^ 2 * π ^ 2 + (s + (1 - a * s) * Z⁻¹ * Q) * π -
        (1 / (2 * r)) * Real.log Q :=
    funext fun Q ↦ similarityNonautonomousHamBOne_apply a r s Z Q π
  rw [hfun]
  have h1 := ((hasDerivAt_pow 2 P).const_mul (r * Z⁻¹)).mul_const (π ^ 2)
  have h2 :=
    (((hasDerivAt_const P s).add ((hasDerivAt_id' P).const_mul ((1 - a * s) * Z⁻¹))).mul_const π)
  have h3 := (Real.hasDerivAt_log hP.ne').const_mul (1 / (2 * r))
  refine ((h1.add h2).sub h3).congr_deriv ?_
  rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
  field_simp [hr]
  ring

/-- **Full Hamiltonian equivalence for $b = 1$ (lines 861–862)**: on an open set $S$ with $P > 0$,
$r \ne 0$, and $s^2 = 1$, `(P, π)` satisfies Hamilton's equations for the logarithmic Hamiltonian
`similarityNonautonomousHamBOne` (whose $\pi$- and $P$-gradients are
`similarityNonautonomousHamGradPi` and `similarityNonautonomousHamGradP 1`) if and only if $\pi$ is
the conjugate momentum `similarityConjugateMomentum a r s P` on $S$ and $P$ solves at $b = 1$. -/
theorem isSimilarityPainleveLikeSol_bOne_iff_hamiltonian {a r s : ℝ}
    (hr : r ≠ 0) (hs : s ^ 2 = 1) {P π : ℝ → ℝ} {S : Set ℝ} (hS_open : IsOpen S)
    (hP_pos : ∀ Z ∈ S, 0 < P Z) :
    ((∀ Z ∈ S, π Z = similarityConjugateMomentum a r s P Z) ∧
        IsSimilarityPainleveLikeSol 1 a P S) ↔
      IsSimilarityHamiltonianSol 1 a r s P π S := by
  constructor
  · rintro ⟨hπ, hode⟩
    have hham := isSimilarityHamiltonianSol_similarityConjugateMomentum hr hs hS_open hP_pos hode
    intro Z hZ
    rcases hham Z hZ with ⟨hZ0, hPZ0, hPd, hπ_conj_d, h1, h2⟩
    have hev : π =ᶠ[𝓝 Z] similarityConjugateMomentum a r s P :=
      eventually_of_mem (hS_open.mem_nhds hZ) hπ
    refine ⟨hZ0, hPZ0, hPd, hπ_conj_d.congr_of_eventuallyEq hev, ?_, ?_⟩
    · rw [hπ Z hZ]; exact h1
    · rw [hev.deriv_eq, hπ Z hZ]; exact h2
  · intro hham
    exact isSimilarityPainleveLikeSol_of_isSimilarityHamiltonianSol hr hs hS_open hP_pos hham

/-! ### 3.6 Algebraic ramp seed solution -/

/-- The algebraic ramp seed solution $P(Z) = b^{-1/(b+1)} Z^{1/(b+1)}$ of (\ref{piiilike}) at
$a = 0$. -/
def algebraicRampSeedP (b Z : ℝ) : ℝ :=
  b ^ (-1 / (b + 1)) * Z ^ (1 / (b + 1))

@[simp, grind =]
theorem algebraicRampSeedP_apply (b Z : ℝ) :
    algebraicRampSeedP b Z = b ^ (-1 / (b + 1)) * Z ^ (1 / (b + 1)) := by rfl

/-- For $b > 0$ and $Z > 0$, `algebraicRampSeedP b Z` is strictly positive. -/
theorem algebraicRampSeedP_pos {b Z : ℝ} (hb : 0 < b) (hZ : 0 < Z) :
    0 < algebraicRampSeedP b Z :=
  mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hZ _)

/-- First derivative of `algebraicRampSeedP b` on $(0, \infty)$. -/
theorem deriv_algebraicRampSeedP {b Z : ℝ} (hZ : 0 < Z) :
    deriv (algebraicRampSeedP b) Z =
      b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * Z ^ (1 / (b + 1) - 1)) := by
  have hfun : algebraicRampSeedP b = fun W ↦ b ^ (-1 / (b + 1)) * W ^ (1 / (b + 1)) :=
    funext (algebraicRampSeedP_apply b)
  rw [hfun]
  have hd : HasDerivAt (fun W ↦ b ^ (-1 / (b + 1)) * W ^ (1 / (b + 1)))
      (b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * Z ^ (1 / (b + 1) - 1))) Z := by
    refine (((hasDerivAt_id' Z).rpow_const (p := 1 / (b + 1)) (Or.inl hZ.ne')).const_mul
      _).congr_deriv ?_
    ring
  exact hd.deriv

/-- Second derivative of `algebraicRampSeedP b` on $(0, \infty)$. -/
theorem deriv_deriv_algebraicRampSeedP {b Z : ℝ} (hZ : 0 < Z) :
    deriv (deriv (algebraicRampSeedP b)) Z =
      b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * ((1 / (b + 1) - 1) * Z ^ (1 / (b + 1) - 2))) := by
  have hev : deriv (algebraicRampSeedP b) =ᶠ[𝓝 Z]
      fun W ↦ b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * W ^ (1 / (b + 1) - 1)) := by
    filter_upwards [lt_mem_nhds hZ] with W hW
    exact deriv_algebraicRampSeedP hW
  have hd : HasDerivAt (fun W ↦ b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * W ^ (1 / (b + 1) - 1)))
      (b ^ (-1 / (b + 1)) *
        ((1 / (b + 1)) * ((1 / (b + 1) - 1) * Z ^ (1 / (b + 1) - 2)))) Z := by
    refine ((((hasDerivAt_id' Z).rpow_const (p := 1 / (b + 1) - 1) (Or.inl hZ.ne')).const_mul
      _).const_mul _).congr_deriv ?_
    rw [show 1 / (b + 1) - 1 - 1 = 1 / (b + 1) - 2 by ring]
    ring
  rw [Filter.EventuallyEq.deriv_eq hev, hd.deriv]

/-- **Algebraic ramp seed solution**: for $b > 0$ and $Z > 0$,
$P(Z) = b^{-1/(b+1)} Z^{1/(b+1)}$ solves at $a = 0$. -/
theorem algebraicRampSeedP_solves_painleveLike {b Z : ℝ} (hb : 0 < b) (hZ : 0 < Z) :
    deriv (deriv (algebraicRampSeedP b)) Z =
      similarityPainleveLikeRHS b 0 Z (algebraicRampSeedP b Z)
        (deriv (algebraicRampSeedP b) Z) := by
  have hb1 : b + 1 ≠ 0 := by linarith
  have hC_pos : 0 < b ^ (-1 / (b + 1)) := Real.rpow_pos_of_pos hb _
  have hZ_α_pos : 0 < Z ^ (1 / (b + 1)) := Real.rpow_pos_of_pos hZ _
  have hZ_pow1 : Z ^ (1 / (b + 1) - 1) * Z = Z ^ (1 / (b + 1)) := by
    rw [← Real.rpow_add_one hZ.ne', sub_add_cancel]
  have hZ_pow2 : Z ^ (1 / (b + 1) - 2) * Z ^ 2 = Z ^ (1 / (b + 1)) := by
    rw [← Real.rpow_natCast Z 2, ← Real.rpow_add hZ]
    congr 1
    ring
  have hPb : (algebraicRampSeedP b Z) ^ b = b ^ (-b / (b + 1)) * Z ^ (b / (b + 1)) := by
    rw [algebraicRampSeedP_apply, Real.mul_rpow hC_pos.le hZ_α_pos.le,
      ← Real.rpow_mul hb.le, ← Real.rpow_mul hZ.le]
    congr 1 <;> congr 1 <;> field_simp [hb1]
  have hb_pow : b * b ^ (-b / (b + 1)) = b ^ (1 / (b + 1)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb]
    congr 1
    field_simp [hb1]
    ring
  have hZ_pow_b : Z ^ (b / (b + 1)) / Z = Z ^ (-1 / (b + 1)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one Z]
    rw [← Real.rpow_sub hZ]
    congr 1
    field_simp [hb1]
    ring
  have hinv_P : 1 / algebraicRampSeedP b Z = b ^ (1 / (b + 1)) * Z ^ (-1 / (b + 1)) := by
    rw [algebraicRampSeedP_apply, one_div, mul_inv_rev, mul_comm,
      ← Real.rpow_neg hb.le, ← Real.rpow_neg hZ.le, neg_div, neg_neg]
  rw [deriv_deriv_algebraicRampSeedP hZ, similarityPainleveLikeRHS_apply,
    deriv_algebraicRampSeedP hZ, hPb, hinv_P, algebraicRampSeedP_apply]
  have hcancel :
      (b * (b ^ (-b / (b + 1)) * Z ^ (b / (b + 1))) + 0) / Z -
        b ^ (1 / (b + 1)) * Z ^ (-1 / (b + 1)) = 0 := by
    rw [add_zero]
    calc
      b * (b ^ (-b / (b + 1)) * Z ^ (b / (b + 1))) / Z -
          b ^ (1 / (b + 1)) * Z ^ (-1 / (b + 1))
        = (b * b ^ (-b / (b + 1))) * (Z ^ (b / (b + 1)) / Z) -
            b ^ (1 / (b + 1)) * Z ^ (-1 / (b + 1)) := by ring
      _ = 0 := by rw [hb_pow, hZ_pow_b]; ring
  have halg :
      (b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * Z ^ (1 / (b + 1) - 1))) ^ 2 /
          (b ^ (-1 / (b + 1)) * Z ^ (1 / (b + 1))) -
        (b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * Z ^ (1 / (b + 1) - 1))) / Z =
      b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * ((1 / (b + 1) - 1) * Z ^ (1 / (b + 1) - 2))) := by
    have hC_ne : b ^ (-1 / (b + 1)) ≠ 0 := hC_pos.ne'
    have hZ_α_ne : Z ^ (1 / (b + 1)) ≠ 0 := hZ_α_pos.ne'
    calc
      (b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * Z ^ (1 / (b + 1) - 1))) ^ 2 /
          (b ^ (-1 / (b + 1)) * Z ^ (1 / (b + 1))) -
        (b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * Z ^ (1 / (b + 1) - 1))) / Z
        = b ^ (-1 / (b + 1)) * (1 / (b + 1)) *
            ((1 / (b + 1)) * (Z ^ (1 / (b + 1) - 1) * Z) ^ 2 / (Z ^ (1 / (b + 1)) * Z ^ 2) -
              (Z ^ (1 / (b + 1) - 1) * Z) / Z ^ 2) := by
          field_simp [hC_ne, hZ_α_ne, hZ.ne']
      _ = b ^ (-1 / (b + 1)) * (1 / (b + 1)) *
            ((1 / (b + 1) - 1) * (Z ^ (1 / (b + 1) - 2) * Z ^ 2) / Z ^ 2) := by
          rw [hZ_pow1, hZ_pow2]
          field_simp [hZ_α_ne, hZ.ne']
      _ = b ^ (-1 / (b + 1)) *
            ((1 / (b + 1)) * ((1 / (b + 1) - 1) * Z ^ (1 / (b + 1) - 2))) := by
          field_simp [hZ.ne']
  linarith

/-- For $b > 0$, `algebraicRampSeedP b` solves with $a = 0$ on
$(0, \infty)$. -/
theorem isSimilarityPainleveLikeSol_algebraicRampSeedP {b : ℝ} (hb : 0 < b) :
    IsSimilarityPainleveLikeSol b 0 (algebraicRampSeedP b) (Ioi 0) := by
  rw [isSimilarityPainleveLikeSol_iff]
  intro Z hZ
  have hP_diff : DifferentiableAt ℝ (algebraicRampSeedP b) Z := by
    have hfun : algebraicRampSeedP b = fun W ↦ b ^ (-1 / (b + 1)) * W ^ (1 / (b + 1)) :=
      funext (algebraicRampSeedP_apply b)
    rw [hfun]
    exact (differentiableAt_id.rpow_const (Or.inl hZ.ne')).const_mul _
  have hdP_diff : DifferentiableAt ℝ (deriv (algebraicRampSeedP b)) Z := by
    have hev : deriv (algebraicRampSeedP b) =ᶠ[𝓝 Z]
        fun W ↦ b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * W ^ (1 / (b + 1) - 1)) := by
      filter_upwards [lt_mem_nhds hZ] with W hW
      exact deriv_algebraicRampSeedP hW
    have hd : DifferentiableAt ℝ
        (fun W ↦ b ^ (-1 / (b + 1)) * ((1 / (b + 1)) * W ^ (1 / (b + 1) - 1))) Z :=
      ((differentiableAt_id.rpow_const (Or.inl hZ.ne')).const_mul _).const_mul _
    exact hd.congr_of_eventuallyEq hev
  exact ⟨hZ.ne', (algebraicRampSeedP_pos hb hZ).ne', hP_diff, hdP_diff,
    algebraicRampSeedP_solves_painleveLike hb hZ⟩

/-- Hodograph correspondence between `algebraicRampSeedP b Z` and `similarityRampU b 0 z` under
$z = (b + 1) b^{-b/(b+1)} Z^{b/(b+1)}$ (lines 867–873). -/
theorem similarityHodographU_algebraicRampSeedP {b Z : ℝ} (hb : 0 < b) (hZ : 0 < Z) :
    similarityHodographU b 0 Z (algebraicRampSeedP b Z) =
      similarityRampU b 0 ((b + 1) * b ^ (-b / (b + 1)) * Z ^ (b / (b + 1))) := by
  have hb1 : b + 1 ≠ 0 := by linarith
  have hP_ne : algebraicRampSeedP b Z ≠ 0 := (algebraicRampSeedP_pos hb hZ).ne'
  have hb_sum : -b / (b + 1) + -1 / (b + 1) = -1 := by field_simp [hb1]; ring
  have hZ_sum : b / (b + 1) + 1 / (b + 1) = 1 := by field_simp [hb1]
  have hprod :
      ((b + 1) * b ^ (-b / (b + 1)) * Z ^ (b / (b + 1))) * algebraicRampSeedP b Z =
        (b + 1) * b⁻¹ * Z := by
    rw [algebraicRampSeedP_apply]
    calc
      ((b + 1) * b ^ (-b / (b + 1)) * Z ^ (b / (b + 1))) *
          (b ^ (-1 / (b + 1)) * Z ^ (1 / (b + 1)))
        = (b + 1) * (b ^ (-b / (b + 1)) * b ^ (-1 / (b + 1))) *
            (Z ^ (b / (b + 1)) * Z ^ (1 / (b + 1))) := by ring
      _ = (b + 1) * b⁻¹ * Z := by
          rw [← Real.rpow_add hb, hb_sum, Real.rpow_neg_one, ← Real.rpow_add hZ, hZ_sum,
            Real.rpow_one]
  rw [similarityHodographU_apply, similarityRampU_apply, sub_zero, sub_zero,
    one_div_mul_eq_div, div_div, div_eq_div_iff (mul_ne_zero hP_ne hb.ne') hb1]
  calc
    Z * (b + 1) = ((b + 1) * b⁻¹ * Z) * b := by field_simp [hb.ne']
    _ = ((b + 1) * b ^ (-b / (b + 1)) * Z ^ (b / (b + 1))) *
          (algebraicRampSeedP b Z * b) := by rw [← hprod]; ring

/-- **Hodograph wiring of `algebraicRampSeedP b` to `similarityRampU b 0` (lines 867–873)**:
for $b > 0$ and $z > 0$, transporting `algebraicRampSeedP b` along the explicit hodograph
coordinate $z(Z) = (b + 1) b^{-b/(b+1)} Z^{b/(b+1)}$ (evaluated at
$Z_0 = b (z / (b + 1))^{(b + 1) / b}$) through `similarity_hodograph_thirdOrderODE` yields
`similarityThirdOrderODE b 0 (similarityRampU b 0) z = 0`. -/
theorem similarityThirdOrderODE_similarityRampU_of_algebraicRampSeedP {b z : ℝ}
    (hb : 0 < b) (hz : 0 < z) :
    similarityThirdOrderODE b 0 (similarityRampU b 0) z = 0 := by
  have hb1 : b + 1 ≠ 0 := by linarith
  have hb1_pos : 0 < b + 1 := by linarith
  let z_of_Z : ℝ → ℝ := fun W ↦ (b + 1) * b ^ (-b / (b + 1)) * W ^ (b / (b + 1))
  let Z₀ : ℝ := b * (z / (b + 1)) ^ ((b + 1) / b)
  have hZ₀_pos : 0 < Z₀ :=
    mul_pos hb (Real.rpow_pos_of_pos (div_pos hz hb1_pos) _)
  have hz_at : z_of_Z Z₀ = z := by
    dsimp only [z_of_Z, Z₀]
    have hquot_pos : 0 < z / (b + 1) := div_pos hz hb1_pos
    have hrpow1 : ((z / (b + 1)) ^ ((b + 1) / b)) ^ (b / (b + 1)) = z / (b + 1) := by
      rw [← Real.rpow_mul hquot_pos.le,
        show ((b + 1) / b) * (b / (b + 1)) = 1 by field_simp [hb.ne', hb1], Real.rpow_one]
    have hb_rpow : b ^ (-b / (b + 1)) * b ^ (b / (b + 1)) = 1 := by
      rw [← Real.rpow_add hb, show -b / (b + 1) + b / (b + 1) = 0 by ring, Real.rpow_zero]
    rw [Real.mul_rpow hb.le (Real.rpow_pos_of_pos hquot_pos _).le, hrpow1]
    calc
      (b + 1) * b ^ (-b / (b + 1)) * (b ^ (b / (b + 1)) * (z / (b + 1))) =
          (b + 1) * (b ^ (-b / (b + 1)) * b ^ (b / (b + 1))) * (z / (b + 1)) := by ring
      _ = (b + 1) * 1 * (z / (b + 1)) := by rw [hb_rpow]
      _ = z := by field_simp [hb1]
  have hode :=
    isSimilarityPainleveLikeSol_iff.mp (isSimilarityPainleveLikeSol_algebraicRampSeedP hb)
  have hz_deriv : ∀ᶠ W in 𝓝 Z₀, HasDerivAt z_of_Z (1 / algebraicRampSeedP b W) W := by
    filter_upwards [isOpen_Ioi.mem_nhds hZ₀_pos] with W hW
    dsimp only [z_of_Z]
    have hd :=
      ((hasDerivAt_id' W).rpow_const (p := b / (b + 1)) (Or.inl hW.ne')).const_mul
        ((b + 1) * b ^ (-b / (b + 1)))
    refine hd.congr_deriv ?_
    have hexpW : b / (b + 1) - 1 = -1 / (b + 1) := by field_simp [hb1]; ring
    have hb_coeff : (b + 1) * b ^ (-b / (b + 1)) * (b / (b + 1)) = b ^ (1 / (b + 1)) := by
      calc
        (b + 1) * b ^ (-b / (b + 1)) * (b / (b + 1)) = b ^ (-b / (b + 1)) * b := by
          field_simp [hb1]
        _ = b ^ (-b / (b + 1)) * b ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = b ^ (1 / (b + 1)) := by
          rw [← Real.rpow_add hb]
          congr 1
          field_simp [hb1]
          ring
    have hinv_P : 1 / algebraicRampSeedP b W = b ^ (1 / (b + 1)) * W ^ (-1 / (b + 1)) := by
      rw [algebraicRampSeedP_apply, one_div, mul_inv_rev, mul_comm,
        ← Real.rpow_neg hb.le, ← Real.rpow_neg hW.le, neg_div, neg_neg]
    rw [hexpW, hinv_P, ← hb_coeff]
    ring
  have hU_diff_all : ∀ y : ℝ, DifferentiableAt ℝ (similarityRampU b 0) y := fun y ↦ by
    have hfun : similarityRampU b 0 = fun v ↦ (v - 0) / (b + 1) :=
      funext (similarityRampU_apply b 0)
    rw [hfun]
    exact (differentiableAt_id.sub_const 0).div_const (b + 1)
  have hdU_eq : deriv (similarityRampU b 0) = fun _ ↦ 1 / (b + 1) := by
    ext y
    have hfun : similarityRampU b 0 = fun v ↦ (v - 0) / (b + 1) :=
      funext (similarityRampU_apply b 0)
    rw [hfun]
    exact (((hasDerivAt_id' y).sub_const 0).div_const (b + 1)).deriv
  have hdU_diff_all : ∀ y : ℝ, DifferentiableAt ℝ (deriv (similarityRampU b 0)) y := fun y ↦ by
    rw [hdU_eq]
    exact differentiableAt_const _
  have hddU_diff : DifferentiableAt ℝ (deriv (deriv (similarityRampU b 0))) (z_of_Z Z₀) := by
    have hfn : deriv (deriv (similarityRampU b 0)) = fun _ ↦ 0 := by
      ext y; rw [hdU_eq, deriv_const]
    rw [hfn]
    exact differentiableAt_const _
  have hUz_ev :
      ∀ᶠ W in 𝓝 Z₀, similarityRampU b 0 (z_of_Z W) =
        similarityHodographU b 0 W (algebraicRampSeedP b W) := by
    filter_upwards [isOpen_Ioi.mem_nhds hZ₀_pos] with W hW
    exact (similarityHodographU_algebraicRampSeedP hb hW).symm
  have hmain := similarity_hodograph_thirdOrderODE hb.ne' hZ₀_pos.ne'
    (algebraicRampSeedP_pos hb hZ₀_pos)
    (eventually_of_mem (isOpen_Ioi.mem_nhds hZ₀_pos) fun W hW ↦ (hode W hW).2.2.1)
    (eventually_of_mem (isOpen_Ioi.mem_nhds hZ₀_pos) fun W hW ↦ (hode W hW).2.2.2.1)
    (eventually_of_mem (isOpen_Ioi.mem_nhds hZ₀_pos) fun W hW ↦ (hode W hW).2.2.2.2)
    hz_deriv
    (Eventually.of_forall fun W ↦ hU_diff_all (z_of_Z W))
    (Eventually.of_forall fun W ↦ hdU_diff_all (z_of_Z W))
    hddU_diff hUz_ev
  rwa [hz_at] at hmain

end Papers.arxiv_2201_00265

end
