module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.YangOperators
public import Papers.arxiv_2205_03425.YangBaxterPoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rapidity Scattering Forms, Pure Yang–Baxter Identities, and Mixed-Color YBE Breakdown

Formalization of the rapidity representation, scattering unitarity, pure distinct-color and pure
same-color Yang–Baxter equations, and the explicit breakdown of the mixed-color three-particle
Yang–Baxter equation `\eqref{eq:YBE}` for $\Delta \ne 0$ together with its regular and unreduced
exceptional momentum loci from Section IV and Figure 3 of Zhang and Mussardo
(`arXiv:2205.03425v1`) under standard Lean axioms.

## Main declarations

- **Rapidity forms and unitarity**: `isotropicRapidity`, `isotropicRapidity_def`,
  `distinctRefl`, `distinctRefl_def`, `distinctTrans`, `distinctTrans_def`,
  `yangReflCoeff_false_eq_distinctRefl`, `yangTransCoeff_false_eq_distinctTrans`,
  `yangReflCoeff_false_eq_rapidity`, `yangTransCoeff_false_eq_rapidity`, `sameColorPhase`,
  `sameColorPhase_def`, `yangReflCoeff_true_sub_yangTransCoeff_true`, `sameColorPhase_zero`,
  `sameColorPhase_mul_swap`, `yangYOp_mul_swap_eq_one`.
- **Pure and mixed-color Yang–Baxter equations**: `distinctYangYOp`, `distinctYangYOp_def`,
  `yangYOp_false_eq_distinctYangYOp`, `distinctYangYOp_ybe`, `yangYOp_false_ybe`,
  `sameColorPhase_ybe`, `mixedYBE1`, `mixedYBE1_def`, `mixedYBE2`, `mixedYBE2_def`,
  `mixedMat01`, `mixedMat01_def`, `mixedMat12`, `mixedMat12_def`, `mixedChannelVecYBE_iff`,
  `mixedYBE1_and_mixedYBE2_of_matrixYBE`, `RegularMixedDenoms`, `RegularMixedDenoms_def`,
  `mixedYBE1_zero`, `mixedYBE2_zero`, `mixedMatrixYBE_zero`, `mixedYBE2_iff`,
  `mixedYBE1_and_mixedYBE2_iff`, `mixedYBE1_and_mixedYBE2_forall_delta_iff`
  (with `ybe1_poly_factor`, `ybe2_poly_factor`, `unreducedMixedYBE1`, `unreducedMixedYBE2`,
  `unreducedMixedYBE_factors`, and `unreducedMixedYBE_forall_delta_iff` re-exported from
  `YangBaxterPoly`).

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`) and
  `YBE.jpg`.
- Section IV (`\label{sec:multi}`, `\eqref{eq:reflcoeff}`, `\eqref{eq:transcoeff}`,
  `\eqref{eq:YBE}`, lines 425–466) and Figure 3. Note: in Figure 3
  (`YBE.jpg`) bottom-right, the top-right crossing is mislabeled $T_{ij}$ where the
  incoming/outgoing colors reflect and the text `\eqref{eq:YBE}` correctly has $R_{ij}$.

## Formalization notes

On the regular locus with nonvanishing scattering denominators and $\mu_i \ne 0$, `\eqref{eq:YBE}`
holds across $\Delta \ge 0$ if and only if $\mu_k = 1$, $\mu_j = \mu_i$, $\mu_k = \mu_j$, or
$\mu_k = \mu_i$ (`mixedYBE1_and_mixedYBE2_forall_delta_iff`); the three additional relations
$\mu_j = 2 - 1/\mu_i$, $\mu_k = 2 - 1/\mu_j$, $\mu_k = 2 - 1/\mu_i$ in lines 461–463 arise as
roots of the unreduced cross-multiplied polynomials where the two-body denominators
$\mu_a \mu_b - 2\mu_a + 1$ vanish (`unreducedMixedYBE_forall_delta_iff`), and at fixed generic
regular momenta the $\Delta \to \infty$ limit of $\Theta_{ab}$ does not satisfy `\eqref{eq:YBE}`
(see `## Formalization Notes` in `Papers/arxiv_2205_03425/README.md`).
-/

public section

namespace Papers.arxiv_2205_03425

open scoped Matrix

/-! ### 1. Rapidity forms, scattering unitarity, and pure YBE -/

/-- Isotropic rational rapidity $\lambda(\mu) = \frac{i}{2}\frac{\mu + 1}{\mu - 1}$. -/
noncomputable def isotropicRapidity (μ : ℂ) : ℂ :=
  (Complex.I / 2) * (μ + 1) / (μ - 1)

/-- Unfolded formula for `isotropicRapidity`. -/
theorem isotropicRapidity_def (μ : ℂ) :
    isotropicRapidity μ = (Complex.I / 2) * (μ + 1) / (μ - 1) := by rfl

/-- Simplified distinct-color reflection amplitude $R_{12} = -\frac{(\mu_1 - 1)(\mu_2 - 1)}
{\mu_1 \mu_2 - 2\mu_1 + 1}$. -/
noncomputable def distinctRefl (μ₁ μ₂ : ℂ) : ℂ :=
  -((μ₁ - 1) * (μ₂ - 1)) / (μ₁ * μ₂ - 2 * μ₁ + 1)

/-- Unfolded formula for `distinctRefl`. -/
theorem distinctRefl_def (μ₁ μ₂ : ℂ) :
    distinctRefl μ₁ μ₂ = -((μ₁ - 1) * (μ₂ - 1)) / (μ₁ * μ₂ - 2 * μ₁ + 1) := by rfl

/-- Simplified distinct-color transmission amplitude $T_{12} = -\frac{\mu_1 - \mu_2}
{\mu_1 \mu_2 - 2\mu_1 + 1}$. -/
noncomputable def distinctTrans (μ₁ μ₂ : ℂ) : ℂ :=
  -(μ₁ - μ₂) / (μ₁ * μ₂ - 2 * μ₁ + 1)

/-- Unfolded formula for `distinctTrans`. -/
theorem distinctTrans_def (μ₁ μ₂ : ℂ) :
    distinctTrans μ₁ μ₂ = -(μ₁ - μ₂) / (μ₁ * μ₂ - 2 * μ₁ + 1) := by rfl

/-- Away from $\mu_1 \mu_2 + 1 = 0$, `yangReflCoeff Δ false` simplifies to `distinctRefl`. -/
theorem yangReflCoeff_false_eq_distinctRefl (Δ : ℂ) {μ₁ μ₂ : ℂ}
    (h12 : μ₁ * μ₂ + 1 ≠ 0) (hd : μ₁ * μ₂ - 2 * μ₁ + 1 ≠ 0) :
    yangReflCoeff Δ false μ₁ μ₂ = distinctRefl μ₁ μ₂ := by
  rw [yangReflCoeff_def, distinctRefl_def]
  simp only [Bool.false_eq_true, ↓reduceIte, ← neg_div]
  have h0 : (μ₁ * μ₂ + 1 + 2 * Δ * 0 * μ₁) * (μ₁ * μ₂ + 1 + 2 * (Δ * 0 - 1) * μ₁) =
      (μ₁ * μ₂ + 1) * (μ₁ * μ₂ - 2 * μ₁ + 1) := by ring
  have hden : (μ₁ * μ₂ + 1) * (μ₁ * μ₂ - 2 * μ₁ + 1) ≠ 0 := mul_ne_zero h12 hd
  rw [h0]
  apply mul_right_cancel₀ hden
  rw [div_mul_cancel₀ _ hden,
    show -((μ₁ - 1) * (μ₂ - 1)) / (μ₁ * μ₂ - 2 * μ₁ + 1) *
        ((μ₁ * μ₂ + 1) * (μ₁ * μ₂ - 2 * μ₁ + 1)) =
      -((μ₁ - 1) * (μ₂ - 1)) * (μ₁ * μ₂ + 1) by
      rw [mul_comm (μ₁ * μ₂ + 1), ← mul_assoc, div_mul_cancel₀ _ hd]]
  ring

/-- Away from $\mu_1 \mu_2 + 1 = 0$, `yangTransCoeff Δ false` simplifies to `distinctTrans`. -/
theorem yangTransCoeff_false_eq_distinctTrans (Δ : ℂ) {μ₁ μ₂ : ℂ}
    (h12 : μ₁ * μ₂ + 1 ≠ 0) (hd : μ₁ * μ₂ - 2 * μ₁ + 1 ≠ 0) :
    yangTransCoeff Δ false μ₁ μ₂ = distinctTrans μ₁ μ₂ := by
  rw [yangTransCoeff_def, distinctTrans_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h0 : (μ₁ * μ₂ + 1 + 2 * Δ * 0 * μ₁) * (μ₁ * μ₂ + 1 + 2 * (Δ * 0 - 1) * μ₁) =
      (μ₁ * μ₂ + 1) * (μ₁ * μ₂ - 2 * μ₁ + 1) := by ring
  have hden : (μ₁ * μ₂ + 1) * (μ₁ * μ₂ - 2 * μ₁ + 1) ≠ 0 := mul_ne_zero h12 hd
  rw [h0]
  apply mul_right_cancel₀ hden
  rw [div_mul_cancel₀ _ hden,
    show -(μ₁ - μ₂) / (μ₁ * μ₂ - 2 * μ₁ + 1) *
        ((μ₁ * μ₂ + 1) * (μ₁ * μ₂ - 2 * μ₁ + 1)) =
      -(μ₁ - μ₂) * (μ₁ * μ₂ + 1) by
      rw [mul_comm (μ₁ * μ₂ + 1), ← mul_assoc, div_mul_cancel₀ _ hd]]
  ring

private lemma isotropicRapidity_diff_add_I {μ₁ μ₂ : ℂ} (h1 : μ₁ ≠ 1) (h2 : μ₂ ≠ 1) :
    isotropicRapidity μ₁ - isotropicRapidity μ₂ + Complex.I =
      Complex.I * (μ₁ * μ₂ - 2 * μ₁ + 1) / ((μ₁ - 1) * (μ₂ - 1)) := by
  unfold isotropicRapidity
  have h1' : μ₁ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2' : μ₂ - 1 ≠ 0 := sub_ne_zero.mpr h2
  field_simp [h1', h2']; ring

/-- Rapidity representation $R_{12}^{ab}(\Delta) = \frac{-i}{\lambda_1 - \lambda_2 + i}$ for
distinct-species scattering. -/
theorem yangReflCoeff_false_eq_rapidity (Δ : ℂ) {μ₁ μ₂ : ℂ}
    (h1 : μ₁ ≠ 1) (h2 : μ₂ ≠ 1) (h12 : μ₁ * μ₂ + 1 ≠ 0)
    (hd : μ₁ * μ₂ - 2 * μ₁ + 1 ≠ 0) :
    yangReflCoeff Δ false μ₁ μ₂ =
      -Complex.I / (isotropicRapidity μ₁ - isotropicRapidity μ₂ + Complex.I) := by
  rw [yangReflCoeff_false_eq_distinctRefl Δ h12 hd, isotropicRapidity_diff_add_I h1 h2]
  unfold distinctRefl
  have h1' : μ₁ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2' : μ₂ - 1 ≠ 0 := sub_ne_zero.mpr h2
  field_simp [h1', h2', hd, Complex.I_ne_zero]

/-- Rapidity representation $T_{12}^{ab}(\Delta) = \frac{\lambda_1 - \lambda_2}{\lambda_1 -
\lambda_2 + i}$ for distinct-species scattering. -/
theorem yangTransCoeff_false_eq_rapidity (Δ : ℂ) {μ₁ μ₂ : ℂ}
    (h1 : μ₁ ≠ 1) (h2 : μ₂ ≠ 1) (h12 : μ₁ * μ₂ + 1 ≠ 0)
    (hd : μ₁ * μ₂ - 2 * μ₁ + 1 ≠ 0) :
    yangTransCoeff Δ false μ₁ μ₂ =
      (isotropicRapidity μ₁ - isotropicRapidity μ₂) /
        (isotropicRapidity μ₁ - isotropicRapidity μ₂ + Complex.I) := by
  rw [yangTransCoeff_false_eq_distinctTrans Δ h12 hd, isotropicRapidity_diff_add_I h1 h2]
  unfold distinctTrans isotropicRapidity
  have h1' : μ₁ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2' : μ₂ - 1 ≠ 0 := sub_ne_zero.mpr h2
  field_simp [h1', h2', hd, Complex.I_ne_zero]; ring

/-- Same-species two-body scattering phase $\Theta_{12}(\Delta) = -\frac{\mu_1 \mu_2 + 1 +
2\Delta\mu_2}{\mu_1 \mu_2 + 1 + 2\Delta\mu_1}$. -/
noncomputable def sameColorPhase (Δ μ₁ μ₂ : ℂ) : ℂ :=
  -(μ₁ * μ₂ + 1 + 2 * Δ * μ₂) / (μ₁ * μ₂ + 1 + 2 * Δ * μ₁)

/-- Unfolded formula for `sameColorPhase`. -/
theorem sameColorPhase_def (Δ μ₁ μ₂ : ℂ) :
    sameColorPhase Δ μ₁ μ₂ = -(μ₁ * μ₂ + 1 + 2 * Δ * μ₂) / (μ₁ * μ₂ + 1 + 2 * Δ * μ₁) := by
  rfl

/-- For identical species ($\pi(\tau_{a,a+1}) = -1$), the scalar $Y$-eigenvalue
$R_{12}^{a(a+1)}(\Delta) - T_{12}^{a(a+1)}(\Delta)$ equals `sameColorPhase Δ μ₁ μ₂`. -/
theorem yangReflCoeff_true_sub_yangTransCoeff_true {Δ μ₁ μ₂ : ℂ}
    (hd₁ : μ₁ * μ₂ + 1 + 2 * Δ * μ₁ ≠ 0)
    (hd₂ : μ₁ * μ₂ + 1 + 2 * (Δ - 1) * μ₁ ≠ 0) :
    yangReflCoeff Δ true μ₁ μ₂ - yangTransCoeff Δ true μ₁ μ₂ =
      sameColorPhase Δ μ₁ μ₂ := by
  rw [yangReflCoeff_def, yangTransCoeff_def, sameColorPhase_def]
  simp only [↓reduceIte, mul_one, ← neg_div]
  have hden : (μ₁ * μ₂ + 1 + 2 * Δ * μ₁) * (μ₁ * μ₂ + 1 + 2 * (Δ - 1) * μ₁) ≠ 0 :=
    mul_ne_zero hd₁ hd₂
  apply mul_right_cancel₀ hden
  rw [sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden,
    show -(μ₁ * μ₂ + 1 + 2 * Δ * μ₂) / (μ₁ * μ₂ + 1 + 2 * Δ * μ₁) *
        ((μ₁ * μ₂ + 1 + 2 * Δ * μ₁) * (μ₁ * μ₂ + 1 + 2 * (Δ - 1) * μ₁)) =
      -(μ₁ * μ₂ + 1 + 2 * Δ * μ₂) * (μ₁ * μ₂ + 1 + 2 * (Δ - 1) * μ₁) by
      rw [← mul_assoc, div_mul_cancel₀ _ hd₁]]
  ring

/-- At the isotropic point $\Delta = 0$, `sameColorPhase 0 μ₁ μ₂ = -1` whenever
$\mu_1 \mu_2 + 1 \ne 0$. -/
theorem sameColorPhase_zero {μ₁ μ₂ : ℂ} (h12 : μ₁ * μ₂ + 1 ≠ 0) :
    sameColorPhase 0 μ₁ μ₂ = -1 := by
  unfold sameColorPhase; simp only [mul_zero, zero_mul, add_zero]; field_simp [h12]

/-- Scalar unitarity $\Theta_{12}(\Delta)\Theta_{21}(\Delta) = 1$ for identical species. -/
theorem sameColorPhase_mul_swap {Δ μ₁ μ₂ : ℂ}
    (hd₁ : μ₁ * μ₂ + 1 + 2 * Δ * μ₁ ≠ 0)
    (hd₂ : μ₂ * μ₁ + 1 + 2 * Δ * μ₂ ≠ 0) :
    sameColorPhase Δ μ₁ μ₂ * sameColorPhase Δ μ₂ μ₁ = 1 := by
  have h12 : (μ₁ * μ₂ + 1 + 2 * Δ * μ₁) * (μ₂ * μ₁ + 1 + 2 * Δ * μ₂) ≠ 0 := mul_ne_zero hd₁ hd₂
  apply mul_right_cancel₀ h12
  rw [sameColorPhase_def, sameColorPhase_def, div_mul_div_comm, div_mul_cancel₀ _ h12]
  ring

/-- Operator unitarity $Y_{12}^{ab}(\Delta) Y_{21}^{ab}(\Delta) = \mathbf{1}$ for both identical
and distinct species. -/
theorem yangYOp_mul_swap_eq_one {n : ℕ} {Δ : ℂ} {sameColor : Bool} {a b : Fin n} {μ₁ μ₂ : ℂ}
    (hden₁ :
      (μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ₁) *
        (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₁) ≠ 0)
    (hden₂ :
      (μ₂ * μ₁ + 1 + 2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ₂) *
        (μ₂ * μ₁ + 1 + 2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₂) ≠ 0) :
    yangYOp n Δ sameColor a b μ₁ μ₂ * yangYOp n Δ sameColor a b μ₂ μ₁ = 1 := by
  let D₁ := (μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ₁) *
    (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₁)
  let D₂ := (μ₂ * μ₁ + 1 + 2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ₂) *
    (μ₂ * μ₁ + 1 + 2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₂)
  have hd12 : D₁ * D₂ ≠ 0 := mul_ne_zero hden₁ hden₂
  have hdiag : yangReflCoeff Δ sameColor μ₁ μ₂ * yangReflCoeff Δ sameColor μ₂ μ₁ +
      yangTransCoeff Δ sameColor μ₁ μ₂ * yangTransCoeff Δ sameColor μ₂ μ₁ = 1 := by
    apply mul_right_cancel₀ hd12
    rw [add_mul, yangReflCoeff_def, yangReflCoeff_def, yangTransCoeff_def, yangTransCoeff_def]
    simp only [← neg_div]
    change (_ / D₁ * (_ / D₂)) * (D₁ * D₂) + (_ / D₁ * (_ / D₂)) * (D₁ * D₂) = 1 * (D₁ * D₂)
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_cancel₀ _ hd12, div_mul_cancel₀ _ hd12]
    dsimp [D₁, D₂]; ring
  have hoff : yangReflCoeff Δ sameColor μ₁ μ₂ * yangTransCoeff Δ sameColor μ₂ μ₁ +
      yangTransCoeff Δ sameColor μ₁ μ₂ * yangReflCoeff Δ sameColor μ₂ μ₁ = 0 := by
    apply mul_right_cancel₀ hd12
    rw [add_mul, yangReflCoeff_def, yangReflCoeff_def, yangTransCoeff_def, yangTransCoeff_def]
    simp only [← neg_div]
    change (_ / D₁ * (_ / D₂)) * (D₁ * D₂) + (_ / D₁ * (_ / D₂)) * (D₁ * D₂) = 0 * (D₁ * D₂)
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_cancel₀ _ hd12, div_mul_cancel₀ _ hd12]
    dsimp [D₁, D₂]; ring
  rw [yangYOp_def, yangYOp_def]
  calc _ = (yangReflCoeff Δ sameColor μ₁ μ₂ * yangReflCoeff Δ sameColor μ₂ μ₁ +
        yangTransCoeff Δ sameColor μ₁ μ₂ * yangTransCoeff Δ sameColor μ₂ μ₁) • 1 +
      (yangReflCoeff Δ sameColor μ₁ μ₂ * yangTransCoeff Δ sameColor μ₂ μ₁ +
        yangTransCoeff Δ sameColor μ₁ μ₂ * yangReflCoeff Δ sameColor μ₂ μ₁) •
        leftRegRep n (Equiv.swap a b) := by
        simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one,
          leftRegRep_swap_mul_self, add_smul]
        abel
    _ = 1 := by rw [hdiag, hoff, one_smul, zero_smul, add_zero]

/-- Distinct-species Yang $Y$-operator built from `distinctRefl` and `distinctTrans`. -/
noncomputable def distinctYangYOp (n : ℕ) (a b : Fin n) (μ₁ μ₂ : ℂ) :
    (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ) :=
  distinctRefl μ₁ μ₂ • 1 + distinctTrans μ₁ μ₂ • leftRegRep n (Equiv.swap a b)

/-- Unfolded formula for `distinctYangYOp`. -/
theorem distinctYangYOp_def (n : ℕ) (a b : Fin n) (μ₁ μ₂ : ℂ) :
    distinctYangYOp n a b μ₁ μ₂ =
      distinctRefl μ₁ μ₂ • 1 + distinctTrans μ₁ μ₂ • leftRegRep n (Equiv.swap a b) := by
  rfl

/-- Away from $\mu_1 \mu_2 + 1 = 0$, `yangYOp n Δ false` coincides with `distinctYangYOp`. -/
theorem yangYOp_false_eq_distinctYangYOp (n : ℕ) (Δ : ℂ) (a b : Fin n) {μ₁ μ₂ : ℂ}
    (h12 : μ₁ * μ₂ + 1 ≠ 0) (hd : μ₁ * μ₂ - 2 * μ₁ + 1 ≠ 0) :
    yangYOp n Δ false a b μ₁ μ₂ = distinctYangYOp n a b μ₁ μ₂ := by
  rw [yangYOp_def, distinctYangYOp_def, yangReflCoeff_false_eq_distinctRefl Δ h12 hd,
    yangTransCoeff_false_eq_distinctTrans Δ h12 hd]

/-- Pure distinct-species operator Yang–Baxter equation
$Y_{jk}^{xy} Y_{ik}^{yz} Y_{ij}^{xy} = Y_{ij}^{yz} Y_{ik}^{xy} Y_{jk}^{yz}$ for pairwise distinct
indices $x, y, z \in \mathrm{Fin}\, n$. -/
theorem distinctYangYOp_ybe {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    {μᵢ μⱼ μₖ : ℂ} (hd_ij : μᵢ * μⱼ - 2 * μᵢ + 1 ≠ 0)
    (hd_jk : μⱼ * μₖ - 2 * μⱼ + 1 ≠ 0) (hd_ik : μᵢ * μₖ - 2 * μᵢ + 1 ≠ 0) :
    distinctYangYOp n x y μⱼ μₖ * distinctYangYOp n y z μᵢ μₖ * distinctYangYOp n x y μᵢ μⱼ =
      distinctYangYOp n y z μᵢ μⱼ * distinctYangYOp n x y μᵢ μₖ *
        distinctYangYOp n y z μⱼ μₖ := by
  let s₁ := leftRegRep n (Equiv.swap x y)
  let s₂ := leftRegRep n (Equiv.swap y z)
  have hs1_sq : s₁ * s₁ = 1 := leftRegRep_swap_mul_self n x y
  have hs2_sq : s₂ * s₂ = 1 := leftRegRep_swap_mul_self n y z
  have hbraid : s₁ * (s₂ * s₁) = s₂ * (s₁ * s₂) := by
    dsimp only [s₁, s₂]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1; refine Equiv.ext fun w ↦ ?_
    rcases eq_or_ne w x with rfl | hwx
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz,
        Equiv.swap_apply_left, Equiv.swap_apply_left]
    · rcases eq_or_ne w y with rfl | hwy
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm, Equiv.swap_apply_right]
      · rcases eq_or_ne w z with rfl | hwz
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm, Equiv.swap_apply_right,
            Equiv.swap_apply_right, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxy hxz]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwx hwy,
            Equiv.swap_apply_of_ne_of_ne hwy hwz, Equiv.swap_apply_of_ne_of_ne hwx hwy,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwy hwz,
            Equiv.swap_apply_of_ne_of_ne hwx hwy, Equiv.swap_apply_of_ne_of_ne hwy hwz]
  let D := (μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1) * (μᵢ * μₖ - 2 * μᵢ + 1)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hd_ij hd_jk) hd_ik
  have h3a (a b c : ℂ) :
      (a / (μⱼ * μₖ - 2 * μⱼ + 1)) * (b / (μᵢ * μₖ - 2 * μᵢ + 1)) *
        (c / (μᵢ * μⱼ - 2 * μᵢ + 1)) * D = a * b * c := by
    rw [div_mul_div_comm, div_mul_div_comm,
      show (μⱼ * μₖ - 2 * μⱼ + 1) * (μᵢ * μₖ - 2 * μᵢ + 1) * (μᵢ * μⱼ - 2 * μᵢ + 1) = D by
        dsimp [D]; ring,
      div_mul_cancel₀ _ hD]
  have h3b (a b c : ℂ) :
      (a / (μᵢ * μⱼ - 2 * μᵢ + 1)) * (b / (μᵢ * μₖ - 2 * μᵢ + 1)) *
        (c / (μⱼ * μₖ - 2 * μⱼ + 1)) * D = a * b * c := by
    rw [div_mul_div_comm, div_mul_div_comm,
      show (μᵢ * μⱼ - 2 * μᵢ + 1) * (μᵢ * μₖ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1) = D by
        dsimp [D]; ring,
      div_mul_cancel₀ _ hD]
  have hc_s1 : distinctRefl μⱼ μₖ * distinctRefl μᵢ μₖ * distinctTrans μᵢ μⱼ +
      distinctTrans μⱼ μₖ * distinctRefl μᵢ μₖ * distinctRefl μᵢ μⱼ =
      distinctRefl μᵢ μⱼ * distinctTrans μᵢ μₖ * distinctRefl μⱼ μₖ := by
    apply mul_right_cancel₀ hD
    rw [add_mul]; simp only [distinctRefl_def, distinctTrans_def]
    rw [h3a, h3a, h3b]; ring
  have hc_s2 : distinctRefl μⱼ μₖ * distinctTrans μᵢ μₖ * distinctRefl μᵢ μⱼ =
      distinctRefl μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctTrans μⱼ μₖ +
        distinctTrans μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctRefl μⱼ μₖ := by
    apply mul_right_cancel₀ hD
    rw [add_mul]; simp only [distinctRefl_def, distinctTrans_def]
    rw [h3a, h3b, h3b]; ring
  unfold distinctYangYOp
  have hlhs : (distinctRefl μⱼ μₖ • 1 + distinctTrans μⱼ μₖ • s₁) *
      (distinctRefl μᵢ μₖ • 1 + distinctTrans μᵢ μₖ • s₂) *
      (distinctRefl μᵢ μⱼ • 1 + distinctTrans μᵢ μⱼ • s₁) =
      (distinctRefl μⱼ μₖ * distinctRefl μᵢ μₖ * distinctRefl μᵢ μⱼ +
        distinctTrans μⱼ μₖ * distinctRefl μᵢ μₖ * distinctTrans μᵢ μⱼ) • 1 +
      (distinctRefl μⱼ μₖ * distinctRefl μᵢ μₖ * distinctTrans μᵢ μⱼ +
        distinctTrans μⱼ μₖ * distinctRefl μᵢ μₖ * distinctRefl μᵢ μⱼ) • s₁ +
      (distinctRefl μⱼ μₖ * distinctTrans μᵢ μₖ * distinctRefl μᵢ μⱼ) • s₂ +
      (distinctTrans μⱼ μₖ * distinctTrans μᵢ μₖ * distinctRefl μᵢ μⱼ) • (s₁ * s₂) +
      (distinctRefl μⱼ μₖ * distinctTrans μᵢ μₖ * distinctTrans μᵢ μⱼ) • (s₂ * s₁) +
      (distinctTrans μⱼ μₖ * distinctTrans μᵢ μₖ * distinctTrans μᵢ μⱼ) • (s₁ * (s₂ * s₁)) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hs1_sq, add_smul, mul_assoc]
    abel
  have hrhs : (distinctRefl μᵢ μⱼ • 1 + distinctTrans μᵢ μⱼ • s₂) *
      (distinctRefl μᵢ μₖ • 1 + distinctTrans μᵢ μₖ • s₁) *
      (distinctRefl μⱼ μₖ • 1 + distinctTrans μⱼ μₖ • s₂) =
      (distinctRefl μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctRefl μⱼ μₖ +
        distinctTrans μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctTrans μⱼ μₖ) • 1 +
      (distinctRefl μᵢ μⱼ * distinctTrans μᵢ μₖ * distinctRefl μⱼ μₖ) • s₁ +
      (distinctRefl μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctTrans μⱼ μₖ +
        distinctTrans μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctRefl μⱼ μₖ) • s₂ +
      (distinctRefl μᵢ μⱼ * distinctTrans μᵢ μₖ * distinctTrans μⱼ μₖ) • (s₁ * s₂) +
      (distinctTrans μᵢ μⱼ * distinctTrans μᵢ μₖ * distinctRefl μⱼ μₖ) • (s₂ * s₁) +
      (distinctTrans μᵢ μⱼ * distinctTrans μᵢ μₖ * distinctTrans μⱼ μₖ) • (s₂ * (s₁ * s₂)) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hs2_sq, add_smul, mul_assoc]
    abel
  change (distinctRefl μⱼ μₖ • 1 + distinctTrans μⱼ μₖ • s₁) * _ * _ =
    (distinctRefl μᵢ μⱼ • 1 + distinctTrans μᵢ μⱼ • s₂) * _ * _
  rw [hlhs, hrhs, hc_s1, hc_s2, hbraid]
  have h0 : distinctRefl μⱼ μₖ * distinctRefl μᵢ μₖ * distinctRefl μᵢ μⱼ +
      distinctTrans μⱼ μₖ * distinctRefl μᵢ μₖ * distinctTrans μᵢ μⱼ =
      distinctRefl μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctRefl μⱼ μₖ +
        distinctTrans μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctTrans μⱼ μₖ := by ring
  have h12 : distinctTrans μⱼ μₖ * distinctTrans μᵢ μₖ * distinctRefl μᵢ μⱼ =
      distinctRefl μᵢ μⱼ * distinctTrans μᵢ μₖ * distinctTrans μⱼ μₖ := by ring
  have h21 : distinctRefl μⱼ μₖ * distinctTrans μᵢ μₖ * distinctTrans μᵢ μⱼ =
      distinctTrans μᵢ μⱼ * distinctTrans μᵢ μₖ * distinctRefl μⱼ μₖ := by ring
  have hw : distinctTrans μⱼ μₖ * distinctTrans μᵢ μₖ * distinctTrans μᵢ μⱼ =
      distinctTrans μᵢ μⱼ * distinctTrans μᵢ μₖ * distinctTrans μⱼ μₖ := by ring
  rw [h0, h12, h21, hw]

/-- Pure distinct-species Yang–Baxter equation for `yangYOp n Δ false` at arbitrary $\Delta$. -/
theorem yangYOp_false_ybe {n : ℕ} (Δ : ℂ) {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) {μᵢ μⱼ μₖ : ℂ}
    (h_ij : μᵢ * μⱼ + 1 ≠ 0) (h_jk : μⱼ * μₖ + 1 ≠ 0) (h_ik : μᵢ * μₖ + 1 ≠ 0)
    (hd_ij : μᵢ * μⱼ - 2 * μᵢ + 1 ≠ 0) (hd_jk : μⱼ * μₖ - 2 * μⱼ + 1 ≠ 0)
    (hd_ik : μᵢ * μₖ - 2 * μᵢ + 1 ≠ 0) :
    yangYOp n Δ false x y μⱼ μₖ * yangYOp n Δ false y z μᵢ μₖ * yangYOp n Δ false x y μᵢ μⱼ =
      yangYOp n Δ false y z μᵢ μⱼ * yangYOp n Δ false x y μᵢ μₖ *
        yangYOp n Δ false y z μⱼ μₖ := by
  rw [yangYOp_false_eq_distinctYangYOp n Δ x y h_jk hd_jk,
    yangYOp_false_eq_distinctYangYOp n Δ y z h_ik hd_ik,
    yangYOp_false_eq_distinctYangYOp n Δ x y h_ij hd_ij,
    yangYOp_false_eq_distinctYangYOp n Δ y z h_ij hd_ij,
    yangYOp_false_eq_distinctYangYOp n Δ x y h_ik hd_ik,
    yangYOp_false_eq_distinctYangYOp n Δ y z h_jk hd_jk]
  exact distinctYangYOp_ybe hxy hyz hxz hd_ij hd_jk hd_ik

/-- Pure identical-species scalar Yang–Baxter equation $\Theta_{jk}\Theta_{ik}\Theta_{ij} =
\Theta_{ij}\Theta_{ik}\Theta_{jk}$ for arbitrary $\Delta$. -/
theorem sameColorPhase_ybe (Δ μᵢ μⱼ μₖ : ℂ) :
    sameColorPhase Δ μⱼ μₖ * sameColorPhase Δ μᵢ μₖ * sameColorPhase Δ μᵢ μⱼ =
      sameColorPhase Δ μᵢ μⱼ * sameColorPhase Δ μᵢ μₖ * sameColorPhase Δ μⱼ μₖ := by ring

/-! ### 2. Mixed-color Yang–Baxter breakdown and exceptional momentum loci -/

/-- First mixed-color three-particle Yang–Baxter equation (Figure 3 top, incoming and outgoing
$(\mathrm{red}, \mathrm{red}, \mathrm{blue})$):
$\Theta_{jk} R_{ik} \Theta_{ij} = R_{ij} \Theta_{ik} R_{jk} + T_{ij} R_{ik} T_{jk}$. -/
def mixedYBE1 (Δ μᵢ μⱼ μₖ : ℂ) : Prop :=
  sameColorPhase Δ μⱼ μₖ * distinctRefl μᵢ μₖ * sameColorPhase Δ μᵢ μⱼ =
    distinctRefl μᵢ μⱼ * sameColorPhase Δ μᵢ μₖ * distinctRefl μⱼ μₖ +
      distinctTrans μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctTrans μⱼ μₖ

/-- Unfolded characterization of `mixedYBE1`. -/
theorem mixedYBE1_def (Δ μᵢ μⱼ μₖ : ℂ) :
    mixedYBE1 Δ μᵢ μⱼ μₖ ↔
      sameColorPhase Δ μⱼ μₖ * distinctRefl μᵢ μₖ * sameColorPhase Δ μᵢ μⱼ =
        distinctRefl μᵢ μⱼ * sameColorPhase Δ μᵢ μₖ * distinctRefl μⱼ μₖ +
          distinctTrans μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctTrans μⱼ μₖ := by
  rfl

/-- Second mixed-color three-particle Yang–Baxter equation (Figure 3 bottom, incoming
$(\mathrm{red}, \mathrm{red}, \mathrm{blue})$ to outgoing $(\mathrm{red}, \mathrm{blue},
\mathrm{red})$):
$R_{jk} T_{ik} \Theta_{ij} = T_{ij} \Theta_{ik} R_{jk} + R_{ij} R_{ik} T_{jk}$. -/
def mixedYBE2 (Δ μᵢ μⱼ μₖ : ℂ) : Prop :=
  distinctRefl μⱼ μₖ * distinctTrans μᵢ μₖ * sameColorPhase Δ μᵢ μⱼ =
    distinctTrans μᵢ μⱼ * sameColorPhase Δ μᵢ μₖ * distinctRefl μⱼ μₖ +
      distinctRefl μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctTrans μⱼ μₖ

/-- Unfolded characterization of `mixedYBE2`. -/
theorem mixedYBE2_def (Δ μᵢ μⱼ μₖ : ℂ) :
    mixedYBE2 Δ μᵢ μⱼ μₖ ↔
      distinctRefl μⱼ μₖ * distinctTrans μᵢ μₖ * sameColorPhase Δ μᵢ μⱼ =
        distinctTrans μᵢ μⱼ * sameColorPhase Δ μᵢ μₖ * distinctRefl μⱼ μₖ +
          distinctRefl μᵢ μⱼ * distinctRefl μᵢ μₖ * distinctTrans μⱼ μₖ := by
  rfl

/-- Three-channel mixed-color scattering matrix $Y^{01}(\Delta, u, v)$ on the basis
$\{(\mathrm{red}, \mathrm{red}, \mathrm{blue}), (\mathrm{red}, \mathrm{blue}, \mathrm{red}),
(\mathrm{blue}, \mathrm{red}, \mathrm{red})\} \cong \mathrm{Fin}\, 3$. -/
noncomputable def mixedMat01 (Δ u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r s ↦
    match r.1, s.1 with
    | 0, 0 => sameColorPhase Δ u v
    | 1, 1 => distinctRefl u v | 1, 2 => distinctTrans u v
    | 2, 1 => distinctTrans u v | 2, 2 => distinctRefl u v
    | _, _ => 0

/-- Unfolded formula for `mixedMat01`. -/
theorem mixedMat01_def (Δ u v : ℂ) :
    mixedMat01 Δ u v = Matrix.of fun r s ↦
      match r.1, s.1 with
      | 0, 0 => sameColorPhase Δ u v
      | 1, 1 => distinctRefl u v | 1, 2 => distinctTrans u v
      | 2, 1 => distinctTrans u v | 2, 2 => distinctRefl u v
      | _, _ => 0 := by
  rfl

/-- Three-channel mixed-color scattering matrix $Y^{12}(\Delta, u, v)$ on the basis
$\{(\mathrm{red}, \mathrm{red}, \mathrm{blue}), (\mathrm{red}, \mathrm{blue}, \mathrm{red}),
(\mathrm{blue}, \mathrm{red}, \mathrm{red})\} \cong \mathrm{Fin}\, 3$. -/
noncomputable def mixedMat12 (Δ u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r s ↦
    match r.1, s.1 with
    | 0, 0 => distinctRefl u v | 0, 1 => distinctTrans u v
    | 1, 0 => distinctTrans u v | 1, 1 => distinctRefl u v
    | 2, 2 => sameColorPhase Δ u v
    | _, _ => 0

/-- Unfolded formula for `mixedMat12`. -/
theorem mixedMat12_def (Δ u v : ℂ) :
    mixedMat12 Δ u v = Matrix.of fun r s ↦
      match r.1, s.1 with
      | 0, 0 => distinctRefl u v | 0, 1 => distinctTrans u v
      | 1, 0 => distinctTrans u v | 1, 1 => distinctRefl u v
      | 2, 2 => sameColorPhase Δ u v
      | _, _ => 0 := by
  rfl

/-- On the incoming configuration $e_0 = (\mathrm{red}, \mathrm{red}, \mathrm{blue})$ depicted in
Figure 3, the three-channel scattering equality $(Y^{01}_{jk} Y^{12}_{ik} Y^{01}_{ij}) e_0 =
(Y^{12}_{ij} Y^{01}_{ik} Y^{12}_{jk}) e_0$ holds if and only if `mixedYBE1` and `mixedYBE2` hold. -/
theorem mixedChannelVecYBE_iff (Δ μᵢ μⱼ μₖ : ℂ) :
    (mixedMat01 Δ μⱼ μₖ * mixedMat12 Δ μᵢ μₖ * mixedMat01 Δ μᵢ μⱼ) *ᵥ ![1, 0, 0] =
      (mixedMat12 Δ μᵢ μⱼ * mixedMat01 Δ μᵢ μₖ * mixedMat12 Δ μⱼ μₖ) *ᵥ ![1, 0, 0] ↔
      mixedYBE1 Δ μᵢ μⱼ μₖ ∧ mixedYBE2 Δ μᵢ μⱼ μₖ := by
  have he0 : (![1, 0, 0] : Fin 3 → ℂ) 0 = 1 := rfl
  have he1 : (![1, 0, 0] : Fin 3 → ℂ) 1 = 0 := rfl
  have he2 : (![1, 0, 0] : Fin 3 → ℂ) 2 = 0 := rfl
  unfold mixedMat01 mixedMat12 mixedYBE1 mixedYBE2
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.of_apply,
      he0, he1, he2, mul_one, mul_zero, add_zero, zero_add, zero_mul] at h0 h1
    exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h1, h2⟩; ext r; fin_cases r <;> dsimp <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.of_apply,
        he0, he1, he2, mul_one, mul_zero, add_zero, zero_add, zero_mul, Fin.val_zero, Fin.val_one,
        Fin.val_two]
    · linear_combination h1
    · linear_combination h2
    · ring

/-- Full $3 \times 3$ mixed-channel matrix Yang–Baxter equality implies `mixedYBE1` and
`mixedYBE2`. -/
theorem mixedYBE1_and_mixedYBE2_of_matrixYBE {Δ μᵢ μⱼ μₖ : ℂ}
    (h : mixedMat01 Δ μⱼ μₖ * mixedMat12 Δ μᵢ μₖ * mixedMat01 Δ μᵢ μⱼ =
      mixedMat12 Δ μᵢ μⱼ * mixedMat01 Δ μᵢ μₖ * mixedMat12 Δ μⱼ μₖ) :
    mixedYBE1 Δ μᵢ μⱼ μₖ ∧ mixedYBE2 Δ μᵢ μⱼ μₖ :=
  (mixedChannelVecYBE_iff Δ μᵢ μⱼ μₖ).mp (congrArg (· *ᵥ ![1, 0, 0]) h)

/-- Nonvanishing condition on all six two-body denominators appearing in `mixedYBE1` and
`mixedYBE2`. -/
def RegularMixedDenoms (Δ μᵢ μⱼ μₖ : ℂ) : Prop :=
  μᵢ * μⱼ - 2 * μᵢ + 1 ≠ 0 ∧ μⱼ * μₖ - 2 * μⱼ + 1 ≠ 0 ∧ μᵢ * μₖ - 2 * μᵢ + 1 ≠ 0 ∧
    μᵢ * μⱼ + 1 + 2 * Δ * μᵢ ≠ 0 ∧ μⱼ * μₖ + 1 + 2 * Δ * μⱼ ≠ 0 ∧ μᵢ * μₖ + 1 + 2 * Δ * μᵢ ≠ 0

/-- Unfolded characterization of `RegularMixedDenoms`. -/
theorem RegularMixedDenoms_def (Δ μᵢ μⱼ μₖ : ℂ) :
    RegularMixedDenoms Δ μᵢ μⱼ μₖ ↔
      μᵢ * μⱼ - 2 * μᵢ + 1 ≠ 0 ∧ μⱼ * μₖ - 2 * μⱼ + 1 ≠ 0 ∧ μᵢ * μₖ - 2 * μᵢ + 1 ≠ 0 ∧
        μᵢ * μⱼ + 1 + 2 * Δ * μᵢ ≠ 0 ∧ μⱼ * μₖ + 1 + 2 * Δ * μⱼ ≠ 0 ∧
        μᵢ * μₖ + 1 + 2 * Δ * μᵢ ≠ 0 := by
  rfl

private def polyMixedMat01 (u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r s : Fin 3 ↦
    match r.1, s.1 with
    | 0, 0 => -(u * v - 2 * u + 1)
    | 1, 1 => -((u - 1) * (v - 1)) | 1, 2 => -(u - v)
    | 2, 1 => -(u - v) | 2, 2 => -((u - 1) * (v - 1))
    | _, _ => 0

private def polyMixedMat12 (u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r s : Fin 3 ↦
    match r.1, s.1 with
    | 0, 0 => -((u - 1) * (v - 1)) | 0, 1 => -(u - v)
    | 1, 0 => -(u - v) | 1, 1 => -((u - 1) * (v - 1))
    | 2, 2 => -(u * v - 2 * u + 1)
    | _, _ => 0

private lemma mixedMat01_zero_eq {u v : ℂ} (huv : u * v + 1 ≠ 0) (hd : u * v - 2 * u + 1 ≠ 0) :
    mixedMat01 0 u v = (1 / (u * v - 2 * u + 1)) • polyMixedMat01 u v := by
  have hmul (x : ℂ) : (1 / (u * v - 2 * u + 1)) * x * (u * v - 2 * u + 1) = x := by
    rw [mul_comm (1 / _), mul_assoc, one_div_mul_cancel hd, mul_one]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [mixedMat01, polyMixedMat01, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      sameColorPhase_zero huv, distinctRefl, distinctTrans] <;>
    (apply mul_right_cancel₀ hd; rw [hmul]; try rw [div_mul_cancel₀ _ hd]) <;>
    ring

private lemma mixedMat12_zero_eq {u v : ℂ} (huv : u * v + 1 ≠ 0) (hd : u * v - 2 * u + 1 ≠ 0) :
    mixedMat12 0 u v = (1 / (u * v - 2 * u + 1)) • polyMixedMat12 u v := by
  have hmul (x : ℂ) : (1 / (u * v - 2 * u + 1)) * x * (u * v - 2 * u + 1) = x := by
    rw [mul_comm (1 / _), mul_assoc, one_div_mul_cancel hd, mul_one]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [mixedMat12, polyMixedMat12, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      sameColorPhase_zero huv, distinctRefl, distinctTrans] <;>
    (apply mul_right_cancel₀ hd; rw [hmul]; try rw [div_mul_cancel₀ _ hd]) <;>
    ring

/-- At the isotropic point $\Delta = 0$, the full $3 \times 3$ mixed-channel scattering matrix
satisfies the Yang–Baxter equation for all regular momenta. -/
theorem mixedMatrixYBE_zero {μᵢ μⱼ μₖ : ℂ} (hreg : RegularMixedDenoms 0 μᵢ μⱼ μₖ) :
    mixedMat01 0 μⱼ μₖ * mixedMat12 0 μᵢ μₖ * mixedMat01 0 μᵢ μⱼ =
      mixedMat12 0 μᵢ μⱼ * mixedMat01 0 μᵢ μₖ * mixedMat12 0 μⱼ μₖ := by
  rcases hreg with ⟨hd_ij, hd_jk, hd_ik, he_ij, he_jk, he_ik⟩
  simp only [mul_zero, zero_mul, add_zero] at he_ij he_jk he_ik
  rw [mixedMat01_zero_eq he_jk hd_jk, mixedMat12_zero_eq he_ik hd_ik,
    mixedMat01_zero_eq he_ij hd_ij, mixedMat12_zero_eq he_ij hd_ij,
    mixedMat01_zero_eq he_ik hd_ik, mixedMat12_zero_eq he_jk hd_jk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  · ring
  · ext r s
    fin_cases r <;> fin_cases s <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_three, polyMixedMat01, polyMixedMat12,
          Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
        ring

private lemma mul_three_div_cancel {a₁ b₁ a₂ b₂ a₃ b₃ r : ℂ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) :
    (a₁ / b₁ * (a₂ / b₂) * (a₃ / b₃)) * (b₁ * b₂ * b₃ * r) = a₁ * a₂ * a₃ * r := by
  calc (a₁ / b₁ * (a₂ / b₂) * (a₃ / b₃)) * (b₁ * b₂ * b₃ * r)
      = (a₁ / b₁ * b₁) * (a₂ / b₂ * b₂) * (a₃ / b₃ * b₃) * r := by ring
    _ = a₁ * a₂ * a₃ * r := by
        rw [div_mul_cancel₀ _ hb₁, div_mul_cancel₀ _ hb₂, div_mul_cancel₀ _ hb₃]

private lemma mixedYBE1_cleared_eq {Δ μᵢ μⱼ μₖ : ℂ} (hreg : RegularMixedDenoms Δ μᵢ μⱼ μₖ) :
    mixedYBE1 Δ μᵢ μⱼ μₖ ↔
      4 * Δ * (Δ + 1) * (μᵢ - 1) * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) * (μₖ - 1) *
        (2 * Δ * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ) = 0 := by
  rcases hreg with ⟨hd_ij, hd_jk, hd_ik, he_ij, he_jk, he_ik⟩
  unfold mixedYBE1 sameColorPhase distinctRefl distinctTrans; rw [← sub_eq_zero]
  set E_jk := μⱼ * μₖ + 1 + 2 * Δ * μⱼ
  set D_ik := μᵢ * μₖ - 2 * μᵢ + 1
  set E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
  set D_ij := μᵢ * μⱼ - 2 * μᵢ + 1
  set E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
  set D_jk := μⱼ * μₖ - 2 * μⱼ + 1
  let D := E_jk * D_ik * E_ij * D_ij * E_ik * D_jk
  have hden : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero he_jk hd_ik) he_ij) hd_ij) he_ik) hd_jk
  rw [← mul_eq_zero_iff_right hden]
  have ht1 : (-(μⱼ * μₖ + 1 + 2 * Δ * μₖ) / E_jk *
        (-((μᵢ - 1) * (μₖ - 1)) / D_ik) * (-(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ) / E_ij)) * D =
      (-(μⱼ * μₖ + 1 + 2 * Δ * μₖ) * -((μᵢ - 1) * (μₖ - 1)) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
        (D_ij * D_jk * E_ik) := by
    have hD : D = E_jk * D_ik * E_ij * (D_ij * D_jk * E_ik) := by dsimp [D]; ring
    rw [hD, mul_three_div_cancel he_jk hd_ik he_ij]
  have ht2 : (-((μᵢ - 1) * (μⱼ - 1)) / D_ij *
        (-(μᵢ * μₖ + 1 + 2 * Δ * μₖ) / E_ik) * (-((μⱼ - 1) * (μₖ - 1)) / D_jk)) * D =
      (-((μᵢ - 1) * (μⱼ - 1)) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
        (E_jk * D_ik * E_ij) := by
    have hD : D = D_ij * E_ik * D_jk * (E_jk * D_ik * E_ij) := by dsimp [D]; ring
    rw [hD, mul_three_div_cancel hd_ij he_ik hd_jk]
  have ht3 : (-(μᵢ - μⱼ) / D_ij * (-((μᵢ - 1) * (μₖ - 1)) / D_ik) * (-(μⱼ - μₖ) / D_jk)) * D =
      (-(μᵢ - μⱼ) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) * (E_jk * E_ik * E_ij) := by
    have hD : D = D_ij * D_ik * D_jk * (E_jk * E_ik * E_ij) := by dsimp [D]; ring
    rw [hD, mul_three_div_cancel hd_ij hd_ik hd_jk]
  rw [sub_mul, add_mul, ht1, ht2, ht3, ← sub_sub]
  rw [ybe1_poly_factor Δ μᵢ μⱼ μₖ]

private lemma mixedYBE2_cleared_eq {Δ μᵢ μⱼ μₖ : ℂ} (hreg : RegularMixedDenoms Δ μᵢ μⱼ μₖ) :
    mixedYBE2 Δ μᵢ μⱼ μₖ ↔
      4 * Δ * (Δ + 1) * μᵢ ^ 2 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - 1) *
        (μⱼ - μₖ) * (μₖ - 1) = 0 := by
  rcases hreg with ⟨hd_ij, hd_jk, hd_ik, he_ij, _, he_ik⟩
  unfold mixedYBE2 sameColorPhase distinctRefl distinctTrans; rw [← sub_eq_zero]
  set E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
  set E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
  set D_ij := μᵢ * μⱼ - 2 * μᵢ + 1
  set D_ik := μᵢ * μₖ - 2 * μᵢ + 1
  set D_jk := μⱼ * μₖ - 2 * μⱼ + 1
  let D := E_ij * E_ik * D_ij * D_ik * D_jk
  have hden : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero he_ij he_ik) hd_ij) hd_ik) hd_jk
  rw [← mul_eq_zero_iff_right hden]
  have ht1 : (-((μⱼ - 1) * (μₖ - 1)) / D_jk * (-(μᵢ - μₖ) / D_ik) *
        (-(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ) / E_ij)) * D =
      (-((μⱼ - 1) * (μₖ - 1)) * -(μᵢ - μₖ) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
        (D_ij * E_ik) := by
    have hD : D = D_jk * D_ik * E_ij * (D_ij * E_ik) := by dsimp [D]; ring
    rw [hD, mul_three_div_cancel hd_jk hd_ik he_ij]
  have ht2 : (-(μᵢ - μⱼ) / D_ij * (-(μᵢ * μₖ + 1 + 2 * Δ * μₖ) / E_ik) *
        (-((μⱼ - 1) * (μₖ - 1)) / D_jk)) * D =
      (-(μᵢ - μⱼ) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
        (D_ik * E_ij) := by
    have hD : D = D_ij * E_ik * D_jk * (D_ik * E_ij) := by dsimp [D]; ring
    rw [hD, mul_three_div_cancel hd_ij he_ik hd_jk]
  have ht3 : (-((μᵢ - 1) * (μⱼ - 1)) / D_ij * (-((μᵢ - 1) * (μₖ - 1)) / D_ik) *
        (-(μⱼ - μₖ) / D_jk)) * D =
      (-((μᵢ - 1) * (μⱼ - 1)) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) * (E_ij * E_ik) := by
    have hD : D = D_ij * D_ik * D_jk * (E_ij * E_ik) := by dsimp [D]; ring
    rw [hD, mul_three_div_cancel hd_ij hd_ik hd_jk]
  rw [sub_mul, add_mul, ht1, ht2, ht3, ← sub_sub]
  rw [ybe2_poly_factor Δ μᵢ μⱼ μₖ]

/-- At $\Delta = 0$, `mixedYBE1 0 μᵢ μⱼ μₖ` holds for all regular momenta. -/
theorem mixedYBE1_zero {μᵢ μⱼ μₖ : ℂ} (hreg : RegularMixedDenoms 0 μᵢ μⱼ μₖ) :
    mixedYBE1 0 μᵢ μⱼ μₖ := by
  rw [mixedYBE1_cleared_eq hreg]; ring

/-- At $\Delta = 0$, `mixedYBE2 0 μᵢ μⱼ μₖ` holds for all regular momenta. -/
theorem mixedYBE2_zero {μᵢ μⱼ μₖ : ℂ} (hreg : RegularMixedDenoms 0 μᵢ μⱼ μₖ) :
    mixedYBE2 0 μᵢ μⱼ μₖ := by
  rw [mixedYBE2_cleared_eq hreg]; ring

/-- Exact characterization of `mixedYBE2` on the regular denominator locus when $\mu_i \ne 0$. -/
theorem mixedYBE2_iff {Δ μᵢ μⱼ μₖ : ℂ} (hreg : RegularMixedDenoms Δ μᵢ μⱼ μₖ) (hμi : μᵢ ≠ 0) :
    mixedYBE2 Δ μᵢ μⱼ μₖ ↔
      Δ = 0 ∨ Δ = -1 ∨ μᵢ = μⱼ ∨ μᵢ = μₖ ∨ μⱼ = μₖ ∨ μⱼ = 1 ∨ μₖ = 1 := by
  rw [mixedYBE2_cleared_eq hreg]
  constructor
  · intro h; simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at h
    rcases h with (((((((h4 | hd0) | hd1) | h0) | hij) | hik) | hj1) | hjk) | hk1
    · norm_num at h4
    · exact Or.inl hd0
    · exact Or.inr (Or.inl (by linear_combination hd1))
    · exact absurd h0 hμi
    · exact Or.inr (Or.inr (Or.inl hij))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hik)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hj1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hjk))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk1)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> ring

/-- Exact joint characterization of `mixedYBE1 ∧ mixedYBE2` at fixed $\Delta$ on the regular
denominator locus when $\mu_i \ne 0$. -/
theorem mixedYBE1_and_mixedYBE2_iff {Δ μᵢ μⱼ μₖ : ℂ}
    (hreg : RegularMixedDenoms Δ μᵢ μⱼ μₖ) (hμi : μᵢ ≠ 0) :
    mixedYBE1 Δ μᵢ μⱼ μₖ ∧ mixedYBE2 Δ μᵢ μⱼ μₖ ↔
      Δ = 0 ∨ Δ = -1 ∨ μₖ = 1 ∨ μⱼ = μᵢ ∨ μₖ = μⱼ ∨ μₖ = μᵢ := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases (mixedYBE2_iff hreg hμi).mp h2 with hd0 | hd1 | hij | hik | hjk | hj1 | hk1
    · exact Or.inl hd0
    · exact Or.inr (Or.inl hd1)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hij.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hik.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hjk.symm))))
    · subst hj1
      have h1' := (mixedYBE1_cleared_eq hreg).mp h1
      have hfac : 2 * Δ * μᵢ * 1 + μᵢ * 1 ^ 2 + μᵢ * 1 * μₖ - 2 * μᵢ * 1 + μᵢ + 1 =
          μᵢ * μₖ + 1 + 2 * Δ * μᵢ := by ring
      rw [hfac] at h1'
      have h1'' := (mul_eq_zero.mp h1').resolve_right hreg.2.2.2.2.2
      simp only [mul_eq_zero, sub_eq_zero] at h1''
      rcases h1'' with ((((((h4 | hd0) | hd1) | hi1) | hi1') | hik) | h1k) | hk1
      · norm_num at h4
      · exact Or.inl hd0
      · exact Or.inr (Or.inl (by linear_combination hd1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi1.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi1'.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hik.symm))))
      · exact Or.inr (Or.inr (Or.inl h1k.symm))
      · exact Or.inr (Or.inr (Or.inl hk1))
    · exact Or.inr (Or.inr (Or.inl hk1))
  · rw [mixedYBE1_cleared_eq hreg, mixedYBE2_cleared_eq hreg]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> constructor <;> ring

private lemma linear_denom_root_unique {a b x y : ℂ}
    (hx : a * b + 1 + 2 * x * a = 0) (hy : a * b + 1 + 2 * y * a = 0) : x = y := by
  have ha : a ≠ 0 := fun h0 ↦ by rw [h0] at hx; norm_num at hx
  have hsub : 2 * a * (x - y) = 0 := by linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero ha))

/-- Universal regular characterization across repulsive anisotropies $\Delta \ge 0$: for
$\mu_i \ne 0$ and nonvanishing distinct-species denominators, `mixedYBE1` and `mixedYBE2` hold for
all regular $\Delta \ge 0$ if and only if $\mu_k = 1$, $\mu_j = \mu_i$, $\mu_k = \mu_j$, or
$\mu_k = \mu_i$. -/
theorem mixedYBE1_and_mixedYBE2_forall_delta_iff {μᵢ μⱼ μₖ : ℂ}
    (hμi : μᵢ ≠ 0) (hd_ij : μᵢ * μⱼ - 2 * μᵢ + 1 ≠ 0)
    (hd_jk : μⱼ * μₖ - 2 * μⱼ + 1 ≠ 0) (hd_ik : μᵢ * μₖ - 2 * μᵢ + 1 ≠ 0) :
    (∀ Δ : ℝ, 0 ≤ Δ → RegularMixedDenoms (Δ : ℂ) μᵢ μⱼ μₖ →
      mixedYBE1 (Δ : ℂ) μᵢ μⱼ μₖ ∧ mixedYBE2 (Δ : ℂ) μᵢ μⱼ μₖ) ↔
      μₖ = 1 ∨ μⱼ = μᵢ ∨ μₖ = μⱼ ∨ μₖ = μᵢ := by
  constructor
  · intro hall
    have hex : ∃ k : Fin 4, RegularMixedDenoms (((k : ℕ) + 1 : ℝ) : ℂ) μᵢ μⱼ μₖ := by
      by_contra hnone; push Not at hnone
      have hbad : ∀ k : Fin 4, ∃ r : Fin 3,
          let d : ℂ := ((k : ℕ) + 1 : ℝ)
          match r with
          | 0 => μᵢ * μⱼ + 1 + 2 * d * μᵢ = 0
          | 1 => μⱼ * μₖ + 1 + 2 * d * μⱼ = 0
          | 2 => μᵢ * μₖ + 1 + 2 * d * μᵢ = 0 := fun k ↦ by
        by_contra hall_nz; push Not at hall_nz
        exact hnone k ⟨hd_ij, hd_jk, hd_ik, hall_nz 0, hall_nz 1, hall_nz 2⟩
      choose f hf using hbad
      obtain ⟨k₁, k₂, hk12, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
      have h1 := hf k₁; have h2 := hf k₂; rw [hfeq] at h1
      have hd_eq : (((k₁ : ℕ) + 1 : ℝ) : ℂ) = (((k₂ : ℕ) + 1 : ℝ) : ℂ) := by
        obtain ⟨r, hr⟩ : ∃ r : Fin 3, f k₂ = r := ⟨f k₂, rfl⟩
        rw [hr] at h1 h2
        fin_cases r <;> dsimp only at h1 h2 <;> exact linear_denom_root_unique h1 h2
      have hnat : (k₁ : ℕ) = (k₂ : ℕ) := by
        exact_mod_cast add_right_cancel (Complex.ofReal_injective hd_eq)
      exact hk12 (Fin.ext hnat)
    obtain ⟨k, hreg⟩ := hex
    let Δ₀ : ℝ := (k : ℕ) + 1
    have hpos : (0 : ℝ) < Δ₀ := by positivity
    rcases (mixedYBE1_and_mixedYBE2_iff hreg hμi).mp (hall Δ₀ hpos.le hreg) with hd0 | hd1 | hr
    · exact absurd (Complex.ofReal_injective (by rw [Complex.ofReal_zero]; exact hd0)) hpos.ne'
    · have hr1 : Δ₀ = -1 :=
        Complex.ofReal_injective (by rw [Complex.ofReal_neg, Complex.ofReal_one]; exact hd1)
      linarith
    · exact hr
  · intro h Δ _ hreg
    exact (mixedYBE1_and_mixedYBE2_iff hreg hμi).mpr (Or.inr (Or.inr h))

end Papers.arxiv_2205_03425

end
