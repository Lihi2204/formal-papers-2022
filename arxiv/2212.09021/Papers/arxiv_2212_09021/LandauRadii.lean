module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Rohit Kumar,
   "Landau-Bloch type theorem for elliptic and $K$-quasiregular harmonic mappings",
   arXiv:2212.09021 (v2), https://arxiv.org/abs/2212.09021, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128215. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Landau--Bloch Radius Functions for Elliptic and $K$-Quasiregular Harmonic Mappings

This module defines the univalence and schlicht-disk radius functions appearing in Section 2
(Theorem 2.5, Corollary 2.6, and Theorem 2.7) of Vasudevarao Allu and Rohit Kumar,
*Landau-Bloch type theorem for elliptic and $K$-quasiregular harmonic mappings*
(`arXiv:2212.09021v2`, `main.tex`), and establishes their basic
identities, positivity, and unit-interval upper bounds.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2212_09021.ellipticLandauRadius`,
  `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius`: univalence radius
  $\rho_1(\lambda) = (1 + K\lambda + \sqrt{K'})^{-1}$ and schlicht-disk radius
  $R_1 = \rho_1 + (K\lambda + \sqrt{K'})(\rho_1 + \ln((K\lambda + \sqrt{K'})\rho_1))$ for
  $(K, K')$-elliptic harmonic mappings, together with `_def`, `_pos`, `_lt_one`, and $K'=0$
  simplification lemmas.
* `Papers.arxiv_2212_09021.quasiregularLandauRadius`,
  `Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`: $K$-quasiregular specialization
  $\rho_1(\lambda) = (1 + K\lambda)^{-1}$ and
  $R_1 = \rho_1 + K\lambda(\rho_1 + \ln(K\lambda \rho_1))$.
* `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius`,
  `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauSchlichtRadius`: Jacobian-normalized
  $K$-quasiregular radii $\rho(\lambda) = (1 + \lambda K^{3/2})^{-1}$ and
  $R(\lambda) = \rho/\sqrt{K} + K\lambda(\rho + \ln(\lambda K^{3/2}\rho))$.
* `Papers.arxiv_2212_09021.unifiedSchlichtRadius_pos`,
  `Papers.arxiv_2212_09021.rpow_three_halves_eq_mul_sqrt`: reusable positivity and exponent
  identities shared with the Landau--Bloch proofs.

## Source correspondence

Corresponds to the radius definitions and bounds in `main.tex`
(Section 2, `arXiv:2212.09021v2`):

* `\label{Rohi-Vasu-P1-Theorem-002}` (Theorem 2.5):
  `Papers.arxiv_2212_09021.ellipticLandauRadius`,
  `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius`.
* `\label{Rohi-Vasu-P1-Corollary-002}` (Corollary 2.6):
  `Papers.arxiv_2212_09021.quasiregularLandauRadius`,
  `Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`.
* `\label{Rohi-Vasu-P1-Theorem-003}` (Theorem 2.7):
  `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius`,
  `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauSchlichtRadius`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09021

open Real

/-- Univalence radius `(1 + K * lam + Real.sqrt K')⁻¹` for a `(K, K')`-elliptic harmonic
mapping on the unit disk normalized by `f 0 = 0`, unit minimum directional stretch at the origin,
and minimum directional stretch bounded above by `lam`. -/
@[expose] noncomputable def ellipticLandauRadius (K K' lam : ℝ) : ℝ :=
  1 / (1 + K * lam + Real.sqrt K')

/-- Explicit formula for `Papers.arxiv_2212_09021.ellipticLandauRadius`. -/
lemma ellipticLandauRadius_def (K K' lam : ℝ) :
    ellipticLandauRadius K K' lam = 1 / (1 + K * lam + Real.sqrt K') := rfl

/-- Schlicht-disk radius
`ρ₁ + (K * lam + Real.sqrt K') * (ρ₁ + Real.log ((K * lam + Real.sqrt K') * ρ₁))`
for `(K, K')`-elliptic harmonic mappings, where
`ρ₁ = Papers.arxiv_2212_09021.ellipticLandauRadius K K' lam`. -/
@[expose] noncomputable def ellipticLandauSchlichtRadius (K K' lam : ℝ) : ℝ :=
  let ρ₁ := ellipticLandauRadius K K' lam
  ρ₁ + (K * lam + Real.sqrt K') * (ρ₁ + Real.log ((K * lam + Real.sqrt K') * ρ₁))

/-- Explicit formula for `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius`. -/
lemma ellipticLandauSchlichtRadius_def (K K' lam : ℝ) :
    ellipticLandauSchlichtRadius K K' lam =
      let ρ₁ := ellipticLandauRadius K K' lam
      ρ₁ + (K * lam + Real.sqrt K') * (ρ₁ + Real.log ((K * lam + Real.sqrt K') * ρ₁)) := rfl

/-- Univalence radius `(1 + K * lam)⁻¹` for a `K`-quasiregular harmonic mapping on the unit disk
normalized by `f 0 = 0`, unit minimum directional stretch at the origin, and minimum directional
stretch bounded above by `lam`. -/
@[expose] noncomputable def quasiregularLandauRadius (K lam : ℝ) : ℝ :=
  1 / (1 + K * lam)

/-- Explicit formula for `Papers.arxiv_2212_09021.quasiregularLandauRadius`. -/
lemma quasiregularLandauRadius_def (K lam : ℝ) :
    quasiregularLandauRadius K lam = 1 / (1 + K * lam) := rfl

/-- Schlicht-disk radius `ρ₁ + K * lam * (ρ₁ + Real.log (K * lam * ρ₁))` for `K`-quasiregular
harmonic mappings, where `ρ₁ = Papers.arxiv_2212_09021.quasiregularLandauRadius K lam`. -/
@[expose] noncomputable def quasiregularLandauSchlichtRadius (K lam : ℝ) : ℝ :=
  let ρ₁ := quasiregularLandauRadius K lam
  ρ₁ + K * lam * (ρ₁ + Real.log (K * lam * ρ₁))

/-- Explicit formula for `Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`. -/
lemma quasiregularLandauSchlichtRadius_def (K lam : ℝ) :
    quasiregularLandauSchlichtRadius K lam =
      let ρ₁ := quasiregularLandauRadius K lam
      ρ₁ + K * lam * (ρ₁ + Real.log (K * lam * ρ₁)) := rfl

/-- Univalence radius `(1 + lam * K ^ ((3 : ℝ) / 2))⁻¹` for a `K`-quasiregular harmonic mapping
on the unit disk normalized by `f 0 = 0`, unit Jacobian at the origin, and minimum directional
stretch bounded above by `lam`. -/
@[expose] noncomputable def quasiregularJacobianOneLandauRadius (K lam : ℝ) : ℝ :=
  1 / (1 + lam * K ^ ((3 : ℝ) / 2))

/-- Explicit formula for `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius`. -/
lemma quasiregularJacobianOneLandauRadius_def (K lam : ℝ) :
    quasiregularJacobianOneLandauRadius K lam = 1 / (1 + lam * K ^ ((3 : ℝ) / 2)) := rfl

/-- Schlicht-disk radius
`ρ / Real.sqrt K + K * lam * (ρ + Real.log (lam * K ^ ((3 : ℝ) / 2) * ρ))`
for `K`-quasiregular harmonic mappings normalized by `f 0 = 0` and unit Jacobian at the origin,
where `ρ = Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius K lam`. -/
@[expose] noncomputable def quasiregularJacobianOneLandauSchlichtRadius (K lam : ℝ) : ℝ :=
  let ρ := quasiregularJacobianOneLandauRadius K lam
  ρ / Real.sqrt K + K * lam * (ρ + Real.log (lam * K ^ ((3 : ℝ) / 2) * ρ))

/-- Explicit formula for
`Papers.arxiv_2212_09021.quasiregularJacobianOneLandauSchlichtRadius`. -/
lemma quasiregularJacobianOneLandauSchlichtRadius_def (K lam : ℝ) :
    quasiregularJacobianOneLandauSchlichtRadius K lam =
      let ρ := quasiregularJacobianOneLandauRadius K lam
      ρ / Real.sqrt K + K * lam * (ρ + Real.log (lam * K ^ ((3 : ℝ) / 2) * ρ)) := rfl

/-- At `K' = 0`, `Papers.arxiv_2212_09021.ellipticLandauRadius` reduces to
`Papers.arxiv_2212_09021.quasiregularLandauRadius`. -/
@[simp]
lemma ellipticLandauRadius_zero_right (K lam : ℝ) :
    ellipticLandauRadius K 0 lam = quasiregularLandauRadius K lam := by
  simp [ellipticLandauRadius_def, quasiregularLandauRadius_def]

/-- At `K' = 0`, `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius` reduces to
`Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`. -/
@[simp]
lemma ellipticLandauSchlichtRadius_zero_right (K lam : ℝ) :
    ellipticLandauSchlichtRadius K 0 lam = quasiregularLandauSchlichtRadius K lam := by
  simp [ellipticLandauSchlichtRadius_def, quasiregularLandauSchlichtRadius_def]

/-- Unified positivity of the Landau--Bloch schlicht-disk radius
`lam₀ * ρ + M * (ρ + Real.log (1 - ρ))` at `ρ = lam₀ / (lam₀ + M)` for positive parameters
`lam₀` and `M`. -/
theorem unifiedSchlichtRadius_pos {lam₀ M : ℝ} (hlam₀ : 0 < lam₀) (hM : 0 < M) :
    0 < lam₀ * (lam₀ / (lam₀ + M)) +
      M * (lam₀ / (lam₀ + M) + Real.log (1 - lam₀ / (lam₀ + M))) := by
  set ρ : ℝ := lam₀ / (lam₀ + M)
  have hsum : 0 < lam₀ + M := add_pos hlam₀ hM
  have hρ_pos : 0 < ρ := div_pos hlam₀ hsum
  have hρ_lt : ρ < 1 := (div_lt_one hsum).mpr (lt_add_of_pos_right _ hM)
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hinv_ne : (1 - ρ)⁻¹ ≠ 1 := fun h ↦ by
    have h1 : 1 - ρ = 1 := by simpa using congrArg Inv.inv h
    linarith
  have hlog_lt : Real.log ((1 - ρ)⁻¹) < (1 - ρ)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr h1ρ_pos) hinv_ne
  rw [Real.log_inv] at hlog_lt
  have hmul_log : (1 - ρ) * (1 - (1 - ρ)⁻¹) < (1 - ρ) * Real.log (1 - ρ) :=
    mul_lt_mul_of_pos_left (by linarith) h1ρ_pos
  have hlhs : (1 - ρ) * (1 - (1 - ρ)⁻¹) = -ρ := by
    field_simp [h1ρ_pos.ne']
    ring
  have hcore_pos : 0 < ρ + (1 - ρ) * Real.log (1 - ρ) := by linarith
  have hMρ : M * ρ = lam₀ * (1 - ρ) := by
    dsimp [ρ]
    field_simp [hsum.ne']
    ring
  have hprod :
      ρ * (lam₀ * ρ + M * (ρ + Real.log (1 - ρ))) =
        lam₀ * (ρ + (1 - ρ) * Real.log (1 - ρ)) := by
    calc
      ρ * (lam₀ * ρ + M * (ρ + Real.log (1 - ρ)))
          = lam₀ * ρ ^ 2 + (M * ρ) * (ρ + Real.log (1 - ρ)) := by ring
      _ = lam₀ * ρ ^ 2 + lam₀ * (1 - ρ) * (ρ + Real.log (1 - ρ)) := by rw [hMρ]
      _ = lam₀ * (ρ + (1 - ρ) * Real.log (1 - ρ)) := by ring
  exact pos_of_mul_pos_right (hprod ▸ mul_pos hlam₀ hcore_pos) hρ_pos.le

/-- Positivity of `Papers.arxiv_2212_09021.ellipticLandauRadius` whenever `0 ≤ K'` and
`0 < K * lam + Real.sqrt K'`. -/
theorem ellipticLandauRadius_pos {K K' lam : ℝ} (hK' : 0 ≤ K')
    (hM : 0 < K * lam + Real.sqrt K') :
    0 < ellipticLandauRadius K K' lam := by
  have _ : Real.sqrt K' ^ 2 = K' := Real.sq_sqrt hK'
  rw [ellipticLandauRadius_def]
  exact div_pos zero_lt_one (by linarith)

/-- Strict upper bound `Papers.arxiv_2212_09021.ellipticLandauRadius K K' lam < 1` whenever
`0 ≤ K'` and `0 < K * lam + Real.sqrt K'`. -/
theorem ellipticLandauRadius_lt_one {K K' lam : ℝ} (hK' : 0 ≤ K')
    (hM : 0 < K * lam + Real.sqrt K') :
    ellipticLandauRadius K K' lam < 1 := by
  have _ : Real.sqrt K' ^ 2 = K' := Real.sq_sqrt hK'
  rw [ellipticLandauRadius_def, div_lt_one (by linarith)]
  linarith

/-- Positivity of `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius` when `0 ≤ K'` and
`0 < K * lam + Real.sqrt K'`. -/
theorem ellipticLandauSchlichtRadius_pos {K K' lam : ℝ} (hK' : 0 ≤ K')
    (hM : 0 < K * lam + Real.sqrt K') :
    0 < ellipticLandauSchlichtRadius K K' lam := by
  have _ : Real.sqrt K' ^ 2 = K' := Real.sq_sqrt hK'
  rw [ellipticLandauSchlichtRadius_def, ellipticLandauRadius_def]
  dsimp only
  have hden : 0 < 1 + K * lam + Real.sqrt K' := by linarith
  have h1ρ : (K * lam + Real.sqrt K') * (1 / (1 + K * lam + Real.sqrt K')) =
      1 - 1 / (1 + K * lam + Real.sqrt K') := by
    field_simp [hden.ne']
    ring
  rw [h1ρ]
  simpa only [one_mul, ← add_assoc] using unifiedSchlichtRadius_pos zero_lt_one hM

/-- Positivity of `Papers.arxiv_2212_09021.quasiregularLandauRadius` whenever
`0 < K` and `0 < lam`. -/
theorem quasiregularLandauRadius_pos {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) :
    0 < quasiregularLandauRadius K lam := by
  rw [← ellipticLandauRadius_zero_right]
  exact ellipticLandauRadius_pos le_rfl (by positivity)

/-- Strict upper bound `Papers.arxiv_2212_09021.quasiregularLandauRadius K lam < 1`. -/
theorem quasiregularLandauRadius_lt_one {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) :
    quasiregularLandauRadius K lam < 1 := by
  rw [← ellipticLandauRadius_zero_right]
  exact ellipticLandauRadius_lt_one le_rfl (by positivity)

/-- Positivity of `Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`. -/
theorem quasiregularLandauSchlichtRadius_pos {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) :
    0 < quasiregularLandauSchlichtRadius K lam := by
  rw [← ellipticLandauSchlichtRadius_zero_right]
  exact ellipticLandauSchlichtRadius_pos le_rfl (by positivity)

/-- For positive `K`, `K ^ (3 / 2) = K * Real.sqrt K`. -/
theorem rpow_three_halves_eq_mul_sqrt {K : ℝ} (hK : 0 < K) :
    K ^ ((3 : ℝ) / 2) = K * Real.sqrt K := by
  rw [show ((3 : ℝ) / 2) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hK, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- Positivity of `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius`. -/
theorem quasiregularJacobianOneLandauRadius_pos {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) :
    0 < quasiregularJacobianOneLandauRadius K lam := by
  rw [quasiregularJacobianOneLandauRadius_def]
  have hKpow : 0 < K ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hK _
  positivity

/-- Strict upper bound `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius K lam < 1`.
-/
theorem quasiregularJacobianOneLandauRadius_lt_one {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) :
    quasiregularJacobianOneLandauRadius K lam < 1 := by
  rw [quasiregularJacobianOneLandauRadius_def]
  have hX : 0 < lam * K ^ ((3 : ℝ) / 2) := mul_pos hlam (Real.rpow_pos_of_pos hK _)
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Positivity of `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauSchlichtRadius`. -/
theorem quasiregularJacobianOneLandauSchlichtRadius_pos {K lam : ℝ}
    (hK : 0 < K) (hlam : 0 < lam) :
    0 < quasiregularJacobianOneLandauSchlichtRadius K lam := by
  rw [quasiregularJacobianOneLandauSchlichtRadius_def, quasiregularJacobianOneLandauRadius_def]
  dsimp only
  have hsqK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hK32 : K ^ ((3 : ℝ) / 2) = K * Real.sqrt K := rpow_three_halves_eq_mul_sqrt hK
  have hden : 0 < 1 + lam * K ^ ((3 : ℝ) / 2) := by
    have : 0 < K ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hK _
    positivity
  have hρ_eq : (1 / Real.sqrt K) / (1 / Real.sqrt K + K * lam) =
      1 / (1 + lam * K ^ ((3 : ℝ) / 2)) := by
    rw [hK32]
    field_simp [hsqK.ne']
  have harg_eq : lam * K ^ ((3 : ℝ) / 2) * (1 / (1 + lam * K ^ ((3 : ℝ) / 2))) =
      1 - 1 / (1 + lam * K ^ ((3 : ℝ) / 2)) := by
    field_simp [hden.ne']
    ring
  have hpos := unifiedSchlichtRadius_pos (div_pos one_pos hsqK) (mul_pos hK hlam)
  rw [hρ_eq] at hpos
  have hrew :
      (1 / Real.sqrt K) * (1 / (1 + lam * K ^ ((3 : ℝ) / 2))) +
          K * lam * (1 / (1 + lam * K ^ ((3 : ℝ) / 2)) +
            Real.log (1 - 1 / (1 + lam * K ^ ((3 : ℝ) / 2)))) =
        (1 / (1 + lam * K ^ ((3 : ℝ) / 2))) / Real.sqrt K +
          K * lam * (1 / (1 + lam * K ^ ((3 : ℝ) / 2)) +
            Real.log (1 - 1 / (1 + lam * K ^ ((3 : ℝ) / 2)))) := by
    ring
  rwa [harg_eq, ← hrew]

end Papers.arxiv_2212_09021
