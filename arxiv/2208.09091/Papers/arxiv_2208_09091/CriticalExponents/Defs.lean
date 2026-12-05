module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import PaperLib.Algebra.ContinuedFractions.Pressure

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Potentials, Continuant Stage Sums, and Critical Exponent Definitions

Thermodynamic potentials, continuant stage partition sums, and critical dimensional exponents for
`arXiv:2208.09091v1` (Sections 1, 2.3, and 3):

1. **Thermodynamic potentials and continuant stage sums**: `singlePotential` ($\psi_1$),
   `prodPotential`, and `mixedPotential` ($\psi_2$), their identification with
   `gaussGeomPotential`, cylinder-variation bounds, `ℝ≥0∞`-valued stage sums `singleStageSum`
   ($f_n^{(1)}$), `prodStageSum`, and `mixedStageSum` ($f_n^{(2)}$), exact bridges to
   `gaussContinuantSum`, submultiplicativity, and Khintchine supermultiplicativity.
2. **Stage, subsystem, full-system, and truncated critical exponents**: `singleStageExp`
   ($s_{n, B}(\mathcal{A})$), `mixedStageExp` ($g_{n, B_1, B_2}(\mathcal{A})$), `singleSubExp`
   ($s_B(\mathcal{A})$), `mixedSubExp` ($g_{B_1, B_2}(\mathcal{A})$), `singleCritExp` ($s_B$),
   `prodCritExp` ($s_0(B)$), `mixedCritExp` ($g_{B_1, B_2}$), and truncated shorthands on
   $\{1, \dots, M\}$, together with `BddBelow` and `Nonempty` of their defining sets, exact
   finite-alphabet root equations, and comparison equivalences for $(B_1, B_2) = (A_1 A_2, A_1)$.

## Main declarations

- Potentials and cylinder variation: `singlePotential`, `prodPotential`,
  `mixedPotential`, `gaussCylinderVar_singlePotential_one_lt_top`,
  `tendsto_gaussCylinderVar_singlePotential`,
  `gaussCylinderVar_prodPotential_one_lt_top`,
  `tendsto_gaussCylinderVar_prodPotential`,
  `gaussCylinderVar_mixedPotential_one_lt_top`,
  `tendsto_gaussCylinderVar_mixedPotential`.
- Stage sums: `singleStageSum`, `prodStageSum`,
  `mixedStageSum`, `singleStageSum_eq_gaussContinuantSum`,
  `prodStageSum_eq_gaussContinuantSum`,
  `mixedStageSum_eq_gaussContinuantSum`, `singleStageSum_add_le`,
  `prodStageSum_add_le`, `mixedStageSum_add_le`,
  `le_singleStageSum_add`, `le_prodStageSum_add`,
  `le_mixedStageSum_add`.
- Critical exponents and finite-alphabet roots: `singleStageExp`,
  `mixedStageExp`, `singleSubExp`, `mixedSubExp`,
  `singleCritExp`, `prodCritExp`, `mixedCritExp`,
  `singleTruncStageExp`, `singleTruncExp`,
  `mixedTruncStageExp`, `mixedTruncExp`,
  `singleStageSum_singleTruncStageExp_eq_one`,
  `mixedStageSum_mixedTruncStageExp_eq_one`, `mixedStageSum_mul_self_eq`,
  `mixedStageSum_at_singleTruncStageExp`,
  `singleTruncStageExp_le_mixedTruncStageExp_iff`,
  `mixedTruncStageExp_le_singleTruncStageExp_iff`,
  `le_rpow_mixedTruncStageExp_of_le`.

## Source correspondence

- `arXiv:2208.09091v1`, `\label{WaWu}`, `\label{HWXthm}`, `\label{general}`, Section 2.3
  (lines 943–1010), and Section 3 (lines 1110–1117).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Potentials, Continuant Stage Sums, and Multiplicativity Bounds -/

section PotentialsAndStageSums

/-- Single-quotient geometric potential $\psi_1(x) = -s (\log B + \log |T'(x)|)$. -/
noncomputable def singlePotential (B s x : ℝ) : ℝ :=
  -s * (Real.log B + Real.log |deriv gaussMap x|)
theorem singlePotential_def (B s x : ℝ) :
    singlePotential B s x = -s * (Real.log B + Real.log |deriv gaussMap x|) := rfl
@[simp, grind =] theorem singlePotential_zero (B x : ℝ) : singlePotential B 0 x = 0 := by
  simp [singlePotential_def]

/-- Consecutive-product geometric potential $-s^2 \log B - s \log |T'(x)|$. -/
noncomputable def prodPotential (B s x : ℝ) : ℝ :=
  -s ^ 2 * Real.log B - s * Real.log |deriv gaussMap x|
theorem prodPotential_def (B s x : ℝ) :
    prodPotential B s x = -s ^ 2 * Real.log B - s * Real.log |deriv gaussMap x| := rfl
@[simp, grind =] theorem prodPotential_zero (B x : ℝ) : prodPotential B 0 x = 0 := by
  simp [prodPotential_def]

/-- Mixed two-parameter potential $\psi_2(x) = -s \log |T'(x)| - s \log B_1 + (1 - s) \log B_2$. -/
noncomputable def mixedPotential (B₁ B₂ s x : ℝ) : ℝ :=
  -s * Real.log |deriv gaussMap x| - s * Real.log B₁ + (1 - s) * Real.log B₂
theorem mixedPotential_def (B₁ B₂ s x : ℝ) :
    mixedPotential B₁ B₂ s x =
      -s * Real.log |deriv gaussMap x| - s * Real.log B₁ + (1 - s) * Real.log B₂ := rfl
@[simp, grind =] theorem mixedPotential_one (B₁ B₂ x : ℝ) :
    mixedPotential B₁ B₂ 1 x = singlePotential B₁ 1 x := by
  rw [mixedPotential_def, singlePotential_def]; ring

/-- Identification `singlePotential B s = gaussGeomPotential s (-s * Real.log B)`. -/
theorem singlePotential_eq_gaussGeomPotential (B s : ℝ) :
    singlePotential B s = gaussGeomPotential s (-s * Real.log B) := by
  ext x; rw [singlePotential_def, gaussGeomPotential_def]; ring

/-- Identification `prodPotential B s = gaussGeomPotential s (-s ^ 2 * Real.log B)`. -/
theorem prodPotential_eq_gaussGeomPotential (B s : ℝ) :
    prodPotential B s = gaussGeomPotential s (-s ^ 2 * Real.log B) := by
  ext x; rw [prodPotential_def, gaussGeomPotential_def]; ring

/-- Identification
`mixedPotential B₁ B₂ s = gaussGeomPotential s (-s * Real.log B₁ + (1 - s) * Real.log B₂)`. -/
theorem mixedPotential_eq_gaussGeomPotential (B₁ B₂ s : ℝ) :
    mixedPotential B₁ B₂ s =
      gaussGeomPotential s (-s * Real.log B₁ + (1 - s) * Real.log B₂) := by
  ext x; rw [mixedPotential_def, gaussGeomPotential_def]; ring

/-- For `0 < B`, `prodPotential B s = singlePotential (B ^ s) s`. -/
theorem prodPotential_eq_singlePotential_rpow {B : ℝ} (hB : 0 < B) (s : ℝ) :
    prodPotential B s = singlePotential (B ^ s) s := by
  ext x; rw [prodPotential_def, singlePotential_def, Real.log_rpow hB]; ring

/-- Level-`1` cylinder variation of `singlePotential B s` is finite. -/
theorem gaussCylinderVar_singlePotential_one_lt_top (B s : ℝ) :
    gaussCylinderVar (singlePotential B s) 1 < ⊤ := by
  rw [singlePotential_eq_gaussGeomPotential]
  exact gaussCylinderVar_gaussGeomPotential_one_lt_top s (-s * Real.log B)

/-- Cylinder variation of `singlePotential B s` converges to `0` as `n → ∞`. -/
theorem tendsto_gaussCylinderVar_singlePotential (B s : ℝ) :
    Tendsto (gaussCylinderVar (singlePotential B s)) atTop (𝓝 0) := by
  rw [singlePotential_eq_gaussGeomPotential]
  exact tendsto_gaussCylinderVar_gaussGeomPotential s (-s * Real.log B)

/-- Level-`1` cylinder variation of `prodPotential B s` is finite. -/
theorem gaussCylinderVar_prodPotential_one_lt_top (B s : ℝ) :
    gaussCylinderVar (prodPotential B s) 1 < ⊤ := by
  rw [prodPotential_eq_gaussGeomPotential]
  exact gaussCylinderVar_gaussGeomPotential_one_lt_top s (-s ^ 2 * Real.log B)

/-- Cylinder variation of `prodPotential B s` converges to `0` as `n → ∞`. -/
theorem tendsto_gaussCylinderVar_prodPotential (B s : ℝ) :
    Tendsto (gaussCylinderVar (prodPotential B s)) atTop (𝓝 0) := by
  rw [prodPotential_eq_gaussGeomPotential]
  exact tendsto_gaussCylinderVar_gaussGeomPotential s (-s ^ 2 * Real.log B)

/-- Level-`1` cylinder variation of `mixedPotential B₁ B₂ s` is finite. -/
theorem gaussCylinderVar_mixedPotential_one_lt_top (B₁ B₂ s : ℝ) :
    gaussCylinderVar (mixedPotential B₁ B₂ s) 1 < ⊤ := by
  rw [mixedPotential_eq_gaussGeomPotential]
  exact gaussCylinderVar_gaussGeomPotential_one_lt_top s (-s * Real.log B₁ + (1 - s) * Real.log B₂)

/-- Cylinder variation of `mixedPotential B₁ B₂ s` converges to `0` as `n → ∞`. -/
theorem tendsto_gaussCylinderVar_mixedPotential (B₁ B₂ s : ℝ) :
    Tendsto (gaussCylinderVar (mixedPotential B₁ B₂ s)) atTop (𝓝 0) := by
  rw [mixedPotential_eq_gaussGeomPotential]
  exact tendsto_gaussCylinderVar_gaussGeomPotential s (-s * Real.log B₁ + (1 - s) * Real.log B₂)

/-- Stage partition sum $f_n^{(1)}(s) = \sum_{w \in A^n} (B^n q_n(w)^2)^{-s}$ in `ℝ≥0∞`. -/
noncomputable def singleStageSum (A : Set ℕ) (B : ℝ) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
    ENNReal.ofReal (((B ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s)))
theorem singleStageSum_def (A : Set ℕ) (B : ℝ) (n : ℕ) (s : ℝ) :
    singleStageSum A B n s =
      ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
        ENNReal.ofReal (((B ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s))) := rfl

/-- Consecutive-product stage partition sum $\sum_{w \in A^n} (B^{s n} q_n(w)^2)^{-s}$ in
`ℝ≥0∞`. -/
noncomputable def prodStageSum (A : Set ℕ) (B : ℝ) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
    ENNReal.ofReal (((B ^ (s * (n : ℝ)) * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s)))
theorem prodStageSum_def (A : Set ℕ) (B : ℝ) (n : ℕ) (s : ℝ) :
    prodStageSum A B n s =
      ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
        ENNReal.ofReal
          (((B ^ (s * (n : ℝ)) * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s))) := rfl

/-- Mixed stage partition sum
$f_n^{(2)}(s) = \sum_{w \in A^n} (B_1^n q_n(w)^2)^{-s} B_2^{(1 - s) n}$ in `ℝ≥0∞`. -/
noncomputable def mixedStageSum (A : Set ℕ) (B₁ B₂ : ℝ) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
    ENNReal.ofReal
      (((B₁ ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s)) * B₂ ^ ((1 - s) * (n : ℝ)))
theorem mixedStageSum_def (A : Set ℕ) (B₁ B₂ : ℝ) (n : ℕ) (s : ℝ) :
    mixedStageSum A B₁ B₂ n s =
      ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
        ENNReal.ofReal
          (((B₁ ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s)) *
            B₂ ^ ((1 - s) * (n : ℝ))) := rfl

private def stageWordZeroEquiv (A : Set ℕ) : {u : Fin 0 → ℕ // ∀ i, u i ∈ A} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

private def stageWordOneEquiv (A : Set ℕ) : {u : Fin 1 → ℕ // ∀ i, u i ∈ A} ≃ A where
  toFun w := ⟨w.1 0, w.2 0⟩
  invFun a := ⟨fun _ ↦ a.1, fun _ ↦ a.2⟩
  left_inv w := Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0])
  right_inv _ := rfl

private def stageWordAddEquiv (A : Set ℕ) (n k : ℕ) :
    {u : Fin n → ℕ // ∀ i, u i ∈ A} × {v : Fin k → ℕ // ∀ j, v j ∈ A} ≃
      {w : Fin (n + k) → ℕ // ∀ i, w i ∈ A} where
  toFun p := ⟨Fin.append p.1.1 p.2.1, fun i ↦ by
    rcases lt_or_ge i.1 n with hlt | hge
    · rw [show i = Fin.castAdd k ⟨i.1, hlt⟩ from Fin.ext rfl, Fin.append_left]; exact p.1.2 _
    · rw [show i = Fin.natAdd n ⟨i.1 - n, by omega⟩ by ext; simp; omega, Fin.append_right]
      exact p.2.2 _⟩
  invFun w := (⟨fun i ↦ w.1 (Fin.castAdd k i), fun _ ↦ w.2 _⟩,
    ⟨fun j ↦ w.1 (Fin.natAdd n j), fun _ ↦ w.2 _⟩)
  left_inv p := by
    ext i <;> [exact Fin.append_left p.1.1 p.2.1 i; exact Fin.append_right p.1.1 p.2.1 i]
  right_inv w := by
    ext i; dsimp only
    rcases lt_or_ge i.1 n with hlt | hge
    · rw [show i = Fin.castAdd k ⟨i.1, hlt⟩ from Fin.ext rfl, Fin.append_left]
    · rw [show i = Fin.natAdd n ⟨i.1 - n, by omega⟩ by ext; simp; omega, Fin.append_right]

private lemma ennreal_tsum_prod_mul {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  rw [← ENNReal.tsum_mul_right]; simp_rw [← ENNReal.tsum_mul_left]; exact tsum_prod.symm

@[simp, grind =] theorem singleStageSum_zero (A : Set ℕ) (B s : ℝ) :
    singleStageSum A B 0 s = 1 := by
  rw [singleStageSum_def, ← (stageWordZeroEquiv A).symm.tsum_eq]; simp

@[simp, grind =] theorem prodStageSum_zero (A : Set ℕ) (B s : ℝ) :
    prodStageSum A B 0 s = 1 := by
  rw [prodStageSum_def, ← (stageWordZeroEquiv A).symm.tsum_eq]; simp

@[simp, grind =] theorem mixedStageSum_zero (A : Set ℕ) (B₁ B₂ s : ℝ) :
    mixedStageSum A B₁ B₂ 0 s = 1 := by
  rw [mixedStageSum_def, ← (stageWordZeroEquiv A).symm.tsum_eq]; simp

/-- Factorization `singleStageSum A B n s = ENNReal.ofReal (B ^ (-s * n)) * singleStageSum A 1 n s`
for `0 < B`. -/
theorem singleStageSum_eq_mul_one (A : Set ℕ) {B : ℝ} (hB : 0 < B) (n : ℕ) (s : ℝ) :
    singleStageSum A B n s =
      ENNReal.ofReal (B ^ (-s * (n : ℝ))) * singleStageSum A 1 n s := by
  rw [singleStageSum_def, singleStageSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  rw [one_pow, one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)]
  congr 1
  rw [Real.mul_rpow (pow_nonneg hB.le n) (sq_nonneg _), ← Real.rpow_natCast B n,
    ← Real.rpow_mul hB.le, mul_comm (n : ℝ) (-s)]

/-- Identification `prodStageSum A B n s = singleStageSum A (B ^ s) n s` for `0 < B`. -/
theorem prodStageSum_eq_singleStageSum_rpow (A : Set ℕ) {B : ℝ} (hB : 0 < B) (n : ℕ) (s : ℝ) :
    prodStageSum A B n s = singleStageSum A (B ^ s) n s := by
  rw [prodStageSum_def, singleStageSum_def]
  refine tsum_congr fun w ↦ ?_
  rw [← Real.rpow_natCast (B ^ s) n, ← Real.rpow_mul hB.le]

/-- Factorization
`prodStageSum A B n s = ENNReal.ofReal (B ^ (-s ^ 2 * n)) * singleStageSum A 1 n s` for `0 < B`. -/
theorem prodStageSum_eq_mul_one (A : Set ℕ) {B : ℝ} (hB : 0 < B) (n : ℕ) (s : ℝ) :
    prodStageSum A B n s =
      ENNReal.ofReal (B ^ (-s ^ 2 * (n : ℝ))) * singleStageSum A 1 n s := by
  rw [prodStageSum_eq_singleStageSum_rpow A hB,
    singleStageSum_eq_mul_one A (Real.rpow_pos_of_pos hB s), ← Real.rpow_mul hB.le]
  ring_nf

/-- Factorization of `mixedStageSum` through `singleStageSum A B₁ n s` for `0 < B₂`. -/
theorem mixedStageSum_eq_mul_singleStageSum (A : Set ℕ) (B₁ : ℝ) {B₂ : ℝ} (hB₂ : 0 < B₂)
    (n : ℕ) (s : ℝ) :
    mixedStageSum A B₁ B₂ n s =
      ENNReal.ofReal (B₂ ^ ((1 - s) * (n : ℝ))) * singleStageSum A B₁ n s := by
  rw [mixedStageSum_def, singleStageSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hB₂.le _)]

/-- Factorization of `mixedStageSum` through `singleStageSum A 1 n s` for `0 < B₁`, `0 < B₂`. -/
theorem mixedStageSum_eq_mul_one (A : Set ℕ) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (n : ℕ) (s : ℝ) :
    mixedStageSum A B₁ B₂ n s =
      ENNReal.ofReal (B₁ ^ (-s * (n : ℝ)) * B₂ ^ ((1 - s) * (n : ℝ))) * singleStageSum A 1 n s := by
  rw [mixedStageSum_eq_mul_singleStageSum A B₁ hB₂, singleStageSum_eq_mul_one A hB₁, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hB₂.le _), mul_comm (B₂ ^ _)]

/-- Exact bridge `singleStageSum A B n s = gaussContinuantSum A s (-s * Real.log B) n` for
`0 < B`. -/
theorem singleStageSum_eq_gaussContinuantSum (A : Set ℕ) {B : ℝ} (hB : 0 < B) (n : ℕ) (s : ℝ) :
    singleStageSum A B n s = gaussContinuantSum A s (-s * Real.log B) n := by
  rw [singleStageSum_def, gaussContinuantSum_def]
  refine tsum_congr fun w ↦ ?_
  congr 1
  rw [Real.mul_rpow (pow_nonneg hB.le n) (sq_nonneg _), ← Real.rpow_natCast B n,
    ← Real.rpow_mul hB.le, Real.rpow_def_of_pos hB]
  ring_nf

/-- Exact bridge `prodStageSum A B n s = gaussContinuantSum A s (-s ^ 2 * Real.log B) n` for
`0 < B`. -/
theorem prodStageSum_eq_gaussContinuantSum (A : Set ℕ) {B : ℝ} (hB : 0 < B) (n : ℕ) (s : ℝ) :
    prodStageSum A B n s = gaussContinuantSum A s (-s ^ 2 * Real.log B) n := by
  rw [prodStageSum_eq_singleStageSum_rpow A hB,
    singleStageSum_eq_gaussContinuantSum A (Real.rpow_pos_of_pos hB s), Real.log_rpow hB]
  ring_nf

/-- Exact bridge
`mixedStageSum A B₁ B₂ n s = gaussContinuantSum A s (-s * Real.log B₁ + (1 - s) * Real.log B₂) n`
for `0 < B₁` and `0 < B₂`. -/
theorem mixedStageSum_eq_gaussContinuantSum (A : Set ℕ) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (n : ℕ) (s : ℝ) :
    mixedStageSum A B₁ B₂ n s =
      gaussContinuantSum A s (-s * Real.log B₁ + (1 - s) * Real.log B₂) n := by
  rw [mixedStageSum_def, gaussContinuantSum_def]
  refine tsum_congr fun w ↦ ?_
  congr 1
  rw [Real.mul_rpow (pow_nonneg hB₁.le n) (sq_nonneg _), ← Real.rpow_natCast B₁ n,
    ← Real.rpow_mul hB₁.le, Real.rpow_def_of_pos hB₁, Real.rpow_def_of_pos hB₂]
  have hexp : (n : ℝ) * (-s * Real.log B₁ + (1 - s) * Real.log B₂) =
      Real.log B₁ * ((n : ℝ) * -s) + Real.log B₂ * ((1 - s) * (n : ℝ)) := by ring
  rw [hexp, Real.exp_add]; ring

/-- Normalized logarithmic limit of `singleStageSum` equals
`gaussSubsystemPressure A (singlePotential B s)` (`0 < B`, `0 ≤ s`). -/
theorem tendsto_singleStageSum_gaussSubsystemPressure {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k})
    (hne : A.Nonempty) {B : ℝ} (hB : 0 < B) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦ gaussPressureRatio (singleStageSum A B n s) n)
      atTop (𝓝 (gaussSubsystemPressure A (singlePotential B s))) := by
  simp_rw [singleStageSum_eq_gaussContinuantSum A hB, singlePotential_eq_gaussGeomPotential]
  exact tendsto_gaussContinuantSum hA hne hs (-s * Real.log B)

/-- Normalized logarithmic limit of `prodStageSum` equals
`gaussSubsystemPressure A (prodPotential B s)` (`0 < B`, `0 ≤ s`). -/
theorem tendsto_prodStageSum_gaussSubsystemPressure {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k})
    (hne : A.Nonempty) {B : ℝ} (hB : 0 < B) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦ gaussPressureRatio (prodStageSum A B n s) n)
      atTop (𝓝 (gaussSubsystemPressure A (prodPotential B s))) := by
  simp_rw [prodStageSum_eq_gaussContinuantSum A hB, prodPotential_eq_gaussGeomPotential]
  exact tendsto_gaussContinuantSum hA hne hs (-s ^ 2 * Real.log B)

/-- Normalized logarithmic limit of `mixedStageSum` equals
`gaussSubsystemPressure A (mixedPotential B₁ B₂ s)` (`0 < B₁`, `0 < B₂`, `0 ≤ s`). -/
theorem tendsto_mixedStageSum_gaussSubsystemPressure {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k})
    (hne : A.Nonempty) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦ gaussPressureRatio (mixedStageSum A B₁ B₂ n s) n)
      atTop (𝓝 (gaussSubsystemPressure A (mixedPotential B₁ B₂ s))) := by
  simp_rw [mixedStageSum_eq_gaussContinuantSum A hB₁ hB₂, mixedPotential_eq_gaussGeomPotential]
  exact tendsto_gaussContinuantSum hA hne hs (-s * Real.log B₁ + (1 - s) * Real.log B₂)

private lemma cfDenSeq_gaussWordSeq_append_bounds {n k : ℕ} (u : Fin n → ℕ) (v : Fin k → ℕ) :
    cfDenSeq (gaussWordSeq u) n * cfDenSeq (gaussWordSeq v) k ≤
      cfDenSeq (gaussWordSeq (Fin.append u v)) (n + k) := by
  have h1 : cfDenSeq (gaussWordSeq (Fin.append u v)) n = cfDenSeq (gaussWordSeq u) n :=
    cfDenSeq_congr fun j hj1 hjn ↦ by
      rw [gaussWordSeq_of_mem _ hj1 (by omega), gaussWordSeq_of_mem u hj1 hjn]
      exact Fin.append_left u v ⟨j - 1, by omega⟩
  have h2 : cfDenSeq (fun i ↦ gaussWordSeq (Fin.append u v) (n + i)) k =
      cfDenSeq (gaussWordSeq v) k :=
    cfDenSeq_congr fun j hj1 hjk ↦ by
      rw [gaussWordSeq_of_mem _ (by omega) (by omega), gaussWordSeq_of_mem v hj1 hjk]
      have hidx : (⟨n + j - 1, by omega⟩ : Fin (n + k)) = Fin.natAdd n ⟨j - 1, by omega⟩ := by
        ext; simp; omega
      rw [hidx, Fin.append_right]
  simpa only [h1, h2] using cfDenSeq_mul_le (gaussWordSeq (Fin.append u v)) n k

private lemma cfDenSeq_gaussWordSeq_append_le_two_mul {n k : ℕ} {u : Fin n → ℕ} {v : Fin k → ℕ}
    (hu : ∀ i, 1 ≤ u i) (hv : ∀ j, 1 ≤ v j) :
    cfDenSeq (gaussWordSeq (Fin.append u v)) (n + k) ≤
      2 * (cfDenSeq (gaussWordSeq u) n * cfDenSeq (gaussWordSeq v) k) := by
  have huv : ∀ i : Fin (n + k), 1 ≤ Fin.append u v i := fun i ↦ by
    rcases lt_or_ge i.1 n with hlt | hge
    · rw [show i = Fin.castAdd k ⟨i.1, hlt⟩ from Fin.ext rfl, Fin.append_left]; exact hu _
    · rw [show i = Fin.natAdd n ⟨i.1 - n, by omega⟩ by ext; simp; omega, Fin.append_right]
      exact hv _
  have h1 : cfDenSeq (gaussWordSeq (Fin.append u v)) n = cfDenSeq (gaussWordSeq u) n :=
    cfDenSeq_congr fun j hj1 hjn ↦ by
      rw [gaussWordSeq_of_mem _ hj1 (by omega), gaussWordSeq_of_mem u hj1 hjn]
      exact Fin.append_left u v ⟨j - 1, by omega⟩
  have h2 : cfDenSeq (fun i ↦ gaussWordSeq (Fin.append u v) (n + i)) k =
      cfDenSeq (gaussWordSeq v) k :=
    cfDenSeq_congr fun j hj1 hjk ↦ by
      rw [gaussWordSeq_of_mem _ (by omega) (by omega), gaussWordSeq_of_mem v hj1 hjk]
      have hidx : (⟨n + j - 1, by omega⟩ : Fin (n + k)) = Fin.natAdd n ⟨j - 1, by omega⟩ := by
        ext; simp; omega
      rw [hidx, Fin.append_right]
  simpa only [h1, h2] using cfDenSeq_add_le_two_mul (m := n) (n := k)
    (fun j _ _ ↦ one_le_gaussWordSeq huv j)

/-- Submultiplicativity of `singleStageSum`:
`singleStageSum A B (n + k) s ≤ singleStageSum A B n s * singleStageSum A B k s`
for `A ⊆ {m | 1 ≤ m}`, `0 < B`, and `0 ≤ s`. -/
theorem singleStageSum_add_le {A : Set ℕ} (hA : A ⊆ {m : ℕ | 1 ≤ m}) {B : ℝ} (hB : 0 < B)
    (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    singleStageSum A B (n + k) s ≤ singleStageSum A B n s * singleStageSum A B k s := by
  rw [singleStageSum_eq_mul_one A hB (n + k) s, singleStageSum_eq_mul_one A hB n s,
    singleStageSum_eq_mul_one A hB k s]
  have hB_add : ENNReal.ofReal (B ^ (-s * ((n + k : ℕ) : ℝ))) =
      ENNReal.ofReal (B ^ (-s * (n : ℝ))) * ENNReal.ofReal (B ^ (-s * (k : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _), ← Real.rpow_add hB]; push_cast; ring_nf
  rw [hB_add, mul_mul_mul_comm]
  refine mul_le_mul_right ?_ _
  rw [singleStageSum_def A 1 n s, singleStageSum_def A 1 k s, ennreal_tsum_prod_mul,
    singleStageSum_def A 1 (n + k) s, ← (stageWordAddEquiv A n k).tsum_eq]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  dsimp only [stageWordAddEquiv, Equiv.coe_fn_mk]
  simp only [one_pow, one_mul]
  have hqu : (0 : ℝ) < cfDenSeq (gaussWordSeq u.1) n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq (fun i ↦ hA (u.2 i)) j)
  have hqv : (0 : ℝ) < cfDenSeq (gaussWordSeq v.1) k :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq (fun i ↦ hA (v.2 i)) j)
  have hmul : (cfDenSeq (gaussWordSeq u.1) n : ℝ) * cfDenSeq (gaussWordSeq v.1) k ≤
      cfDenSeq (gaussWordSeq (Fin.append u.1 v.1)) (n + k) := by
    exact_mod_cast cfDenSeq_gaussWordSeq_append_bounds u.1 v.1
  have hsq : (cfDenSeq (gaussWordSeq u.1) n : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq v.1) k : ℝ) ^ 2 ≤
      (cfDenSeq (gaussWordSeq (Fin.append u.1 v.1)) (n + k) : ℝ) ^ 2 := by
    calc (cfDenSeq (gaussWordSeq u.1) n : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq v.1) k : ℝ) ^ 2
        = ((cfDenSeq (gaussWordSeq u.1) n : ℝ) * cfDenSeq (gaussWordSeq v.1) k) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_pos hqu hqv).le hmul 2
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _),
    ← Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal <| by
    rw [Real.rpow_neg ((mul_pos (sq_pos_of_pos hqu) (sq_pos_of_pos hqv)).trans_le hsq).le,
      Real.rpow_neg (mul_pos (sq_pos_of_pos hqu) (sq_pos_of_pos hqv)).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hqu) (sq_pos_of_pos hqv)) s)
      (Real.rpow_le_rpow (mul_pos (sq_pos_of_pos hqu) (sq_pos_of_pos hqv)).le hsq hs)

/-- Submultiplicativity of `prodStageSum`:
`prodStageSum A B (n + k) s ≤ prodStageSum A B n s * prodStageSum A B k s`
for `A ⊆ {m | 1 ≤ m}`, `0 < B`, and `0 ≤ s`. -/
theorem prodStageSum_add_le {A : Set ℕ} (hA : A ⊆ {m : ℕ | 1 ≤ m}) {B : ℝ} (hB : 0 < B)
    (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    prodStageSum A B (n + k) s ≤ prodStageSum A B n s * prodStageSum A B k s := by
  simp_rw [prodStageSum_eq_singleStageSum_rpow A hB]
  exact singleStageSum_add_le hA (Real.rpow_pos_of_pos hB s) n k hs

/-- Submultiplicativity of `mixedStageSum`:
`mixedStageSum A B₁ B₂ (n + k) s ≤ mixedStageSum A B₁ B₂ n s * mixedStageSum A B₁ B₂ k s`
for `A ⊆ {m | 1 ≤ m}`, `0 < B₁`, `0 < B₂`, and `0 ≤ s`. -/
theorem mixedStageSum_add_le {A : Set ℕ} (hA : A ⊆ {m : ℕ | 1 ≤ m}) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    mixedStageSum A B₁ B₂ (n + k) s ≤ mixedStageSum A B₁ B₂ n s * mixedStageSum A B₁ B₂ k s := by
  simp_rw [mixedStageSum_eq_mul_singleStageSum A B₁ hB₂]
  have hB₂_add : ENNReal.ofReal (B₂ ^ ((1 - s) * ((n + k : ℕ) : ℝ))) =
      ENNReal.ofReal (B₂ ^ ((1 - s) * (n : ℝ))) * ENNReal.ofReal (B₂ ^ ((1 - s) * (k : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB₂.le _), ← Real.rpow_add hB₂]; push_cast; ring_nf
  rw [hB₂_add, mul_mul_mul_comm]
  exact mul_le_mul_right (singleStageSum_add_le hA hB₁ n k hs) _

/-- Khintchine supermultiplicativity of `singleStageSum`:
`4 ^ (-s) * singleStageSum A B n s * singleStageSum A B k s ≤ singleStageSum A B (n + k) s`
for `A ⊆ {m | 1 ≤ m}`, `0 < B`, and `0 ≤ s`. -/
theorem le_singleStageSum_add {A : Set ℕ} (hA : A ⊆ {m : ℕ | 1 ≤ m}) {B : ℝ} (hB : 0 < B)
    (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal ((4 : ℝ) ^ (-s)) * singleStageSum A B n s * singleStageSum A B k s ≤
      singleStageSum A B (n + k) s := by
  rw [singleStageSum_eq_mul_one A hB (n + k) s, singleStageSum_eq_mul_one A hB n s,
    singleStageSum_eq_mul_one A hB k s]
  have hB_add : ENNReal.ofReal (B ^ (-s * ((n + k : ℕ) : ℝ))) =
      ENNReal.ofReal (B ^ (-s * (n : ℝ))) * ENNReal.ofReal (B ^ (-s * (k : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _), ← Real.rpow_add hB]; push_cast; ring_nf
  have hrew : ENNReal.ofReal ((4 : ℝ) ^ (-s)) *
      (ENNReal.ofReal (B ^ (-s * (n : ℝ))) * singleStageSum A 1 n s) *
      (ENNReal.ofReal (B ^ (-s * (k : ℝ))) * singleStageSum A 1 k s) =
      (ENNReal.ofReal (B ^ (-s * (n : ℝ))) * ENNReal.ofReal (B ^ (-s * (k : ℝ)))) *
        (ENNReal.ofReal ((4 : ℝ) ^ (-s)) *
          (singleStageSum A 1 n s * singleStageSum A 1 k s)) := by ring
  rw [hrew, ← hB_add]
  refine mul_le_mul_right ?_ _
  rw [singleStageSum_def A 1 n s, singleStageSum_def A 1 k s, ennreal_tsum_prod_mul,
    ← ENNReal.tsum_mul_left, singleStageSum_def A 1 (n + k) s,
    ← (stageWordAddEquiv A n k).tsum_eq]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  dsimp only [stageWordAddEquiv, Equiv.coe_fn_mk]
  simp only [one_pow, one_mul]
  have hu1 : ∀ i, 1 ≤ u.1 i := fun i ↦ hA (u.2 i)
  have hv1 : ∀ j, 1 ≤ v.1 j := fun j ↦ hA (v.2 j)
  have hqu : (0 : ℝ) < cfDenSeq (gaussWordSeq u.1) n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq hu1 j)
  have hqv : (0 : ℝ) < cfDenSeq (gaussWordSeq v.1) k :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq hv1 j)
  have hq_app : (0 : ℝ) < cfDenSeq (gaussWordSeq (Fin.append u.1 v.1)) (n + k) :=
    lt_of_lt_of_le (mul_pos hqu hqv) (by exact_mod_cast cfDenSeq_gaussWordSeq_append_bounds u.1 v.1)
  have hle2 : (cfDenSeq (gaussWordSeq (Fin.append u.1 v.1)) (n + k) : ℝ) ≤
      2 * ((cfDenSeq (gaussWordSeq u.1) n : ℝ) * cfDenSeq (gaussWordSeq v.1) k) := by
    exact_mod_cast cfDenSeq_gaussWordSeq_append_le_two_mul hu1 hv1
  have hsq : (cfDenSeq (gaussWordSeq (Fin.append u.1 v.1)) (n + k) : ℝ) ^ 2 ≤
      4 * ((cfDenSeq (gaussWordSeq u.1) n : ℝ) ^ 2 *
        (cfDenSeq (gaussWordSeq v.1) k : ℝ) ^ 2) := by
    calc (cfDenSeq (gaussWordSeq (Fin.append u.1 v.1)) (n + k) : ℝ) ^ 2
        ≤ (2 * ((cfDenSeq (gaussWordSeq u.1) n : ℝ) * cfDenSeq (gaussWordSeq v.1) k)) ^ 2 :=
          pow_le_pow_left₀ hq_app.le hle2 2
      _ = 4 * ((cfDenSeq (gaussWordSeq u.1) n : ℝ) ^ 2 *
            (cfDenSeq (gaussWordSeq v.1) k : ℝ) ^ 2) := by ring
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _),
    ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal <| by
    have h4pos : 0 < 4 * ((cfDenSeq (gaussWordSeq u.1) n : ℝ) ^ 2 *
        (cfDenSeq (gaussWordSeq v.1) k : ℝ) ^ 2) := by positivity
    rw [Real.rpow_neg h4pos.le, Real.rpow_neg (sq_pos_of_pos hq_app).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hq_app) s)
      (Real.rpow_le_rpow (sq_pos_of_pos hq_app).le hsq hs)

/-- Khintchine supermultiplicativity of `prodStageSum`:
`4 ^ (-s) * prodStageSum A B n s * prodStageSum A B k s ≤ prodStageSum A B (n + k) s`
for `A ⊆ {m | 1 ≤ m}`, `0 < B`, and `0 ≤ s`. -/
theorem le_prodStageSum_add {A : Set ℕ} (hA : A ⊆ {m : ℕ | 1 ≤ m}) {B : ℝ} (hB : 0 < B)
    (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal ((4 : ℝ) ^ (-s)) * prodStageSum A B n s * prodStageSum A B k s ≤
      prodStageSum A B (n + k) s := by
  simp_rw [prodStageSum_eq_singleStageSum_rpow A hB]
  exact le_singleStageSum_add hA (Real.rpow_pos_of_pos hB s) n k hs

/-- Khintchine supermultiplicativity of `mixedStageSum`:
`4 ^ (-s) * mixedStageSum A B₁ B₂ n s * mixedStageSum A B₁ B₂ k s ≤ mixedStageSum A B₁ B₂ (n + k) s`
for `A ⊆ {m | 1 ≤ m}`, `0 < B₁`, `0 < B₂`, and `0 ≤ s`. -/
theorem le_mixedStageSum_add {A : Set ℕ} (hA : A ⊆ {m : ℕ | 1 ≤ m}) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal ((4 : ℝ) ^ (-s)) * mixedStageSum A B₁ B₂ n s * mixedStageSum A B₁ B₂ k s ≤
      mixedStageSum A B₁ B₂ (n + k) s := by
  simp_rw [mixedStageSum_eq_mul_singleStageSum A B₁ hB₂]
  have hB₂_add : ENNReal.ofReal (B₂ ^ ((1 - s) * ((n + k : ℕ) : ℝ))) =
      ENNReal.ofReal (B₂ ^ ((1 - s) * (n : ℝ))) * ENNReal.ofReal (B₂ ^ ((1 - s) * (k : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB₂.le _), ← Real.rpow_add hB₂]; push_cast; ring_nf
  have hrew : ENNReal.ofReal ((4 : ℝ) ^ (-s)) *
      (ENNReal.ofReal (B₂ ^ ((1 - s) * (n : ℝ))) * singleStageSum A B₁ n s) *
      (ENNReal.ofReal (B₂ ^ ((1 - s) * (k : ℝ))) * singleStageSum A B₁ k s) =
      (ENNReal.ofReal (B₂ ^ ((1 - s) * (n : ℝ))) * ENNReal.ofReal (B₂ ^ ((1 - s) * (k : ℝ)))) *
        (ENNReal.ofReal ((4 : ℝ) ^ (-s)) * singleStageSum A B₁ n s *
          singleStageSum A B₁ k s) := by ring
  rw [hrew, ← hB₂_add]
  exact mul_le_mul_right (le_singleStageSum_add hA hB₁ n k hs) _

/-- Measure-theoretic lower bound `1 ≤ singleStageSum {k | 1 ≤ k} 1 n 1` for every `n : ℕ`. -/
theorem one_le_singleStageSum_one_one (n : ℕ) :
    1 ≤ singleStageSum {k : ℕ | 1 ≤ k} 1 n 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hcov : gaussFullSubshift ⊆
        ⋃ w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i}, cylinder (gaussWordSeq w.1) n := by
      intro x hx
      rw [mem_gaussFullSubshift_iff] at hx
      have hd := (irrational_iff_forall_one_le_cfDigit hx.1).mp hx.2
      let w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i} :=
        ⟨fun i ↦ cfDigit x (i.1 + 1), fun i ↦ hd (i.1 + 1) (by omega)⟩
      refine mem_iUnion.mpr ⟨w, mem_cylinder_of_cfDigit_eq hx.1
        (fun k _ _ ↦ one_le_gaussWordSeq w.2 k) fun k hk1 hkn ↦ ?_⟩
      rw [gaussWordSeq_of_mem w.1 hk1 hkn]; dsimp [w]; congr 1; omega
    have hvol_full : volume gaussFullSubshift = 1 := by
      have heq : gaussFullSubshift = Set.Ico (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ) := by
        ext x; simp [mem_gaussFullSubshift_iff, Irrational]
      rw [heq, measure_sdiff_null ((countable_range _).measure_zero volume), Real.volume_Ico]
      norm_num
    have hcnt : Countable {u : Fin n → ℕ // ∀ i, 1 ≤ u i} := inferInstance
    calc (1 : ℝ≥0∞) = volume gaussFullSubshift := hvol_full.symm
      _ ≤ volume (⋃ w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i}, cylinder (gaussWordSeq w.1) n) :=
          measure_mono hcov
      _ ≤ ∑' w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i}, volume (cylinder (gaussWordSeq w.1) n) :=
          measure_iUnion_le _
      _ ≤ singleStageSum {k : ℕ | 1 ≤ k} 1 n 1 := by
          rw [singleStageSum_def]; refine tsum_le_tsum fun w ↦ ?_
          have hw1 : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ gaussWordSeq w.1 k :=
            fun k _ _ ↦ one_le_gaussWordSeq w.2 k
          rw [volume_cylinder hw1, ← diam_cylinder hw1, one_pow, one_mul, Real.rpow_neg_one,
            ← one_div]
          exact ENNReal.ofReal_le_ofReal (diam_cylinder_le_one_div_sq hw1)

/-- Disjoint-cylinder upper bound `singleStageSum {k | 1 ≤ k} 1 n 1 ≤ 2` for every `n : ℕ`. -/
theorem singleStageSum_one_one_le_two (n : ℕ) :
    singleStageSum {k : ℕ | 1 ≤ k} 1 n 1 ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hdisj : Pairwise (Disjoint on fun w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i} ↦
        openCylinder (gaussWordSeq w.1) n) := by
      intro w₁ w₂ hne
      have hex : ∃ i : Fin n, w₁.1 i ≠ w₂.1 i := by
        by_contra hall; push Not at hall; exact hne (Subtype.ext (funext hall))
      obtain ⟨i, hi⟩ := hex
      exact disjoint_openCylinder_of_exists_ne
        (fun j _ _ ↦ one_le_gaussWordSeq w₁.2 j)
        (fun j _ _ ↦ one_le_gaussWordSeq w₂.2 j)
        ⟨i.1 + 1, by omega, by omega, by rwa [gaussWordSeq_succ, gaussWordSeq_succ]⟩
    have hsub : (⋃ w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i}, openCylinder (gaussWordSeq w.1) n) ⊆
        Set.Ioo (0 : ℝ) 1 :=
      iUnion_subset fun w ↦
        openCylinder_subset_Ioo_zero_one fun k _ _ ↦ one_le_gaussWordSeq w.2 k
    have htsum_vol : (∑' w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i},
        volume (openCylinder (gaussWordSeq w.1) n)) ≤ 1 := by
      rw [← measure_iUnion hdisj fun _ ↦ measurableSet_openCylinder _ n]
      exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ioo]; norm_num)
    calc singleStageSum {k : ℕ | 1 ≤ k} 1 n 1
        ≤ ∑' w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i},
            2 * volume (openCylinder (gaussWordSeq w.1) n) := by
          rw [singleStageSum_def]; refine tsum_le_tsum fun w ↦ ?_
          have hw1 : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ gaussWordSeq w.1 k :=
            fun k _ _ ↦ one_le_gaussWordSeq w.2 k
          have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.1) n := Nat.cast_pos.mpr (cfDenSeq_pos hw1)
          rw [volume_openCylinder hw1, ← diam_cylinder hw1,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            one_pow, one_mul, Real.rpow_neg_one, ← one_div]
          refine ENNReal.ofReal_le_ofReal ?_
          have hlo := one_div_two_mul_sq_le_diam_cylinder hw1
          have hrew : 1 / (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2 =
              2 * (1 / (2 * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2)) := by field_simp
          rw [hrew]; exact mul_le_mul_of_nonneg_left hlo (by norm_num)
      _ = 2 * ∑' w : {u : Fin n → ℕ // ∀ i, 1 ≤ u i},
            volume (openCylinder (gaussWordSeq w.1) n) := ENNReal.tsum_mul_left
      _ ≤ 2 * 1 := mul_le_mul_right htsum_vol 2
      _ = 2 := mul_one 2

end PotentialsAndStageSums

/-! ### Section 2: Critical Exponents, Finite-Alphabet Roots, and Comparison Bridges -/

section CriticalExponentsDefs

/-- Stage critical exponent
$s_{n, B}(\mathcal{A}) = \inf \{s \ge 0 : f_n^{(1)}(s) \le 1\}$. -/
noncomputable def singleStageExp (A : Set ℕ) (n : ℕ) (B : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ singleStageSum A B n s ≤ 1}
theorem singleStageExp_def (A : Set ℕ) (n : ℕ) (B : ℝ) :
    singleStageExp A n B = sInf {s : ℝ | 0 ≤ s ∧ singleStageSum A B n s ≤ 1} := rfl

/-- Mixed stage critical exponent
$g_{n, B_1, B_2}(\mathcal{A}) = \inf \{s \ge 0 : f_n^{(2)}(s) \le 1\}$. -/
noncomputable def mixedStageExp (A : Set ℕ) (n : ℕ) (B₁ B₂ : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ mixedStageSum A B₁ B₂ n s ≤ 1}
theorem mixedStageExp_def (A : Set ℕ) (n : ℕ) (B₁ B₂ : ℝ) :
    mixedStageExp A n B₁ B₂ = sInf {s : ℝ | 0 ≤ s ∧ mixedStageSum A B₁ B₂ n s ≤ 1} := rfl

/-- Subsystem single-quotient critical exponent
$s_B(\mathcal{A}) = \inf \{s \ge 0 : \mathsf{P}_{\mathcal{A}}(T, \psi_1) \le 0\}$. -/
noncomputable def singleSubExp (A : Set ℕ) (B : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (singlePotential B s) ≤ 0}
theorem singleSubExp_def (A : Set ℕ) (B : ℝ) :
    singleSubExp A B =
      sInf {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (singlePotential B s) ≤ 0} := rfl

/-- Subsystem mixed critical exponent
$g_{B_1, B_2}(\mathcal{A}) = \inf \{s \ge 0 : \mathsf{P}_{\mathcal{A}}(T, \psi_2) \le 0\}$. -/
noncomputable def mixedSubExp (A : Set ℕ) (B₁ B₂ : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (mixedPotential B₁ B₂ s) ≤ 0}
theorem mixedSubExp_def (A : Set ℕ) (B₁ B₂ : ℝ) :
    mixedSubExp A B₁ B₂ =
      sInf {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (mixedPotential B₁ B₂ s) ≤ 0} := rfl

/-- Full-system single-quotient critical exponent
$s_B = \inf \{s \ge 0 : \mathsf{P}(T, -s(\log B + \log |T'|)) \le 0\}$. -/
noncomputable def singleCritExp (B : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (singlePotential B s) ≤ 0}
theorem singleCritExp_def (B : ℝ) :
    singleCritExp B = sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (singlePotential B s) ≤ 0} := rfl

/-- Full-system consecutive-product critical exponent
$s_0(B) = \inf \{s \ge 0 : \mathsf{P}(T, -s^2 \log B - s \log |T'|) \le 0\}$. -/
noncomputable def prodCritExp (B : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (prodPotential B s) ≤ 0}
theorem prodCritExp_def (B : ℝ) :
    prodCritExp B = sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (prodPotential B s) ≤ 0} := rfl

/-- Full-system mixed critical exponent
$g_{B_1, B_2} = \inf \{s \ge 0 : \mathsf{P}(T, -s \log |T'| - s \log B_1 + (1 - s) \log B_2)
\le 0\}$. -/
noncomputable def mixedCritExp (B₁ B₂ : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (mixedPotential B₁ B₂ s) ≤ 0}
theorem mixedCritExp_def (B₁ B₂ : ℝ) :
    mixedCritExp B₁ B₂ = sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (mixedPotential B₁ B₂ s) ≤ 0} := rfl

/-- Truncated stage critical exponent $s_{n, B}(M) = s_{n, B}(\{1, \dots, M\})$. -/
noncomputable def singleTruncStageExp (n M : ℕ) (B : ℝ) : ℝ :=
  singleStageExp (Set.Icc 1 M) n B
theorem singleTruncStageExp_def (n M : ℕ) (B : ℝ) :
    singleTruncStageExp n M B = singleStageExp (Set.Icc 1 M) n B := rfl

/-- Truncated subsystem critical exponent $s_B(M) = s_B(\{1, \dots, M\})$. -/
noncomputable def singleTruncExp (M : ℕ) (B : ℝ) : ℝ :=
  singleSubExp (Set.Icc 1 M) B
theorem singleTruncExp_def (M : ℕ) (B : ℝ) :
    singleTruncExp M B = singleSubExp (Set.Icc 1 M) B := rfl

/-- Truncated mixed stage critical exponent
$g_{n, B_1, B_2}(M) = g_{n, B_1, B_2}(\{1, \dots, M\})$. -/
noncomputable def mixedTruncStageExp (n M : ℕ) (B₁ B₂ : ℝ) : ℝ :=
  mixedStageExp (Set.Icc 1 M) n B₁ B₂
theorem mixedTruncStageExp_def (n M : ℕ) (B₁ B₂ : ℝ) :
    mixedTruncStageExp n M B₁ B₂ = mixedStageExp (Set.Icc 1 M) n B₁ B₂ := rfl

/-- Truncated mixed subsystem critical exponent
$g_{B_1, B_2}(M) = g_{B_1, B_2}(\{1, \dots, M\})$. -/
noncomputable def mixedTruncExp (M : ℕ) (B₁ B₂ : ℝ) : ℝ :=
  mixedSubExp (Set.Icc 1 M) B₁ B₂
theorem mixedTruncExp_def (M : ℕ) (B₁ B₂ : ℝ) :
    mixedTruncExp M B₁ B₂ = mixedSubExp (Set.Icc 1 M) B₁ B₂ := rfl

/-- Monotonicity of `singleStageSum` in the digit alphabet `A`. -/
theorem singleStageSum_mono_alphabet {A₁ A₂ : Set ℕ} (hA : A₁ ⊆ A₂) (B : ℝ) (n : ℕ) (s : ℝ) :
    singleStageSum A₁ B n s ≤ singleStageSum A₂ B n s := by
  rw [singleStageSum_def, singleStageSum_def]
  let ι : {u : Fin n → ℕ // ∀ i, u i ∈ A₁} → {u : Fin n → ℕ // ∀ i, u i ∈ A₂} :=
    fun w ↦ ⟨w.1, fun i ↦ hA (w.2 i)⟩
  exact tsum_comp_le_tsum_of_injective (f := ι) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    fun w : {u : Fin n → ℕ // ∀ i, u i ∈ A₂} ↦
      ENNReal.ofReal (((B ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s)))

/-- Monotonicity of `mixedStageSum` in the digit alphabet `A`. -/
theorem mixedStageSum_mono_alphabet {A₁ A₂ : Set ℕ} (hA : A₁ ⊆ A₂) (B₁ B₂ : ℝ) (n : ℕ)
    (s : ℝ) : mixedStageSum A₁ B₁ B₂ n s ≤ mixedStageSum A₂ B₁ B₂ n s := by
  rw [mixedStageSum_def, mixedStageSum_def]
  let ι : {u : Fin n → ℕ // ∀ i, u i ∈ A₁} → {u : Fin n → ℕ // ∀ i, u i ∈ A₂} :=
    fun w ↦ ⟨w.1, fun i ↦ hA (w.2 i)⟩
  exact tsum_comp_le_tsum_of_injective (f := ι) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    fun w : {u : Fin n → ℕ // ∀ i, u i ∈ A₂} ↦
      ENNReal.ofReal
        (((B₁ ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s)) *
          B₂ ^ ((1 - s) * (n : ℝ)))

/-- Antitonicity of `s ↦ singleStageSum A B n s` for `A ⊆ {k | 1 ≤ k}` and `1 ≤ B`. -/
theorem singleStageSum_anti_s {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {B : ℝ} (hB : 1 ≤ B)
    (n : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    singleStageSum A B n s₂ ≤ singleStageSum A B n s₁ := by
  rw [singleStageSum_def, singleStageSum_def]
  refine tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal ?_
  have hq : (1 : ℝ) ≤ cfDenSeq (gaussWordSeq w.1) n := by
    exact_mod_cast one_le_cfDenSeq fun j _ _ ↦ one_le_gaussWordSeq (fun i ↦ hA (w.2 i)) j
  exact Real.rpow_le_rpow_of_exponent_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hq)) (neg_le_neg hs)

/-- Factorization
`mixedStageSum A B₁ B₂ n s = ENNReal.ofReal (B₂ ^ n) * singleStageSum A (B₁ * B₂) n s`
for `0 < B₁` and `0 < B₂`. -/
theorem mixedStageSum_eq_pow_mul_singleStageSum (A : Set ℕ) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (n : ℕ) (s : ℝ) :
    mixedStageSum A B₁ B₂ n s =
      ENNReal.ofReal (B₂ ^ n) * singleStageSum A (B₁ * B₂) n s := by
  rw [mixedStageSum_eq_mul_one A hB₁ hB₂, singleStageSum_eq_mul_one A (mul_pos hB₁ hB₂),
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hB₂.le n)]
  congr 2
  rw [Real.mul_rpow hB₁.le hB₂.le, show (1 - s) * (n : ℝ) = (n : ℝ) + (-s * (n : ℝ)) by ring,
    Real.rpow_add hB₂, Real.rpow_natCast]
  ring

/-- Antitonicity of `s ↦ mixedStageSum A B₁ B₂ n s` when `0 < B₁`, `0 < B₂`, and
`1 ≤ B₁ * B₂`. -/
theorem mixedStageSum_anti_s {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (hB₁₂ : 1 ≤ B₁ * B₂) (n : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    mixedStageSum A B₁ B₂ n s₂ ≤ mixedStageSum A B₁ B₂ n s₁ := by
  rw [mixedStageSum_eq_pow_mul_singleStageSum A hB₁ hB₂,
    mixedStageSum_eq_pow_mul_singleStageSum A hB₁ hB₂]
  exact mul_le_mul_right (singleStageSum_anti_s hA hB₁₂ n hs) _

/-- Bound `singleStageSum A B n s ≤ 2 * ENNReal.ofReal (B ^ (-s * n))` for `A ⊆ {k | 1 ≤ k}`,
`0 < B`, and `1 ≤ s`. -/
theorem singleStageSum_le_two_mul_rpow {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {B : ℝ}
    (hB : 0 < B) (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    singleStageSum A B n s ≤ 2 * ENNReal.ofReal (B ^ (-s * (n : ℝ))) := by
  calc singleStageSum A B n s
      ≤ singleStageSum {k : ℕ | 1 ≤ k} B n s := singleStageSum_mono_alphabet hA B n s
    _ = ENNReal.ofReal (B ^ (-s * (n : ℝ))) * singleStageSum {k : ℕ | 1 ≤ k} 1 n s :=
        singleStageSum_eq_mul_one _ hB n s
    _ ≤ ENNReal.ofReal (B ^ (-s * (n : ℝ))) * singleStageSum {k : ℕ | 1 ≤ k} 1 n 1 :=
        mul_le_mul_right (singleStageSum_anti_s Subset.rfl le_rfl n hs) _
    _ ≤ ENNReal.ofReal (B ^ (-s * (n : ℝ))) * 2 :=
        mul_le_mul_right (singleStageSum_one_one_le_two n) _
    _ = 2 * ENNReal.ofReal (B ^ (-s * (n : ℝ))) := mul_comm _ _

/-- Upper bound `gaussSubsystemPressure A (singlePotential B 1) ≤ -Real.log B` for
`A ⊆ {k | 1 ≤ k}` and `0 < B`. -/
theorem gaussSubsystemPressure_singlePotential_one_le {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k})
    {B : ℝ} (hB : 0 < B) :
    gaussSubsystemPressure A (singlePotential B 1) ≤ ((-Real.log B : ℝ) : EReal) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [gaussSubsystemPressure_def]
    have hev : (fun n : ℕ ↦
          gaussPressureRatio (gaussPartitionSum ∅ (singlePotential B 1) n) n) =ᶠ[atTop]
        fun _ ↦ (⊥ : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hemp : IsEmpty {u : Fin n → ℕ // ∀ i, u i ∈ (∅ : Set ℕ)} :=
        ⟨fun w ↦ w.2 ⟨0, hn⟩⟩
      have h0 : gaussPartitionSum ∅ (singlePotential B 1) n = 0 := by
        rw [gaussPartitionSum_def]; simp
      simp [h0]
    rw [Filter.limsup_congr hev, Filter.limsup_const]; exact bot_le
  · have htend := tendsto_singleStageSum_gaussSubsystemPressure hA hne hB zero_le_one
    have hhi : Tendsto (fun n : ℕ ↦ (((Real.log 2 - (n : ℝ) * Real.log B) / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 ((-Real.log B : ℝ) : EReal)) := by
      have hreal : Tendsto (fun n : ℕ ↦ (Real.log 2 - (n : ℝ) * Real.log B) / (n : ℝ))
          atTop (𝓝 (-Real.log B)) := by
        have h1 : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ) - Real.log B) atTop
            (𝓝 (0 - Real.log B)) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
        rw [zero_sub] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
    refine le_of_tendsto_of_tendsto htend hhi ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle := singleStageSum_le_two_mul_rpow hA hB n le_rfl
    rw [neg_one_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at hle
    by_cases h0 : singleStageSum A B n 1 = 0
    · simp [h0]
    · have htop : singleStageSum A B n 1 ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
      rw [gaussPressureRatio_def]
      simp only [htop, h0, ↓reduceIte, EReal.coe_le_coe_iff]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rw [ENNReal.toReal_ofReal (by positivity)] at htr
      have hlog := Real.log_le_log (ENNReal.toReal_pos h0 htop) htr
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hB _).ne', Real.log_rpow hB] at hlog
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- Upper bound `gaussPressure (singlePotential B 1) ≤ -Real.log B` for `0 < B`. -/
theorem gaussPressure_singlePotential_one_le {B : ℝ} (hB : 0 < B) :
    gaussPressure (singlePotential B 1) ≤ ((-Real.log B : ℝ) : EReal) := by
  rw [gaussPressure_def]
  exact gaussSubsystemPressure_singlePotential_one_le Subset.rfl hB

/-- Upper bound `gaussPressure (prodPotential B 1) ≤ -Real.log B` for `0 < B`. -/
theorem gaussPressure_prodPotential_one_le {B : ℝ} (hB : 0 < B) :
    gaussPressure (prodPotential B 1) ≤ ((-Real.log B : ℝ) : EReal) := by
  have heq : prodPotential B 1 = singlePotential B 1 := by
    simpa using prodPotential_eq_singlePotential_rpow hB 1
  rw [heq]; exact gaussPressure_singlePotential_one_le hB

/-- Upper bound `gaussPressure (mixedPotential B₁ B₂ 1) ≤ -Real.log B₁` for `0 < B₁`. -/
theorem gaussPressure_mixedPotential_one_le {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℝ) :
    gaussPressure (mixedPotential B₁ B₂ 1) ≤ ((-Real.log B₁ : ℝ) : EReal) := by
  have heq : mixedPotential B₁ B₂ 1 = singlePotential B₁ 1 := funext (mixedPotential_one B₁ B₂)
  rw [heq]; exact gaussPressure_singlePotential_one_le hB₁

/-- `0` is a lower bound for the defining set of `singleStageExp A n B`. -/
theorem bddBelow_singleStageExpSet (A : Set ℕ) (n : ℕ) (B : ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ singleStageSum A B n s ≤ 1} := ⟨0, fun _ hs ↦ hs.1⟩

/-- `0` is a lower bound for the defining set of `mixedStageExp A n B₁ B₂`. -/
theorem bddBelow_mixedStageExpSet (A : Set ℕ) (n : ℕ) (B₁ B₂ : ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ mixedStageSum A B₁ B₂ n s ≤ 1} := ⟨0, fun _ hs ↦ hs.1⟩

/-- `0` is a lower bound for the defining set of `singleSubExp A B`. -/
theorem bddBelow_singleSubExpSet (A : Set ℕ) (B : ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (singlePotential B s) ≤ 0} :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- `0` is a lower bound for the defining set of `mixedSubExp A B₁ B₂`. -/
theorem bddBelow_mixedSubExpSet (A : Set ℕ) (B₁ B₂ : ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (mixedPotential B₁ B₂ s) ≤ 0} :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- `0` is a lower bound for the defining set of `singleCritExp B`. -/
theorem bddBelow_singleCritExpSet (B : ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ gaussPressure (singlePotential B s) ≤ 0} := ⟨0, fun _ hs ↦ hs.1⟩

/-- `0` is a lower bound for the defining set of `prodCritExp B`. -/
theorem bddBelow_prodCritExpSet (B : ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ gaussPressure (prodPotential B s) ≤ 0} := ⟨0, fun _ hs ↦ hs.1⟩

/-- `0` is a lower bound for the defining set of `mixedCritExp B₁ B₂`. -/
theorem bddBelow_mixedCritExpSet (B₁ B₂ : ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ gaussPressure (mixedPotential B₁ B₂ s) ≤ 0} := ⟨0, fun _ hs ↦ hs.1⟩

/-- Nonemptiness of the defining set of `singleStageExp A n B` for `A ⊆ {k | 1 ≤ k}` and
`1 < B`. -/
theorem nonempty_singleStageExpSet {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) (n : ℕ) {B : ℝ}
    (hB : 1 < B) : {s : ℝ | 0 ≤ s ∧ singleStageSum A B n s ≤ 1}.Nonempty := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, le_rfl, by simp⟩
  · have hB0 : 0 < B := zero_lt_one.trans hB
    have hlogB : 0 < Real.log B := Real.log_pos hB
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let s : ℝ := max 1 (Real.log 2 / ((n : ℝ) * Real.log B))
    refine ⟨s, zero_le_one.trans (le_max_left _ _), ?_⟩
    have hle := singleStageSum_le_two_mul_rpow (s := s) hA hB0 n (le_max_left _ _)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hle
    refine hle.trans (ENNReal.ofReal_le_one.mpr ?_)
    have hmul : Real.log 2 ≤ s * (n : ℝ) * Real.log B := by
      have h1 : Real.log 2 / ((n : ℝ) * Real.log B) ≤ s := le_max_right _ _
      have := (div_le_iff₀ (mul_pos hn_pos hlogB)).mp h1
      linarith
    have hexp : 2 ≤ B ^ (s * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hB0, ← Real.log_le_iff_le_exp (by norm_num)]; linarith
    rw [show -s * (n : ℝ) = -(s * (n : ℝ)) by ring, Real.rpow_neg hB0.le,
      mul_inv_le_iff₀ (Real.rpow_pos_of_pos hB0 _), one_mul]
    exact hexp

/-- Nonemptiness of the defining set of `mixedStageExp A n B₁ B₂` when `A ⊆ {k | 1 ≤ k}`,
`0 < B₁`, `0 < B₂`, and `1 < B₁ * B₂` (in particular whenever `1 < B₁` and `1 < B₂`). -/
theorem nonempty_mixedStageExpSet {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) (n : ℕ) {B₁ B₂ : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₁₂ : 1 < B₁ * B₂) :
    {s : ℝ | 0 ≤ s ∧ mixedStageSum A B₁ B₂ n s ≤ 1}.Nonempty := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, le_rfl, by simp⟩
  · have hlog : 0 < Real.log (B₁ * B₂) := Real.log_pos hB₁₂
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let s : ℝ := max 1 (Real.log (2 * B₂ ^ n) / ((n : ℝ) * Real.log (B₁ * B₂)))
    refine ⟨s, zero_le_one.trans (le_max_left _ _), ?_⟩
    rw [mixedStageSum_eq_pow_mul_singleStageSum A hB₁ hB₂]
    have hle1 := singleStageSum_le_two_mul_rpow (s := s) hA (mul_pos hB₁ hB₂) n (le_max_left _ _)
    have hle := mul_le_mul_right hle1 (ENNReal.ofReal (B₂ ^ n))
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (pow_nonneg hB₂.le n)] at hle
    refine hle.trans (ENNReal.ofReal_le_one.mpr ?_)
    have hmul : Real.log (2 * B₂ ^ n) ≤ s * (n : ℝ) * Real.log (B₁ * B₂) := by
      have h1 : Real.log (2 * B₂ ^ n) / ((n : ℝ) * Real.log (B₁ * B₂)) ≤ s := le_max_right _ _
      have := (div_le_iff₀ (mul_pos hn_pos hlog)).mp h1
      linarith
    have hexp : 2 * B₂ ^ n ≤ (B₁ * B₂) ^ (s * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (mul_pos hB₁ hB₂),
        ← Real.log_le_iff_le_exp (mul_pos two_pos (pow_pos hB₂ n))]
      linarith
    have hrew : B₂ ^ n * (2 * (B₁ * B₂) ^ (-s * (n : ℝ))) =
        (2 * B₂ ^ n) * ((B₁ * B₂) ^ (s * (n : ℝ)))⁻¹ := by
      rw [show -s * (n : ℝ) = -(s * (n : ℝ)) by ring, Real.rpow_neg (mul_pos hB₁ hB₂).le]; ring
    rw [hrew, mul_inv_le_iff₀ (Real.rpow_pos_of_pos (mul_pos hB₁ hB₂) _), one_mul]
    exact hexp

/-- Nonemptiness of the defining set of `singleSubExp A B` (`1 ∈ set`) for `A ⊆ {k | 1 ≤ k}` and
`1 < B`. -/
theorem nonempty_singleSubExpSet {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {B : ℝ} (hB : 1 < B) :
    {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (singlePotential B s) ≤ 0}.Nonempty :=
  ⟨1, zero_le_one, (gaussSubsystemPressure_singlePotential_one_le hA (zero_lt_one.trans hB)).trans
    (EReal.coe_le_coe_iff.mpr (by linarith [Real.log_pos hB]))⟩

/-- Nonemptiness of the defining set of `mixedSubExp A B₁ B₂` (`1 ∈ set`) for `A ⊆ {k | 1 ≤ k}`
and `1 < B₁`. -/
theorem nonempty_mixedSubExpSet {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {B₁ : ℝ} (hB₁ : 1 < B₁)
    (B₂ : ℝ) :
    {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (mixedPotential B₁ B₂ s) ≤ 0}.Nonempty := by
  refine ⟨1, zero_le_one, ?_⟩
  rw [show mixedPotential B₁ B₂ 1 = singlePotential B₁ 1 from funext (mixedPotential_one B₁ B₂)]
  exact (gaussSubsystemPressure_singlePotential_one_le hA (zero_lt_one.trans hB₁)).trans
    (EReal.coe_le_coe_iff.mpr (by linarith [Real.log_pos hB₁]))

/-- Nonemptiness of the defining set of `singleCritExp B` (`1 ∈ set`) for `1 < B`. -/
theorem nonempty_singleCritExpSet {B : ℝ} (hB : 1 < B) :
    {s : ℝ | 0 ≤ s ∧ gaussPressure (singlePotential B s) ≤ 0}.Nonempty :=
  ⟨1, zero_le_one, (gaussPressure_singlePotential_one_le (zero_lt_one.trans hB)).trans
    (EReal.coe_le_coe_iff.mpr (by linarith [Real.log_pos hB]))⟩

/-- Nonemptiness of the defining set of `prodCritExp B` (`1 ∈ set`) for `1 < B`. -/
theorem nonempty_prodCritExpSet {B : ℝ} (hB : 1 < B) :
    {s : ℝ | 0 ≤ s ∧ gaussPressure (prodPotential B s) ≤ 0}.Nonempty :=
  ⟨1, zero_le_one, (gaussPressure_prodPotential_one_le (zero_lt_one.trans hB)).trans
    (EReal.coe_le_coe_iff.mpr (by linarith [Real.log_pos hB]))⟩

/-- Nonemptiness of the defining set of `mixedCritExp B₁ B₂` (`1 ∈ set`) for `1 < B₁`. -/
theorem nonempty_mixedCritExpSet {B₁ : ℝ} (hB₁ : 1 < B₁) (B₂ : ℝ) :
    {s : ℝ | 0 ≤ s ∧ gaussPressure (mixedPotential B₁ B₂ s) ≤ 0}.Nonempty :=
  ⟨1, zero_le_one, (gaussPressure_mixedPotential_one_le (zero_lt_one.trans hB₁) B₂).trans
    (EReal.coe_le_coe_iff.mpr (by linarith [Real.log_pos hB₁]))⟩

/-- Nonnegativity `0 ≤ singleStageExp A n B`. -/
theorem singleStageExp_nonneg (A : Set ℕ) (n : ℕ) (B : ℝ) : 0 ≤ singleStageExp A n B :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Nonnegativity `0 ≤ mixedStageExp A n B₁ B₂`. -/
theorem mixedStageExp_nonneg (A : Set ℕ) (n : ℕ) (B₁ B₂ : ℝ) : 0 ≤ mixedStageExp A n B₁ B₂ :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Nonnegativity `0 ≤ singleSubExp A B`. -/
theorem singleSubExp_nonneg (A : Set ℕ) (B : ℝ) : 0 ≤ singleSubExp A B :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Nonnegativity `0 ≤ mixedSubExp A B₁ B₂`. -/
theorem mixedSubExp_nonneg (A : Set ℕ) (B₁ B₂ : ℝ) : 0 ≤ mixedSubExp A B₁ B₂ :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Nonnegativity `0 ≤ singleCritExp B`. -/
theorem singleCritExp_nonneg (B : ℝ) : 0 ≤ singleCritExp B :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Nonnegativity `0 ≤ prodCritExp B`. -/
theorem prodCritExp_nonneg (B : ℝ) : 0 ≤ prodCritExp B :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Nonnegativity `0 ≤ mixedCritExp B₁ B₂`. -/
theorem mixedCritExp_nonneg (B₁ B₂ : ℝ) : 0 ≤ mixedCritExp B₁ B₂ :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Nonnegativity `0 ≤ singleTruncStageExp n M B`. -/
theorem singleTruncStageExp_nonneg (n M : ℕ) (B : ℝ) : 0 ≤ singleTruncStageExp n M B :=
  singleStageExp_nonneg _ n B

/-- Nonnegativity `0 ≤ mixedTruncStageExp n M B₁ B₂`. -/
theorem mixedTruncStageExp_nonneg (n M : ℕ) (B₁ B₂ : ℝ) : 0 ≤ mixedTruncStageExp n M B₁ B₂ :=
  mixedStageExp_nonneg _ n B₁ B₂

/-- Nonnegativity `0 ≤ singleTruncExp M B`. -/
theorem singleTruncExp_nonneg (M : ℕ) (B : ℝ) : 0 ≤ singleTruncExp M B :=
  singleSubExp_nonneg _ B

/-- Nonnegativity `0 ≤ mixedTruncExp M B₁ B₂`. -/
theorem mixedTruncExp_nonneg (M : ℕ) (B₁ B₂ : ℝ) : 0 ≤ mixedTruncExp M B₁ B₂ :=
  mixedSubExp_nonneg _ B₁ B₂

private lemma fintype_truncWords (n M : ℕ) :
    Finite {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M} := by
  have : Finite (Set.Icc 1 M) := Set.finite_Icc 1 M
  exact Finite.of_equiv (Fin n → Set.Icc 1 M)
    { toFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
      invFun := fun w i ↦ ⟨w.1 i, w.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma continuous_singleStageSum_Icc (n M : ℕ) {B : ℝ} (hB : 0 < B) :
    Continuous (fun s : ℝ ↦ singleStageSum (Set.Icc 1 M) B n s) := by
  have := fintype_truncWords n M
  cases nonempty_fintype {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M}
  have heq : (fun s : ℝ ↦ singleStageSum (Set.Icc 1 M) B n s) =
      fun s : ℝ ↦ ∑ w : {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M},
        ENNReal.ofReal (((B ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s))) :=
    funext fun s ↦ by rw [singleStageSum_def, tsum_fintype]
  rw [heq]
  refine continuous_finsetSum _ fun w _ ↦ ENNReal.continuous_ofReal.comp ?_
  have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.1) n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦
      one_le_gaussWordSeq (fun i ↦ (Set.mem_Icc.mp (w.2 i)).1) j)
  exact (Real.continuous_const_rpow (mul_pos (pow_pos hB n) (sq_pos_of_pos hq)).ne').comp
    continuous_neg

private lemma singleStageSum_Icc_ne_top (n M : ℕ) (B s : ℝ) :
    singleStageSum (Set.Icc 1 M) B n s ≠ ⊤ := by
  have := fintype_truncWords n M
  cases nonempty_fintype {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M}
  rw [singleStageSum_def, tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top

private lemma strictAnti_singleStageSum_Icc {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {B : ℝ}
    (hB : 1 < B) : StrictAnti (fun s : ℝ ↦ singleStageSum (Set.Icc 1 M) B n s) := by
  have := fintype_truncWords n M
  cases nonempty_fintype {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M}
  intro s₁ s₂ hs
  dsimp only
  rw [← ENNReal.toReal_lt_toReal (singleStageSum_Icc_ne_top n M B s₂)
    (singleStageSum_Icc_ne_top n M B s₁)]
  have htr : ∀ s : ℝ, (singleStageSum (Set.Icc 1 M) B n s).toReal =
      ∑ w : {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M},
        ((B ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s)) := fun s ↦ by
    rw [singleStageSum_def, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun w _ ↦ ENNReal.toReal_ofReal ?_
    exact Real.rpow_nonneg (mul_nonneg (pow_nonneg (zero_lt_one.trans hB).le n) (sq_nonneg _)) _
  rw [htr s₂, htr s₁]
  let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M} := ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hM⟩⟩
  refine Finset.sum_lt_sum_of_nonempty ⟨w₀, Finset.mem_univ w₀⟩ fun w _ ↦ ?_
  have hq : (1 : ℝ) ≤ cfDenSeq (gaussWordSeq w.1) n := by
    exact_mod_cast one_le_cfDenSeq fun j _ _ ↦
      one_le_gaussWordSeq (fun i ↦ (Set.mem_Icc.mp (w.2 i)).1) j
  have hBn : 1 < B ^ n := one_lt_pow₀ hB (by omega)
  have hbase : 1 < B ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2 := by
    nlinarith [one_le_pow₀ (n := 2) hq]
  exact Real.rpow_lt_rpow_of_exponent_lt hbase (neg_lt_neg hs)

private lemma continuous_mixedStageSum_Icc (n M : ℕ) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    Continuous (fun s : ℝ ↦ mixedStageSum (Set.Icc 1 M) B₁ B₂ n s) := by
  have heq : (fun s : ℝ ↦ mixedStageSum (Set.Icc 1 M) B₁ B₂ n s) =
      fun s : ℝ ↦ ENNReal.ofReal (B₂ ^ n) * singleStageSum (Set.Icc 1 M) (B₁ * B₂) n s :=
    funext fun s ↦ mixedStageSum_eq_pow_mul_singleStageSum _ hB₁ hB₂ n s
  rw [heq]
  exact ENNReal.continuous_const_mul ENNReal.ofReal_ne_top |>.comp
    (continuous_singleStageSum_Icc n M (mul_pos hB₁ hB₂))

private lemma strictAnti_mixedStageSum_Icc {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {B₁ B₂ : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₁₂ : 1 < B₁ * B₂) :
    StrictAnti (fun s : ℝ ↦ mixedStageSum (Set.Icc 1 M) B₁ B₂ n s) := by
  intro s₁ s₂ hs
  dsimp only
  rw [mixedStageSum_eq_pow_mul_singleStageSum _ hB₁ hB₂,
    mixedStageSum_eq_pow_mul_singleStageSum _ hB₁ hB₂, mul_comm,
    mul_comm (ENNReal.ofReal (B₂ ^ n))]
  exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (pow_pos hB₂ n)).ne' ENNReal.ofReal_ne_top
    (strictAnti_singleStageSum_Icc hn hM hB₁₂ hs)

/-- Exact finite-alphabet root equation: for `1 ≤ M` and `1 < B`,
`singleStageSum (Set.Icc 1 M) B n (singleTruncStageExp n M B) = 1`. -/
theorem singleStageSum_singleTruncStageExp_eq_one (n : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {B : ℝ} (hB : 1 < B) :
    singleStageSum (Set.Icc 1 M) B n (singleTruncStageExp n M B) = 1 := by
  have hIcc : Set.Icc 1 M ⊆ {k : ℕ | 1 ≤ k} := fun _ hk ↦ (Set.mem_Icc.mp hk).1
  have hcont := continuous_singleStageSum_Icc n M (zero_lt_one.trans hB)
  have hclosed : IsClosed {s : ℝ | 0 ≤ s ∧ singleStageSum (Set.Icc 1 M) B n s ≤ 1} :=
    isClosed_Ici.inter (isClosed_Iic.preimage hcont)
  have hmem := hclosed.csInf_mem (nonempty_singleStageExpSet hIcc n hB)
    (bddBelow_singleStageExpSet _ n B)
  rw [← singleStageExp_def, ← singleTruncStageExp_def] at hmem
  refine le_antisymm hmem.2 ?_
  by_contra hlt
  have hlt1 : singleStageSum (Set.Icc 1 M) B n (singleTruncStageExp n M B) < 1 := not_le.mp hlt
  have hge0 : 1 ≤ singleStageSum (Set.Icc 1 M) B n 0 := by
    let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M} := ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hM⟩⟩
    rw [singleStageSum_def]
    exact (by simp : (1 : ℝ≥0∞) = ENNReal.ofReal
      (((B ^ n * (cfDenSeq (gaussWordSeq w₀.1) n : ℝ) ^ 2) ^ (-(0 : ℝ))))).trans_le
      (le_tsum (fun w : {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M} ↦
        ENNReal.ofReal (((B ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-(0 : ℝ))))) w₀)
  have hs_pos : 0 < singleTruncStageExp n M B :=
    lt_of_le_of_ne hmem.1 fun h0 ↦ not_le_of_gt (h0 ▸ hlt1) hge0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont)
    (singleTruncStageExp n M B) hlt1
  let s' := max 0 (singleTruncStageExp n M B - δ / 2)
  have hs'_lt : s' < singleTruncStageExp n M B := max_lt hs_pos (by linarith)
  have hdist : dist s' (singleTruncStageExp n M B) < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith [le_max_right 0 (singleTruncStageExp n M B - δ / 2)]⟩
  have hs'_mem : s' ∈ {s : ℝ | 0 ≤ s ∧ singleStageSum (Set.Icc 1 M) B n s ≤ 1} :=
    ⟨le_max_left _ _, (hball hdist).le⟩
  linarith [csInf_le (bddBelow_singleStageExpSet (Set.Icc 1 M) n B) hs'_mem,
    singleTruncStageExp_def n M B ▸ singleStageExp_def (Set.Icc 1 M) n B]

/-- Uniqueness characterization of `singleTruncStageExp n M B` (`1 ≤ n`, `1 ≤ M`, `1 < B`):
`singleStageSum (Set.Icc 1 M) B n s = 1 ↔ s = singleTruncStageExp n M B`. -/
theorem singleStageSum_Icc_eq_one_iff {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {B : ℝ} (hB : 1 < B)
    {s : ℝ} :
    singleStageSum (Set.Icc 1 M) B n s = 1 ↔ s = singleTruncStageExp n M B :=
  ⟨fun h ↦ (strictAnti_singleStageSum_Icc hn hM hB).injective
      (h.trans (singleStageSum_singleTruncStageExp_eq_one n hM hB).symm),
    fun h ↦ h ▸ singleStageSum_singleTruncStageExp_eq_one n hM hB⟩

/-- Order characterization `singleTruncStageExp n M B ≤ s ↔ singleStageSum (Set.Icc 1 M) B n s ≤ 1`
for `1 ≤ n`, `1 ≤ M`, `1 < B`, and `s : ℝ`. -/
theorem singleTruncStageExp_le_iff {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {B : ℝ} (hB : 1 < B)
    {s : ℝ} :
    singleTruncStageExp n M B ≤ s ↔ singleStageSum (Set.Icc 1 M) B n s ≤ 1 := by
  rw [← (strictAnti_singleStageSum_Icc hn hM hB).le_iff_ge,
    singleStageSum_singleTruncStageExp_eq_one n hM hB]

/-- Exact finite-alphabet root equation for `mixedTruncStageExp` (`1 ≤ M`, `0 < B₁`,
`1 ≤ B₂`, `1 < B₁ * B₂` — in particular whenever `1 < B₁` and `1 < B₂`):
`mixedStageSum (Set.Icc 1 M) B₁ B₂ n (mixedTruncStageExp n M B₁ B₂) = 1`. -/
theorem mixedStageSum_mixedTruncStageExp_eq_one (n : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 1 ≤ B₂) (hB₁₂ : 1 < B₁ * B₂) :
    mixedStageSum (Set.Icc 1 M) B₁ B₂ n (mixedTruncStageExp n M B₁ B₂) = 1 := by
  have hB₂_pos : 0 < B₂ := zero_lt_one.trans_le hB₂
  have hIcc : Set.Icc 1 M ⊆ {k : ℕ | 1 ≤ k} := fun _ hk ↦ (Set.mem_Icc.mp hk).1
  have hcont := continuous_mixedStageSum_Icc n M hB₁ hB₂_pos
  have hclosed : IsClosed {s : ℝ | 0 ≤ s ∧ mixedStageSum (Set.Icc 1 M) B₁ B₂ n s ≤ 1} :=
    isClosed_Ici.inter (isClosed_Iic.preimage hcont)
  have hmem := hclosed.csInf_mem (nonempty_mixedStageExpSet hIcc n hB₁ hB₂_pos hB₁₂)
    (bddBelow_mixedStageExpSet _ n B₁ B₂)
  rw [← mixedStageExp_def, ← mixedTruncStageExp_def] at hmem
  refine le_antisymm hmem.2 ?_
  by_contra hlt
  have hlt1 : mixedStageSum (Set.Icc 1 M) B₁ B₂ n (mixedTruncStageExp n M B₁ B₂) < 1 :=
    not_le.mp hlt
  have hge0 : 1 ≤ mixedStageSum (Set.Icc 1 M) B₁ B₂ n 0 := by
    let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M} := ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hM⟩⟩
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal
        (((B₁ ^ n * (cfDenSeq (gaussWordSeq w₀.1) n : ℝ) ^ 2) ^ (-(0 : ℝ))) *
          B₂ ^ ((1 - (0 : ℝ)) * (n : ℝ))) := by
      simp only [neg_zero, Real.rpow_zero, one_mul, sub_zero, Real.rpow_natCast]
      exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ hB₂)
    rw [mixedStageSum_def]
    exact h1le.trans (le_tsum (fun w : {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 M} ↦
      ENNReal.ofReal (((B₁ ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-(0 : ℝ))) *
        B₂ ^ ((1 - (0 : ℝ)) * (n : ℝ)))) w₀)
  have hs_pos : 0 < mixedTruncStageExp n M B₁ B₂ :=
    lt_of_le_of_ne hmem.1 fun h0 ↦ not_le_of_gt (h0 ▸ hlt1) hge0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont)
    (mixedTruncStageExp n M B₁ B₂) hlt1
  let s' := max 0 (mixedTruncStageExp n M B₁ B₂ - δ / 2)
  have hs'_lt : s' < mixedTruncStageExp n M B₁ B₂ := max_lt hs_pos (by linarith)
  have hdist : dist s' (mixedTruncStageExp n M B₁ B₂) < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith [le_max_right 0 (mixedTruncStageExp n M B₁ B₂ - δ / 2)]⟩
  have hs'_mem : s' ∈ {s : ℝ | 0 ≤ s ∧ mixedStageSum (Set.Icc 1 M) B₁ B₂ n s ≤ 1} :=
    ⟨le_max_left _ _, (hball hdist).le⟩
  linarith [csInf_le (bddBelow_mixedStageExpSet (Set.Icc 1 M) n B₁ B₂) hs'_mem,
    mixedTruncStageExp_def n M B₁ B₂ ▸ mixedStageExp_def (Set.Icc 1 M) n B₁ B₂]

/-- Uniqueness characterization of `mixedTruncStageExp n M B₁ B₂` (`1 ≤ n`, `1 ≤ M`, `0 < B₁`,
`1 ≤ B₂`, `1 < B₁ * B₂`):
`mixedStageSum (Set.Icc 1 M) B₁ B₂ n s = 1 ↔ s = mixedTruncStageExp n M B₁ B₂`. -/
theorem mixedStageSum_Icc_eq_one_iff {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {B₁ B₂ : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 1 ≤ B₂) (hB₁₂ : 1 < B₁ * B₂) {s : ℝ} :
    mixedStageSum (Set.Icc 1 M) B₁ B₂ n s = 1 ↔ s = mixedTruncStageExp n M B₁ B₂ :=
  ⟨fun h ↦ (strictAnti_mixedStageSum_Icc hn hM hB₁ (zero_lt_one.trans_le hB₂) hB₁₂).injective
      (h.trans (mixedStageSum_mixedTruncStageExp_eq_one n hM hB₁ hB₂ hB₁₂).symm),
    fun h ↦ h ▸ mixedStageSum_mixedTruncStageExp_eq_one n hM hB₁ hB₂ hB₁₂⟩

/-- Order characterization
`mixedTruncStageExp n M B₁ B₂ ≤ s ↔ mixedStageSum (Set.Icc 1 M) B₁ B₂ n s ≤ 1`
for `1 ≤ n`, `1 ≤ M`, `0 < B₁`, `1 ≤ B₂`, and `1 < B₁ * B₂`. -/
theorem mixedTruncStageExp_le_iff {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {B₁ B₂ : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 1 ≤ B₂) (hB₁₂ : 1 < B₁ * B₂) {s : ℝ} :
    mixedTruncStageExp n M B₁ B₂ ≤ s ↔ mixedStageSum (Set.Icc 1 M) B₁ B₂ n s ≤ 1 := by
  rw [← (strictAnti_mixedStageSum_Icc hn hM hB₁ (zero_lt_one.trans_le hB₂) hB₁₂).le_iff_ge,
    mixedStageSum_mixedTruncStageExp_eq_one n hM hB₁ hB₂ hB₁₂]

/-- Algebraic specialization of `mixedStageSum` at `(B₁, B₂) = (A₁ * A₂, A₁)` (`0 < A₁`,
`0 < A₂`):
`mixedStageSum A (A₁ * A₂) A₁ n g = ∑'_{w ∈ A^n} A₁^n / (((A₁^2 * A₂)^n * q_n(w)^2)^g)`. -/
theorem mixedStageSum_mul_self_eq (A : Set ℕ) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (n : ℕ) (g : ℝ) :
    mixedStageSum A (A₁ * A₂) A₁ n g =
      ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
        ENNReal.ofReal
          (A₁ ^ n / (((A₁ ^ 2 * A₂) ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ g)) := by
  rw [mixedStageSum_def]
  refine tsum_congr fun w ↦ ?_
  congr 1
  have h12 : 0 < A₁ * A₂ := mul_pos hA₁ hA₂
  have h21 : 0 < A₁ ^ 2 * A₂ := by positivity
  rw [Real.mul_rpow (pow_nonneg h12.le n) (sq_nonneg _),
    Real.mul_rpow (pow_nonneg h21.le n) (sq_nonneg _),
    show (1 - g) * (n : ℝ) = (n : ℝ) + (-g * (n : ℝ)) by ring,
    Real.rpow_add hA₁, Real.rpow_natCast,
    ← Real.rpow_natCast (A₁ * A₂) n, ← Real.rpow_mul h12.le,
    ← Real.rpow_natCast (A₁ ^ 2 * A₂) n, ← Real.rpow_mul h21.le,
    Real.rpow_neg (sq_nonneg _)]
  have hpow : (A₁ * A₂) ^ ((n : ℝ) * -g) * A₁ ^ (-g * (n : ℝ)) =
      ((A₁ ^ 2 * A₂) ^ ((n : ℝ) * g))⁻¹ := by
    rw [show -g * (n : ℝ) = (n : ℝ) * -g by ring, ← Real.mul_rpow h12.le hA₁.le,
      show A₁ * A₂ * A₁ = A₁ ^ 2 * A₂ by ring, show (n : ℝ) * -g = -((n : ℝ) * g) by ring,
      Real.rpow_neg h21.le]
  rw [div_eq_mul_inv, mul_inv]
  calc (A₁ * A₂) ^ ((n : ℝ) * -g) * (((cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ g)⁻¹ *
          (A₁ ^ n * A₁ ^ (-g * (n : ℝ)))
      = A₁ ^ n * ((A₁ * A₂) ^ ((n : ℝ) * -g) * A₁ ^ (-g * (n : ℝ))) *
          (((cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ g)⁻¹ := by ring
    _ = A₁ ^ n * (((A₁ ^ 2 * A₂) ^ ((n : ℝ) * g))⁻¹ *
          (((cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ g)⁻¹) := by rw [hpow]; ring

/-- When `0 < B` and `2 ≤ B ^ n`, `singleStageExp A n B ≤ 1` for any `A ⊆ {k | 1 ≤ k}`. -/
theorem singleStageExp_le_one_of_two_le_pow {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {n : ℕ}
    {B : ℝ} (hB : 0 < B) (hpow : 2 ≤ B ^ n) : singleStageExp A n B ≤ 1 := by
  refine csInf_le (bddBelow_singleStageExpSet A n B) ⟨zero_le_one, ?_⟩
  have hle := singleStageSum_le_two_mul_rpow hA hB n le_rfl
  rw [neg_one_mul, Real.rpow_neg hB.le, Real.rpow_natCast,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hle
  exact hle.trans (ENNReal.ofReal_le_one.mpr ((mul_inv_le_iff₀ (pow_pos hB n)).mpr (by linarith)))

/-- When `0 < A₁` and `2 ≤ A₁ ^ n`, `singleTruncStageExp n M A₁ ≤ 1`. -/
theorem singleTruncStageExp_le_one_of_two_le_pow (M : ℕ) {n : ℕ} {A₁ : ℝ} (hA₁ : 0 < A₁)
    (hpow : 2 ≤ A₁ ^ n) : singleTruncStageExp n M A₁ ≤ 1 :=
  singleStageExp_le_one_of_two_le_pow (fun _ hk ↦ (Set.mem_Icc.mp hk).1) hA₁ hpow

/-- When `0 < B₁`, `0 < B₂`, and `2 ≤ B₁ ^ n`, `mixedStageExp A n B₁ B₂ ≤ 1` for any
`A ⊆ {k | 1 ≤ k}`. -/
theorem mixedStageExp_le_one_of_two_le_pow {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {n : ℕ}
    {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hpow : 2 ≤ B₁ ^ n) :
    mixedStageExp A n B₁ B₂ ≤ 1 := by
  refine csInf_le (bddBelow_mixedStageExpSet A n B₁ B₂) ⟨zero_le_one, ?_⟩
  rw [mixedStageSum_eq_mul_singleStageSum A B₁ hB₂, sub_self, zero_mul, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]
  have hle := singleStageSum_le_two_mul_rpow hA hB₁ n le_rfl
  rw [neg_one_mul, Real.rpow_neg hB₁.le, Real.rpow_natCast,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hle
  exact hle.trans (ENNReal.ofReal_le_one.mpr ((mul_inv_le_iff₀ (pow_pos hB₁ n)).mpr (by linarith)))

/-- When `0 < A₁`, `0 < A₂`, and `2 ≤ (A₁ * A₂) ^ n`,
`mixedTruncStageExp n M (A₁ * A₂) A₁ ≤ 1`. -/
theorem mixedTruncStageExp_le_one_of_two_le_pow (M : ℕ) {n : ℕ} {A₁ A₂ : ℝ} (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (hpow : 2 ≤ (A₁ * A₂) ^ n) :
    mixedTruncStageExp n M (A₁ * A₂) A₁ ≤ 1 :=
  mixedStageExp_le_one_of_two_le_pow (fun _ hk ↦ (Set.mem_Icc.mp hk).1)
    (mul_pos hA₁ hA₂) hA₁ hpow

/-- Exact ratio factorization of `mixedStageSum A (A₁ * A₂) A₁ n t` via `singleStageSum A A₁ n t`
for `0 < A₁` and `0 < A₂`. -/
theorem mixedStageSum_mul_self_factor (A : Set ℕ) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (n : ℕ) (t : ℝ) :
    mixedStageSum A (A₁ * A₂) A₁ n t =
      ENNReal.ofReal ((A₁ / (A₁ * A₂) ^ t) ^ n) * singleStageSum A A₁ n t := by
  have h12 : 0 < A₁ * A₂ := mul_pos hA₁ hA₂
  rw [mixedStageSum_eq_mul_one A h12 hA₁, singleStageSum_eq_mul_one A hA₁, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hA₁.le (Real.rpow_nonneg h12.le t)) n)]
  congr 2
  rw [div_pow, ← Real.rpow_natCast ((A₁ * A₂) ^ t) n, ← Real.rpow_mul h12.le, div_eq_mul_inv,
    ← Real.rpow_neg h12.le, show -(t * (n : ℝ)) = -t * (n : ℝ) by ring]
  have hA₁_comb : A₁ ^ n * A₁ ^ (-t * (n : ℝ)) = A₁ ^ ((1 - t) * (n : ℝ)) := by
    rw [← Real.rpow_natCast A₁ n, ← Real.rpow_add hA₁]; congr 1; ring
  calc (A₁ * A₂) ^ (-t * (n : ℝ)) * A₁ ^ ((1 - t) * (n : ℝ))
      = (A₁ * A₂) ^ (-t * (n : ℝ)) * (A₁ ^ n * A₁ ^ (-t * (n : ℝ))) := by rw [hA₁_comb]
    _ = A₁ ^ n * (A₁ * A₂) ^ (-t * (n : ℝ)) * A₁ ^ (-t * (n : ℝ)) := by ring

/-- Exact evaluation of `mixedStageSum (Set.Icc 1 M) (A₁ * A₂) A₁ n` at
`singleTruncStageExp n M A₁` (`1 ≤ M`, `1 < A₁`, `0 < A₂`). -/
theorem mixedStageSum_at_singleTruncStageExp (n : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 0 < A₂) :
    mixedStageSum (Set.Icc 1 M) (A₁ * A₂) A₁ n (singleTruncStageExp n M A₁) =
      ENNReal.ofReal ((A₁ / (A₁ * A₂) ^ (singleTruncStageExp n M A₁)) ^ n) := by
  rw [mixedStageSum_mul_self_factor _ (zero_lt_one.trans hA₁) hA₂,
    singleStageSum_singleTruncStageExp_eq_one n hM hA₁, mul_one]

/-- Exact comparison equivalence between `singleTruncStageExp n M A₁` and
`mixedTruncStageExp n M (A₁ * A₂) A₁` (`1 ≤ n`, `1 ≤ M`, `1 < A₁`, `0 < A₂`, `1 < A₁ * A₂`):
`singleTruncStageExp n M A₁ ≤ mixedTruncStageExp n M (A₁ * A₂) A₁ ↔
  (A₁ * A₂) ^ (singleTruncStageExp n M A₁) ≤ A₁`. -/
theorem singleTruncStageExp_le_mixedTruncStageExp_iff {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 0 < A₂) (hA₁₂ : 1 < A₁ * A₂) :
    singleTruncStageExp n M A₁ ≤ mixedTruncStageExp n M (A₁ * A₂) A₁ ↔
      (A₁ * A₂) ^ (singleTruncStageExp n M A₁) ≤ A₁ := by
  have h12_pos : 0 < A₁ * A₂ := zero_lt_one.trans hA₁₂
  have hA₁_pos : 0 < A₁ := zero_lt_one.trans hA₁
  have hanti := strictAnti_mixedStageSum_Icc hn hM h12_pos hA₁_pos
    (one_lt_mul_of_lt_of_le hA₁₂ hA₁.le)
  rw [← hanti.le_iff_ge,
    mixedStageSum_mixedTruncStageExp_eq_one n hM h12_pos hA₁.le
      (one_lt_mul_of_lt_of_le hA₁₂ hA₁.le),
    mixedStageSum_at_singleTruncStageExp n hM hA₁ hA₂, ENNReal.one_le_ofReal]
  have hdiv_pos : 0 < A₁ / (A₁ * A₂) ^ (singleTruncStageExp n M A₁) :=
    div_pos hA₁_pos (Real.rpow_pos_of_pos h12_pos _)
  have hpow_iff : 1 ≤ (A₁ / (A₁ * A₂) ^ (singleTruncStageExp n M A₁)) ^ n ↔
      1 ≤ A₁ / (A₁ * A₂) ^ (singleTruncStageExp n M A₁) :=
    ⟨fun h ↦ by
      by_contra hlt
      exact not_lt_of_ge h (pow_lt_one₀ hdiv_pos.le (not_le.mp hlt) (by omega)),
     fun h ↦ one_le_pow₀ h⟩
  rw [hpow_iff, one_le_div (Real.rpow_pos_of_pos h12_pos _)]

/-- Reverse comparison equivalence (`1 ≤ n`, `1 ≤ M`, `1 < A₁`, `0 < A₂`, `1 < A₁ * A₂`):
`mixedTruncStageExp n M (A₁ * A₂) A₁ ≤ singleTruncStageExp n M A₁ ↔
  A₁ ≤ (A₁ * A₂) ^ (mixedTruncStageExp n M (A₁ * A₂) A₁)`. -/
theorem mixedTruncStageExp_le_singleTruncStageExp_iff {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 0 < A₂) (hA₁₂ : 1 < A₁ * A₂) :
    mixedTruncStageExp n M (A₁ * A₂) A₁ ≤ singleTruncStageExp n M A₁ ↔
      A₁ ≤ (A₁ * A₂) ^ (mixedTruncStageExp n M (A₁ * A₂) A₁) := by
  let g := mixedTruncStageExp n M (A₁ * A₂) A₁
  have h12_pos : 0 < A₁ * A₂ := zero_lt_one.trans hA₁₂
  have hA₁_pos : 0 < A₁ := zero_lt_one.trans hA₁
  have hg1 := mixedStageSum_mixedTruncStageExp_eq_one n hM h12_pos hA₁.le
    (one_lt_mul_of_lt_of_le hA₁₂ hA₁.le)
  rw [show mixedTruncStageExp n M (A₁ * A₂) A₁ = g from rfl,
    mixedStageSum_mul_self_factor _ hA₁_pos hA₂ n g] at hg1
  have hanti := strictAnti_singleStageSum_Icc hn hM hA₁
  rw [show mixedTruncStageExp n M (A₁ * A₂) A₁ = g from rfl, ← hanti.le_iff_ge,
    singleStageSum_singleTruncStageExp_eq_one n hM hA₁]
  have hinv : 1 ≤ singleStageSum (Set.Icc 1 M) A₁ n g ↔
      ENNReal.ofReal ((A₁ / (A₁ * A₂) ^ g) ^ n) ≤ 1 := by
    constructor <;> intro h
    · have hmul := mul_le_mul_right h (ENNReal.ofReal ((A₁ / (A₁ * A₂) ^ g) ^ n))
      rwa [mul_one, hg1] at hmul
    · calc (1 : ℝ≥0∞)
          = ENNReal.ofReal ((A₁ / (A₁ * A₂) ^ g) ^ n) * singleStageSum (Set.Icc 1 M) A₁ n g :=
            hg1.symm
        _ ≤ 1 * singleStageSum (Set.Icc 1 M) A₁ n g := mul_le_mul_left h _
        _ = singleStageSum (Set.Icc 1 M) A₁ n g := one_mul _
  rw [hinv, ENNReal.ofReal_le_one]
  have hdiv_pos : 0 < A₁ / (A₁ * A₂) ^ g := div_pos hA₁_pos (Real.rpow_pos_of_pos h12_pos g)
  have hpow_iff : (A₁ / (A₁ * A₂) ^ g) ^ n ≤ 1 ↔ A₁ / (A₁ * A₂) ^ g ≤ 1 :=
    ⟨fun h ↦ by
      by_contra hgt
      exact not_lt_of_ge h (one_lt_pow₀ (not_le.mp hgt) (by omega)),
     fun h ↦ pow_le_one₀ hdiv_pos.le h⟩
  rw [hpow_iff, div_le_one (Real.rpow_pos_of_pos h12_pos g)]

/-- Forward implication `mixedTruncStageExp n M (A₁ * A₂) A₁ ≤ singleTruncStageExp n M A₁ →
A₁ ≤ (A₁ * A₂) ^ (mixedTruncStageExp n M (A₁ * A₂) A₁)` (`1 ≤ n`, `1 ≤ M`, `1 < A₁`, `0 < A₂`,
`1 < A₁ * A₂`). -/
theorem le_rpow_mixedTruncStageExp_of_le {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 0 < A₂) (hA₁₂ : 1 < A₁ * A₂)
    (hle : mixedTruncStageExp n M (A₁ * A₂) A₁ ≤ singleTruncStageExp n M A₁) :
    A₁ ≤ (A₁ * A₂) ^ (mixedTruncStageExp n M (A₁ * A₂) A₁) :=
  (mixedTruncStageExp_le_singleTruncStageExp_iff hn hM hA₁ hA₂ hA₁₂).mp hle

end CriticalExponentsDefs

end Papers.arxiv_2208_09091
