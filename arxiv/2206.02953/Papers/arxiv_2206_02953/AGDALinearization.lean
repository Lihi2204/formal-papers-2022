module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.UsefulLemmas

import Mathlib.Algebra.Order.Chebyshev

/-!
# AGDA Epoch-Level Linearization and Without-Replacement Noise Bounds

Epoch-level linearization and both random-reshuffling (in-expectation) and arbitrary-shuffling
(uniform deterministic) residual noise bounds for the alternating `x`-pass and `y`-pass of AGDA
in `arXiv:2206.02953`.

## Main declarations

- **Partial-gradient Lipschitz & elementary bounds**:
  `lipschitzWith_gx_of_isComponentSmooth`, `lipschitzWith_gy_of_isComponentSmooth`,
  `exp_two_fifths_le_three_halves`, `exp_one_fifth_le_four_thirds`, `exp_one_fifth_le_sqrt_two`,
  `sum_sqrt_range_le`.
- **Step 1 — AGDA epoch linearization (`x`-pass and `y`-pass)**:
  `agdaXResidual`, `agdaXResidual_def`, `agdaXEpoch_eq_linearized`,
  `agdaYResidual`, `agdaYResidual_def`, `agdaYEpoch_eq_linearized`,
  `norm_agdaXResidual_le`, `norm_agdaYResidual_le`.
- **Step 2 — AGDA-RR expected residual bounds**:
  `unifExpect_norm_agdaXResidual_le`, `unifExpect_norm_sq_agdaXResidual_le`,
  `unifExpect_norm_agdaYResidual_le`, `unifExpect_norm_sq_agdaYResidual_le`.
- **Step 2 — AGDA-AS deterministic residual bounds**:
  `norm_agdaXResidual_as_le`, `norm_sq_agdaXResidual_as_le`,
  `norm_agdaYResidual_as_le`, `norm_sq_agdaYResidual_as_le`.

## Source correspondence

From `arXiv:2206.02953` (`supplement.tex`, Sections E.2 & E.3, Steps 1 & 2):

- , ,
  , :
  `agdaXResidual`, `agdaYResidual`, `agdaXEpoch_eq_linearized`, `agdaYEpoch_eq_linearized`.
- , :
  `norm_agdaXResidual_le`, `norm_agdaYResidual_le`.
- , ,
  , :
  `unifExpect_norm_agdaXResidual_le`, `unifExpect_norm_sq_agdaXResidual_le`,
  `unifExpect_norm_agdaYResidual_le`, `unifExpect_norm_sq_agdaYResidual_le`.
- , ,
  , :
  `norm_agdaXResidual_as_le`, `norm_sq_agdaXResidual_as_le`,
  `norm_agdaYResidual_as_le`, `norm_sq_agdaYResidual_as_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Papers.arxiv_2206_02953

/-! ### Partial-Gradient Lipschitz Properties and Elementary Numerical Bounds -/

section PartialLipschitz

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Component `l`-smoothness implies that each partial `x`-gradient `x ↦ gx i (x, y)` is
`l`-Lipschitz for every fixed `y : E₂`. -/
theorem lipschitzWith_gx_of_isComponentSmooth {n : ℕ} {l : ℝ≥0}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (h : IsComponentSmooth (l : ℝ) f gx gy) (i : Fin n) (y : E₂) :
    LipschitzWith l (fun x : E₁ ↦ gx i (WithLp.toLp 2 (x, y))) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x₁ x₂
  have hlip := (h i).lipschitz (WithLp.toLp 2 (x₁, y)) (WithLp.toLp 2 (x₂, y))
  have hfst : ‖gx i (WithLp.toLp 2 (x₁, y)) - gx i (WithLp.toLp 2 (x₂, y))‖ ≤
      ‖WithLp.toLp 2 (gx i (WithLp.toLp 2 (x₁, y)), gy i (WithLp.toLp 2 (x₁, y))) -
        WithLp.toLp 2 (gx i (WithLp.toLp 2 (x₂, y)), gy i (WithLp.toLp 2 (x₂, y)))‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith [sq_nonneg ‖gy i (WithLp.toLp 2 (x₁, y)) - gy i (WithLp.toLp 2 (x₂, y))‖]
  have hdom : ‖WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)‖ = ‖x₁ - x₂‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [hdom] at hlip
  exact hfst.trans hlip

/-- Component `l`-smoothness implies that each partial `y`-gradient `y ↦ gy i (x, y)` is
`l`-Lipschitz for every fixed `x : E₁`. -/
theorem lipschitzWith_gy_of_isComponentSmooth {n : ℕ} {l : ℝ≥0}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (h : IsComponentSmooth (l : ℝ) f gx gy) (i : Fin n) (x : E₁) :
    LipschitzWith l (fun y : E₂ ↦ gy i (WithLp.toLp 2 (x, y))) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro y₁ y₂
  have hlip := (h i).lipschitz (WithLp.toLp 2 (x, y₁)) (WithLp.toLp 2 (x, y₂))
  have hsnd : ‖gy i (WithLp.toLp 2 (x, y₁)) - gy i (WithLp.toLp 2 (x, y₂))‖ ≤
      ‖WithLp.toLp 2 (gx i (WithLp.toLp 2 (x, y₁)), gy i (WithLp.toLp 2 (x, y₁))) -
        WithLp.toLp 2 (gx i (WithLp.toLp 2 (x, y₂)), gy i (WithLp.toLp 2 (x, y₂)))‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith [sq_nonneg ‖gx i (WithLp.toLp 2 (x, y₁)) - gx i (WithLp.toLp 2 (x, y₂))‖]
  have hdom : ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂)‖ = ‖y₁ - y₂‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [hdom] at hlip
  exact hsnd.trans hlip

end PartialLipschitz

section ElementaryBounds

/-- Numerical bound `exp (2 / 5) ≤ 3 / 2`. -/
theorem exp_two_fifths_le_three_halves : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have hq := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by omega)
  rw [abs_le] at hq
  have hsum : ∑ m ∈ Finset.range 3, (2 / 5 : ℝ) ^ m / (m.factorial : ℝ) = 37 / 25 := by
    simp [Finset.sum_range_succ]
    norm_num
  have hrem :
      |(2 / 5 : ℝ)| ^ 3 * (((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℕ))) =
        16 / 1125 := by
    norm_num [Nat.factorial]
  linarith [hq.2, hsum, hrem]

/-- Numerical bound `exp (1 / 5) ≤ 4 / 3`. -/
theorem exp_one_fifth_le_four_thirds : Real.exp (1 / 5 : ℝ) ≤ 4 / 3 := by
  refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
  have hsq : Real.exp (1 / 5 : ℝ) ^ 2 = Real.exp (2 / 5 : ℝ) := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [hsq]
  linarith [exp_two_fifths_le_three_halves]

/-- Numerical bound `exp (1 / 5) ≤ √2`. -/
theorem exp_one_fifth_le_sqrt_two : Real.exp (1 / 5 : ℝ) ≤ Real.sqrt 2 := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : Real.exp (1 / 5 : ℝ) ^ 2 = Real.exp (2 / 5 : ℝ) := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [hsq]
  linarith [exp_two_fifths_le_three_halves]

/-- Integral comparison bound `∑_{i < n} √i ≤ (2 / 3) n √n` for every `n : ℕ`. -/
theorem sum_sqrt_range_le (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.sqrt (i : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep :
        (2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) ≤
          (2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk1 : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg (k + 1)
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      have hlhs :
          ((2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ)) ^ 2 =
            ((2 * (k : ℝ) + 3) / 3) ^ 2 * (k : ℝ) := by
        calc ((2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ)) ^ 2
            = (((2 * (k : ℝ) + 3) / 3) * Real.sqrt (k : ℝ)) ^ 2 := by ring
          _ = ((2 * (k : ℝ) + 3) / 3) ^ 2 * Real.sqrt (k : ℝ) ^ 2 := mul_pow _ _ 2
          _ = ((2 * (k : ℝ) + 3) / 3) ^ 2 * (k : ℝ) := by rw [Real.sq_sqrt hk]
      have hrhs :
          ((2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 =
            ((2 * ((k + 1 : ℕ) : ℝ)) / 3) ^ 2 * ((k + 1 : ℕ) : ℝ) := by
        calc ((2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2
            = (((2 * ((k + 1 : ℕ) : ℝ)) / 3) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
          _ = ((2 * ((k + 1 : ℕ) : ℝ)) / 3) ^ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 :=
              mul_pow _ _ 2
          _ = ((2 * ((k + 1 : ℕ) : ℝ)) / 3) ^ 2 * ((k + 1 : ℕ) : ℝ) := by
              rw [Real.sq_sqrt hk1]
      rw [hlhs, hrhs]
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]
    linarith

private theorem sum_fin_succ_cast {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) = ((n : ℝ) - 1) * (n : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  rw [Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ))]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_fin_sqrt_succ_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (n - 1), Real.sqrt ((i.1 + 1 : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have heq :
      ∑ i : Fin (m + 1 - 1), Real.sqrt ((i.1 + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.range (m + 1), Real.sqrt (k : ℝ) := by
    rw [Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Real.sqrt ((i + 1 : ℕ) : ℝ)),
      Finset.sum_range_succ']
    simp
  rw [heq]
  exact sum_sqrt_range_le (m + 1)

private theorem unifExpect_sq_ge_sq_unifExpect {Ω : Type*} [Finite Ω] [Nonempty Ω]
    (f : Ω → ℝ) : (unifExpect f) ^ 2 ≤ unifExpect (fun ω ↦ (f ω) ^ 2) := by
  set c : ℝ := unifExpect f
  have hnonneg : 0 ≤ unifExpect (fun ω ↦ (f ω - c) ^ 2) := by
    have h0 : unifExpect (fun _ : Ω ↦ (0 : ℝ)) ≤ unifExpect (fun ω ↦ (f ω - c) ^ 2) :=
      unifExpect_mono fun ω ↦ sq_nonneg (f ω - c)
    simpa [unifExpect_const] using h0
  have hexpand :
      unifExpect (fun ω ↦ (f ω - c) ^ 2) =
        unifExpect (fun ω ↦ (f ω) ^ 2) - 2 * c * unifExpect f + c ^ 2 := by
    have hfun :
        (fun ω ↦ (f ω - c) ^ 2) =
          fun ω ↦ (f ω) ^ 2 + ((-2 * c) * f ω + c ^ 2) := funext fun ω ↦ by ring
    rw [hfun, unifExpect_add, unifExpect_add, unifExpect_const_mul, unifExpect_const]
    ring
  rw [hexpand] at hnonneg
  change 0 ≤ unifExpect (fun ω ↦ (f ω) ^ 2) - 2 * c * c + c ^ 2 at hnonneg
  linarith

private theorem unifExpect_le_sqrt_unifExpect_sq {Ω : Type*} [Finite Ω] [Nonempty Ω]
    (f : Ω → ℝ) : unifExpect f ≤ Real.sqrt (unifExpect (fun ω ↦ (f ω) ^ 2)) :=
  Real.le_sqrt_of_sq_le (unifExpect_sq_ge_sq_unifExpect f)

end ElementaryBounds

/-! ### Step 1: Canonical AGDA Residuals and Linearized Epoch Updates -/

section AgdaResidualDefs

section AgdaXResidualDef

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]

/-- Canonical deterministic epoch residual `r_k` for the AGDA `x`-pass, defined directly from
`agdaXEpoch` so that `agdaXEpoch = x₀ - (n α) • avgGradX + α² • agdaXResidual` for `α ≠ 0`. -/
noncomputable def agdaXResidual {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (α : ℝ)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) : E₁ :=
  (α ^ 2)⁻¹ •
    (agdaXEpoch gx α τ x₀ y₀ - x₀ + ((n : ℝ) * α) • avgGradX gx (WithLp.toLp 2 (x₀, y₀)))

/-- Definitional equality for `agdaXResidual`. -/
theorem agdaXResidual_def {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (α : ℝ)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) :
    agdaXResidual gx α τ x₀ y₀ =
      (α ^ 2)⁻¹ •
        (agdaXEpoch gx α τ x₀ y₀ - x₀ + ((n : ℝ) * α) • avgGradX gx (WithLp.toLp 2 (x₀, y₀))) :=
  rfl

/-- Linearized epoch update for the AGDA `x`-pass:
for `α ≠ 0`, `agdaXEpoch gx α τ x₀ y₀ = x₀ - (n α) • avgGradX gx (x₀, y₀) + α² • r_k`. -/
theorem agdaXEpoch_eq_linearized {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁)
    {α : ℝ} (hα : α ≠ 0) (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) :
    agdaXEpoch gx α τ x₀ y₀ =
      x₀ - ((n : ℝ) * α) • avgGradX gx (WithLp.toLp 2 (x₀, y₀)) +
        (α ^ 2) • agdaXResidual gx α τ x₀ y₀ := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  rw [agdaXResidual_def, smul_smul, mul_inv_cancel₀ hα2, one_smul]
  abel

end AgdaXResidualDef

section AgdaYResidualDef

variable {E₁ E₂ : Type*} [AddCommGroup E₂] [Module ℝ E₂]

/-- Canonical deterministic epoch residual `s_k` for the AGDA `y`-pass, defined directly from
`agdaYEpoch` so that `agdaYEpoch = y₀ + (n β) • avgGradY + β² • agdaYResidual` for `β ≠ 0`. -/
noncomputable def agdaYResidual {n : ℕ} (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (β : ℝ)
    (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) : E₂ :=
  (β ^ 2)⁻¹ •
    (agdaYEpoch gy β π x₁ y₀ - y₀ - ((n : ℝ) * β) • avgGradY gy (WithLp.toLp 2 (x₁, y₀)))

/-- Definitional equality for `agdaYResidual`. -/
theorem agdaYResidual_def {n : ℕ} (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (β : ℝ)
    (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) :
    agdaYResidual gy β π x₁ y₀ =
      (β ^ 2)⁻¹ •
        (agdaYEpoch gy β π x₁ y₀ - y₀ - ((n : ℝ) * β) • avgGradY gy (WithLp.toLp 2 (x₁, y₀))) :=
  rfl

/-- Linearized epoch update for the AGDA `y`-pass:
for `β ≠ 0`, `agdaYEpoch gy β π x₁ y₀ = y₀ + (n β) • avgGradY gy (x₁, y₀) + β² • s_k`. -/
theorem agdaYEpoch_eq_linearized {n : ℕ} (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂)
    {β : ℝ} (hβ : β ≠ 0) (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) :
    agdaYEpoch gy β π x₁ y₀ =
      y₀ + ((n : ℝ) * β) • avgGradY gy (WithLp.toLp 2 (x₁, y₀)) +
        (β ^ 2) • agdaYResidual gy β π x₁ y₀ := by
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  rw [agdaYResidual_def, smul_smul, mul_inv_cancel₀ hβ2, one_smul]
  abel

end AgdaYResidualDef

end AgdaResidualDefs

section GenericLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generic Step 1 residual norm bound for a single without-replacement pass
`u (i + 1) = u i + c • g (τ i) (u i)` with `l`-Lipschitz component maps `g i`, covering both
the `x`-pass (`c = -α`) and `y`-pass (`c = β`). -/
private theorem norm_worStepResidual_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {g : Fin n → E → E}
    (hg : ∀ i : Fin n, LipschitzWith l (g i)) {c : ℝ} (hc : c ≠ 0)
    (hcl : (n : ℝ) * |c| * (l : ℝ) ≤ 1 / 5) (τ : Equiv.Perm (Fin n)) (u₀ : E) (u : ℕ → E)
    (hu0 : u 0 = u₀)
    (hustep : ∀ (i : ℕ) (hi : i < n), u (i + 1) = u i + c • g (τ ⟨i, hi⟩) (u i)) :
    ‖(c ^ 2)⁻¹ • (u n - u₀ - ((n : ℝ) * c) • ((n : ℝ)⁻¹ • ∑ k : Fin n, g k u₀))‖ ≤
      (l : ℝ) * Real.exp (1 / 5) *
        ((n : ℝ) ^ 2 / 2 * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, g k u₀‖ +
          ∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1),
              (g (τ (Fin.castLE (by omega) j)) u₀ - (n : ℝ)⁻¹ • ∑ k : Fin n, g k u₀)‖) := by
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, g k u₀
  have hex_lin : ∀ t : ℕ, ∃ H : E →L[ℝ] E,
      ‖H‖ ≤ l ∧ ∀ ht : t < n, g (τ ⟨t, ht⟩) (u t) - g (τ ⟨t, ht⟩) u₀ = H (u t - u₀) := by
    intro t
    by_cases ht : t < n
    · obtain ⟨H, hHnorm, hHeq⟩ := exists_linearization_of_lipschitz (hg (τ ⟨t, ht⟩)) (u t) u₀
      exact ⟨H, hHnorm, fun _ ↦ hHeq⟩
    · exact ⟨0, by simp, fun h ↦ absurd h ht⟩
  choose H hHnorm hHeq using hex_lin
  let M : ℕ → E →L[ℝ] E := fun t ↦ ContinuousLinearMap.id ℝ E + c • H t
  let b : ℕ → E := fun j ↦ if h : j < n then g (τ ⟨j, h⟩) u₀ else 0
  have hunroll : ∀ i : ℕ, i ≤ n →
      u i - u₀ = c • ∑ j ∈ Finset.range i, revProd M (j + 1) i (b j) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hu0]
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < n := by omega
      have hlin := hHeq k hk_lt
      have hgk : g (τ ⟨k, hk_lt⟩) (u k) = b k + H k (u k - u₀) := by
        simp only [b, hk_lt, ↓reduceDIte]
        rw [← hlin]
        abel
      have hstep : u (k + 1) - u₀ = M k (u k - u₀) + c • b k := by
        rw [hustep k hk_lt, hgk]
        simp only [M, add_apply, ContinuousLinearMap.id_apply, smul_apply, smul_add]
        abel
      rw [hstep, ih (by omega), map_smul, map_sum, Finset.sum_range_succ, smul_add]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
        rw [revProd_succ_right M hjk, ContinuousLinearMap.comp_apply]
      · rw [revProd_self, ContinuousLinearMap.id_apply]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsum_b : ∑ j ∈ Finset.range n, b j = (n : ℝ) • m := by
    rw [← Fin.sum_univ_eq_sum_range b]
    have hb_fin : ∀ j : Fin n, b j.1 = g (τ j) u₀ := fun j ↦ by simp [b, j.2]
    rw [Finset.sum_congr rfl fun j _ ↦ hb_fin j, Equiv.sum_comp τ (fun k ↦ g k u₀)]
    simp only [m, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  let R : E := ∑ i ∈ Finset.range (n - 1),
    revProd M (i + 2) n (H (i + 1) (∑ j ∈ Finset.range (i + 1), b j))
  have hres_eq : (c ^ 2)⁻¹ • (u n - u₀ - ((n : ℝ) * c) • m) = R := by
    have hun := hunroll n le_rfl
    have hsbp := sum_revProd_add_smul_eq H b c n
    have hdiff : u n - u₀ - ((n : ℝ) * c) • m = (c ^ 2) • R := by
      rw [hun]
      change c • ∑ j ∈ Finset.range n,
          revProd (fun t ↦ ContinuousLinearMap.id ℝ E + c • H t) (j + 1) n (b j) -
          ((n : ℝ) * c) • m = (c ^ 2) • R
      rw [hsbp, hsum_b, smul_add]
      change c • (n : ℝ) • m + c • c • R - ((n : ℝ) * c) • m = (c ^ 2) • R
      rw [smul_smul c (n : ℝ) m, smul_smul c c R, mul_comm c (n : ℝ), ← sq]
      abel
    rw [hdiff, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]
  rw [hres_eq]
  have hM_norm : ∀ t : ℕ, ‖M t‖ ≤ 1 + |c| * (l : ℝ) := fun t ↦ by
    calc ‖ContinuousLinearMap.id ℝ E + c • H t‖
        ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖c • H t‖ := norm_add_le _ _
      _ ≤ 1 + |c| * ‖H t‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add ContinuousLinearMap.norm_id_le le_rfl
      _ ≤ 1 + |c| * (l : ℝ) := by
          gcongr
          exact hHnorm t
  have hexp_bound : ∀ i : ℕ, ‖revProd M (i + 2) n‖ ≤ Real.exp (1 / 5) := fun i ↦ by
    have hpow : ‖revProd M (i + 2) n‖ ≤ (1 + |c| * (l : ℝ)) ^ (n - (i + 2)) :=
      revProd_norm_le_pow fun t _ _ ↦ hM_norm t
    have hbase : 1 ≤ 1 + |c| * (l : ℝ) := by
      linarith [mul_nonneg (abs_nonneg c) l.coe_nonneg]
    have hle_n : (1 + |c| * (l : ℝ)) ^ (n - (i + 2)) ≤ (1 + |c| * (l : ℝ)) ^ n :=
      pow_le_pow_right₀ hbase (Nat.sub_le n (i + 2))
    have h1 : 1 + |c| * (l : ℝ) ≤ Real.exp (|c| * (l : ℝ)) := by
      linarith [Real.add_one_le_exp (|c| * (l : ℝ))]
    have h2 : (1 + |c| * (l : ℝ)) ^ n ≤ Real.exp ((n : ℝ) * |c| * (l : ℝ)) := by
      calc (1 + |c| * (l : ℝ)) ^ n
          ≤ Real.exp (|c| * (l : ℝ)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
        _ = Real.exp ((n : ℝ) * (|c| * (l : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp ((n : ℝ) * |c| * (l : ℝ)) := by rw [mul_assoc]
    exact (hpow.trans hle_n).trans (h2.trans (Real.exp_le_exp.2 hcl))
  have hR_le :
      ‖R‖ ≤ (l : ℝ) * Real.exp (1 / 5) *
        ∑ i ∈ Finset.range (n - 1), ‖∑ j ∈ Finset.range (i + 1), b j‖ := by
    calc ‖R‖
        ≤ ∑ i ∈ Finset.range (n - 1),
            ‖revProd M (i + 2) n (H (i + 1) (∑ j ∈ Finset.range (i + 1), b j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (n - 1),
            (l : ℝ) * Real.exp (1 / 5) * ‖∑ j ∈ Finset.range (i + 1), b j‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := (revProd M (i + 2) n).le_opNorm (H (i + 1) (∑ j ∈ Finset.range (i + 1), b j))
          have h2 := (H (i + 1)).le_opNorm (∑ j ∈ Finset.range (i + 1), b j)
          calc ‖revProd M (i + 2) n (H (i + 1) (∑ j ∈ Finset.range (i + 1), b j))‖
              ≤ ‖revProd M (i + 2) n‖ * (‖H (i + 1)‖ * ‖∑ j ∈ Finset.range (i + 1), b j‖) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
            _ ≤ Real.exp (1 / 5) * ((l : ℝ) * ‖∑ j ∈ Finset.range (i + 1), b j‖) := by
                have hH := hHnorm (i + 1)
                have hP := hexp_bound i
                gcongr
            _ = (l : ℝ) * Real.exp (1 / 5) * ‖∑ j ∈ Finset.range (i + 1), b j‖ := by ring
      _ = (l : ℝ) * Real.exp (1 / 5) *
            ∑ i ∈ Finset.range (n - 1), ‖∑ j ∈ Finset.range (i + 1), b j‖ := by
          rw [Finset.mul_sum]
  have hsum_split :
      ∑ i ∈ Finset.range (n - 1), ‖∑ j ∈ Finset.range (i + 1), b j‖ ≤
        (n : ℝ) ^ 2 / 2 * ‖m‖ +
          ∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1), (g (τ (Fin.castLE (by omega) j)) u₀ - m)‖ := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ‖∑ j ∈ Finset.range (i + 1), b j‖)]
    have hterm : ∀ i : Fin (n - 1),
        ‖∑ j ∈ Finset.range (i.1 + 1), b j‖ ≤
          ((i.1 + 1 : ℕ) : ℝ) * ‖m‖ +
            ‖∑ j : Fin (i.1 + 1), (g (τ (Fin.castLE (by omega) j)) u₀ - m)‖ := fun i ↦ by
      have hdecomp :
          ∑ j ∈ Finset.range (i.1 + 1), b j =
            ((i.1 + 1 : ℕ) : ℝ) • m +
              ∑ j : Fin (i.1 + 1), (g (τ (Fin.castLE (by omega) j)) u₀ - m) := by
        rw [← Fin.sum_univ_eq_sum_range b, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        have hbf : ∑ j : Fin (i.1 + 1), b j.1 =
            ∑ j : Fin (i.1 + 1), g (τ (Fin.castLE (by omega) j)) u₀ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : j.1 < n := by omega
          simp [b, hj, Fin.castLE]
        rw [hbf]
        abel
      rw [hdecomp]
      calc ‖((i.1 + 1 : ℕ) : ℝ) • m +
              ∑ j : Fin (i.1 + 1), (g (τ (Fin.castLE (by omega) j)) u₀ - m)‖
          ≤ ‖((i.1 + 1 : ℕ) : ℝ) • m‖ +
              ‖∑ j : Fin (i.1 + 1), (g (τ (Fin.castLE (by omega) j)) u₀ - m)‖ :=
            norm_add_le _ _
        _ = ((i.1 + 1 : ℕ) : ℝ) * ‖m‖ +
              ‖∑ j : Fin (i.1 + 1), (g (τ (Fin.castLE (by omega) j)) u₀ - m)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_fin_succ_cast hn] at hle
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hquad : ((n : ℝ) - 1) * (n : ℝ) / 2 ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
    have hmul : ((n : ℝ) - 1) * (n : ℝ) / 2 * ‖m‖ ≤ (n : ℝ) ^ 2 / 2 * ‖m‖ :=
      mul_le_mul_of_nonneg_right hquad (norm_nonneg m)
    linarith
  exact hR_le.trans (mul_le_mul_of_nonneg_left hsum_split (by positivity))

end GenericLinearization

section AgdaStep1Bounds

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Pointwise Step 1 norm bound on the AGDA `x`-pass residual, valid for every permutation `τ :
Equiv.Perm (Fin n)`. -/
theorem norm_agdaXResidual_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {α : ℝ} (hα : 0 < α) (hαl : (n : ℝ) * α * (l : ℝ) ≤ 1 / 5)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) :
    ‖agdaXResidual gx α τ x₀ y₀‖ ≤
      (l : ℝ) * Real.exp (1 / 5) *
        ((n : ℝ) ^ 2 / 2 * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ +
          ∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1),
              (gx (τ (Fin.castLE (by omega) j)) (WithLp.toLp 2 (x₀, y₀)) -
                avgGradX gx (WithLp.toLp 2 (x₀, y₀)))‖) := by
  have h := norm_worStepResidual_le (g := fun i x ↦ gx i (WithLp.toLp 2 (x, y₀))) (c := -α)
    hn (fun i ↦ lipschitzWith_gx_of_isComponentSmooth hcomp i y₀) (neg_ne_zero.2 hα.ne')
    (by rwa [abs_neg, abs_of_pos hα]) τ x₀ (agdaXInner gx α τ x₀ y₀) rfl
    (fun i hi ↦ by rw [agdaXInner_succ_of_lt _ _ _ _ _ hi, neg_smul, sub_eq_add_neg])
  have hres :
      ((-α) ^ 2)⁻¹ •
          (agdaXInner gx α τ x₀ y₀ n - x₀ -
            ((n : ℝ) * -α) • ((n : ℝ)⁻¹ • ∑ k : Fin n, gx k (WithLp.toLp 2 (x₀, y₀)))) =
        agdaXResidual gx α τ x₀ y₀ := by
    rw [agdaXResidual_def, agdaXEpoch_def, avgGradX_apply, neg_sq, mul_neg, neg_smul,
      sub_neg_eq_add]
  simpa only [hres, avgGradX_apply] using h

/-- Pointwise Step 1 norm bound on the AGDA `y`-pass residual, valid for every permutation `π :
Equiv.Perm (Fin n)`. -/
theorem norm_agdaYResidual_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {β : ℝ} (hβ : 0 < β) (hβl : (n : ℝ) * β * (l : ℝ) ≤ 1 / 5)
    (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) :
    ‖agdaYResidual gy β π x₁ y₀‖ ≤
      (l : ℝ) * Real.exp (1 / 5) *
        ((n : ℝ) ^ 2 / 2 * ‖avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ +
          ∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1),
              (gy (π (Fin.castLE (by omega) j)) (WithLp.toLp 2 (x₁, y₀)) -
                avgGradY gy (WithLp.toLp 2 (x₁, y₀)))‖) := by
  have h := norm_worStepResidual_le (g := fun i y ↦ gy i (WithLp.toLp 2 (x₁, y))) (c := β)
    hn (fun i ↦ lipschitzWith_gy_of_isComponentSmooth hcomp i x₁) hβ.ne'
    (by rwa [abs_of_pos hβ]) π y₀ (agdaYInner gy β π x₁ y₀) rfl
    (fun i hi ↦ agdaYInner_succ_of_lt _ _ _ _ _ hi)
  simpa only [agdaYResidual_def, agdaYEpoch_def, avgGradY_apply] using h

end AgdaStep1Bounds

/-! ### Step 2: Generic RR and AS Noise Bounds and AGDA Specializations -/

section GenericNoiseBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise squared-norm bound obtained from Step 1 via Young's and Cauchy–Schwarz
inequalities. -/
private theorem norm_sq_le_of_residual_bound {n : ℕ} (hn : 0 < n) {L : ℝ}
    (v : Fin n → E) {r : E} (τ : Equiv.Perm (Fin n))
    (hr : ‖r‖ ≤ L * Real.exp (1 / 5) *
      ((n : ℝ) ^ 2 / 2 * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ +
        ∑ i : Fin (n - 1),
          ‖∑ j : Fin (i.1 + 1),
            (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖)) :
    ‖r‖ ^ 2 ≤
      2 * L ^ 2 * Real.exp (2 / 5) *
        ((n : ℝ) ^ 4 / 4 * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ ^ 2 +
          ((n : ℝ) - 1) *
            ∑ i : Fin (n - 1),
              ‖∑ j : Fin (i.1 + 1),
                (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖ ^ 2) := by
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k
  set S : Fin (n - 1) → ℝ := fun i ↦
    ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖
  have hsq := pow_le_pow_left₀ (norm_nonneg r) hr 2
  have hexp_sq : Real.exp (1 / 5 : ℝ) ^ 2 = Real.exp (2 / 5 : ℝ) := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hcs : (∑ i : Fin (n - 1), S i) ^ 2 ≤ ((n : ℝ) - 1) * ∑ i : Fin (n - 1), (S i) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n - 1)))) (f := S)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one] using h1
  have hyoung :
      ((n : ℝ) ^ 2 / 2 * ‖m‖ + ∑ i : Fin (n - 1), S i) ^ 2 ≤
        2 * ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + (∑ i : Fin (n - 1), S i) ^ 2) := by
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 / 2 * ‖m‖ - ∑ i : Fin (n - 1), S i)]
  have hmid :
      ((n : ℝ) ^ 2 / 2 * ‖m‖ + ∑ i : Fin (n - 1), S i) ^ 2 ≤
        2 * ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + ((n : ℝ) - 1) * ∑ i : Fin (n - 1), (S i) ^ 2) := by
    linarith
  calc ‖r‖ ^ 2
      ≤ (L * Real.exp (1 / 5) * ((n : ℝ) ^ 2 / 2 * ‖m‖ + ∑ i : Fin (n - 1), S i)) ^ 2 := hsq
    _ = L ^ 2 * Real.exp (2 / 5) * ((n : ℝ) ^ 2 / 2 * ‖m‖ + ∑ i : Fin (n - 1), S i) ^ 2 := by
        rw [mul_pow, mul_pow, hexp_sq]
    _ ≤ L ^ 2 * Real.exp (2 / 5) *
          (2 * ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + ((n : ℝ) - 1) * ∑ i : Fin (n - 1), (S i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = 2 * L ^ 2 * Real.exp (2 / 5) *
          ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + ((n : ℝ) - 1) * ∑ i : Fin (n - 1), (S i) ^ 2) := by
        ring

/-- Deterministic AS prefix sum bound:
`(n - 1) ∑_{i=1}^{n-1} ‖∑_{j < i} (v (τ j) - m)‖² ≤ n⁴ σ² / 2`. -/
private theorem mul_sum_prefix_norm_sq_as_le {n : ℕ} (hn : 0 < n) {σ : ℝ} (v : Fin n → E)
    (τ : Equiv.Perm (Fin n))
    (hvar : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2 ≤ σ ^ 2) :
    ((n : ℝ) - 1) *
        ∑ i : Fin (n - 1),
          ‖∑ j : Fin (i.1 + 1),
            (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ r : Fin n, v r)‖ ^ 2 ≤
      (n : ℝ) ^ 4 * σ ^ 2 / 2 := by
  set m : E := (n : ℝ)⁻¹ • ∑ r : Fin n, v r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum_var : ∑ k : Fin n, ‖v k - m‖ ^ 2 ≤ (n : ℝ) * σ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvar hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  have hterm : ∀ i : Fin (n - 1),
      ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2 ≤
        ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) * σ ^ 2) := fun i ↦ by
    have htri :
        ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2 ≤
          (∑ j : Fin (i.1 + 1), ‖v (τ (Fin.castLE (by omega) j)) - m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hcs :
        (∑ j : Fin (i.1 + 1), ‖v (τ (Fin.castLE (by omega) j)) - m‖) ^ 2 ≤
          ((i.1 + 1 : ℕ) : ℝ) *
            ∑ j : Fin (i.1 + 1), ‖v (τ (Fin.castLE (by omega) j)) - m‖ ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (i.1 + 1))))
        (f := fun j : Fin (i.1 + 1) ↦ ‖v (τ (Fin.castLE (by omega) j)) - m‖)
      simpa only [Finset.card_univ, Fintype.card_fin] using h1
    have hsub :
        ∑ j : Fin (i.1 + 1), ‖v (τ (Fin.castLE (by omega) j)) - m‖ ^ 2 ≤
          ∑ k : Fin n, ‖v k - m‖ ^ 2 := by
      let φ : Fin (i.1 + 1) → Fin n := fun j ↦ τ (Fin.castLE (by omega) j)
      have hφ_inj : Function.Injective φ := τ.injective.comp (Fin.castLE_injective _)
      rw [← Finset.sum_image (f := fun k : Fin n ↦ ‖v k - m‖ ^ 2)
        (g := φ) (s := Finset.univ) (fun a _ b _ h ↦ hφ_inj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _
    exact (htri.trans hcs).trans
      (mul_le_mul_of_nonneg_left (hsub.trans hsum_var) (Nat.cast_nonneg _))
  have hsum_le :
      ∑ i : Fin (n - 1),
          ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2 ≤
        ((n : ℝ) - 1) * (n : ℝ) / 2 * ((n : ℝ) * σ ^ 2) := by
    calc ∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2
        ≤ ∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) * σ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ)) * ((n : ℝ) * σ ^ 2) := by
          rw [Finset.sum_mul]
      _ = ((n : ℝ) - 1) * (n : ℝ) / 2 * ((n : ℝ) * σ ^ 2) := by
          rw [sum_fin_succ_cast hn]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsq_le : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  calc ((n : ℝ) - 1) *
          ∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2
      ≤ ((n : ℝ) - 1) * (((n : ℝ) - 1) * (n : ℝ) / 2 * ((n : ℝ) * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le hn1
    _ = ((n : ℝ) - 1) ^ 2 * ((n : ℝ) ^ 2 * σ ^ 2 / 2) := by ring
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * σ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hsq_le (by positivity)
    _ = (n : ℝ) ^ 4 * σ ^ 2 / 2 := by ring

/-- Generic Step 2 expected-norm bound (AGDA-RR linear bound). -/
private theorem unifExpect_norm_le_of_residual_bound {n : ℕ} (hn : 0 < n) {L σ : ℝ} (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (v : Fin n → E) (R : Equiv.Perm (Fin n) → E)
    (hR : ∀ τ : Equiv.Perm (Fin n),
      ‖R τ‖ ≤ L * Real.exp (1 / 5) *
        ((n : ℝ) ^ 2 / 2 * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ +
          ∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1),
              (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖))
    (hvar : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2 ≤ σ ^ 2) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖R τ‖) ≤
      (2 * (n : ℝ) ^ 2 * L / 3) * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ +
        σ * L * (n : ℝ) * Real.sqrt (n : ℝ) := by
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k
  have h1 :
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖R τ‖) ≤
        L * Real.exp (1 / 5) *
          ((n : ℝ) ^ 2 / 2 * ‖m‖ +
            ∑ i : Fin (n - 1),
              unifExpect (fun τ : Equiv.Perm (Fin n) ↦
                ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖)) := by
    calc unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖R τ‖)
        ≤ unifExpect (fun τ : Equiv.Perm (Fin n) ↦
            L * Real.exp (1 / 5) *
              ((n : ℝ) ^ 2 / 2 * ‖m‖ +
                ∑ i : Fin (n - 1),
                  ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖)) :=
          unifExpect_mono hR
      _ = L * Real.exp (1 / 5) *
            ((n : ℝ) ^ 2 / 2 * ‖m‖ +
              ∑ i : Fin (n - 1),
                unifExpect (fun τ : Equiv.Perm (Fin n) ↦
                  ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖)) := by
          rw [unifExpect_const_mul, unifExpect_add, unifExpect_const, unifExpect_finset_sum]
  have hsum_exp :
      ∑ i : Fin (n - 1),
          unifExpect (fun τ : Equiv.Perm (Fin n) ↦
            ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖) ≤
        (2 / 3 : ℝ) * σ * (n : ℝ) * Real.sqrt (n : ℝ) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt
    · rw [Fin.sum_univ_zero]
      positivity
    · have hn2 : 2 ≤ n := by omega
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hterm : ∀ i : Fin (n - 1),
          unifExpect (fun τ : Equiv.Perm (Fin n) ↦
            ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖) ≤
            σ * Real.sqrt ((i.1 + 1 : ℕ) : ℝ) := fun i ↦ by
        have hjensen := unifExpect_le_sqrt_unifExpect_sq
          (fun τ : Equiv.Perm (Fin n) ↦
            ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖)
        have hwor := unifExpect_wor_partial_sum_norm_sq hn2 v (by omega : i.1 + 1 ≤ n)
        have hfrac : ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ((n : ℝ) - 1) ≤ 1 := by
          rw [div_le_one hn1_pos]
          have hi1 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.1
          linarith
        have hsq_le :
            unifExpect (fun τ : Equiv.Perm (Fin n) ↦
              ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2) ≤
              σ ^ 2 * ((i.1 + 1 : ℕ) : ℝ) := by
          rw [hwor]
          have hcoeff :
              ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ((n : ℝ) - 1) ≤
                ((i.1 + 1 : ℕ) : ℝ) := by
            calc ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ((n : ℝ) - 1)
                = ((i.1 + 1 : ℕ) : ℝ) * (((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ((n : ℝ) - 1)) := by
                  ring
              _ ≤ ((i.1 + 1 : ℕ) : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
              _ = ((i.1 + 1 : ℕ) : ℝ) := mul_one _
          have hvar_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - m‖ ^ 2 := by positivity
          calc ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ((n : ℝ) - 1) *
                ((n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - m‖ ^ 2)
              ≤ ((i.1 + 1 : ℕ) : ℝ) * σ ^ 2 :=
                mul_le_mul hcoeff hvar hvar_nonneg (Nat.cast_nonneg _)
            _ = σ ^ 2 * ((i.1 + 1 : ℕ) : ℝ) := mul_comm _ _
        calc unifExpect (fun τ : Equiv.Perm (Fin n) ↦
                ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖)
            ≤ Real.sqrt (unifExpect (fun τ : Equiv.Perm (Fin n) ↦
                ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2)) := hjensen
          _ ≤ Real.sqrt (σ ^ 2 * ((i.1 + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsq_le
          _ = σ * Real.sqrt ((i.1 + 1 : ℕ) : ℝ) := by
              rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]
      calc ∑ i : Fin (n - 1),
              unifExpect (fun τ : Equiv.Perm (Fin n) ↦
                ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖)
          ≤ ∑ i : Fin (n - 1), σ * Real.sqrt ((i.1 + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = σ * ∑ i : Fin (n - 1), Real.sqrt ((i.1 + 1 : ℕ) : ℝ) := by rw [Finset.mul_sum]
        _ ≤ σ * ((2 / 3 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_fin_sqrt_succ_le hn) hσ
        _ = (2 / 3 : ℝ) * σ * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
  have h2 :
      L * Real.exp (1 / 5) *
          ((n : ℝ) ^ 2 / 2 * ‖m‖ + (2 / 3 : ℝ) * σ * (n : ℝ) * Real.sqrt (n : ℝ)) ≤
        (2 * (n : ℝ) ^ 2 * L / 3) * ‖m‖ + σ * L * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hexp := exp_one_fifth_le_four_thirds
    have hcoeff : L * Real.exp (1 / 5) ≤ L * (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp hL
    have hnonneg :
        0 ≤ (n : ℝ) ^ 2 / 2 * ‖m‖ + (2 / 3 : ℝ) * σ * (n : ℝ) * Real.sqrt (n : ℝ) := by
      positivity
    have h3 :
        L * Real.exp (1 / 5) *
            ((n : ℝ) ^ 2 / 2 * ‖m‖ + (2 / 3 : ℝ) * σ * (n : ℝ) * Real.sqrt (n : ℝ)) ≤
          L * (4 / 3 : ℝ) *
            ((n : ℝ) ^ 2 / 2 * ‖m‖ + (2 / 3 : ℝ) * σ * (n : ℝ) * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff hnonneg
    have htail : 0 ≤ σ * L * (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
    linarith
  exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_exp) (by positivity)).trans h2)

/-- Generic Step 2 expected squared-norm bound (AGDA-RR quadratic bound). -/
private theorem unifExpect_norm_sq_le_of_residual_bound {n : ℕ} (hn : 0 < n) {L σ : ℝ}
    (v : Fin n → E) (R : Equiv.Perm (Fin n) → E)
    (hR : ∀ τ : Equiv.Perm (Fin n),
      ‖R τ‖ ≤ L * Real.exp (1 / 5) *
        ((n : ℝ) ^ 2 / 2 * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ +
          ∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1),
              (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖))
    (hvar : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2 ≤ σ ^ 2) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖R τ‖ ^ 2) ≤
      (3 * (n : ℝ) ^ 4 * L ^ 2 / 4) * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ ^ 2 +
        σ ^ 2 * L ^ 2 * (n : ℝ) ^ 3 / 2 := by
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k
  have h1 :
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖R τ‖ ^ 2) ≤
        2 * L ^ 2 * Real.exp (2 / 5) *
          ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 +
            ((n : ℝ) - 1) *
              ∑ i : Fin (n - 1),
                unifExpect (fun τ : Equiv.Perm (Fin n) ↦
                  ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2)) := by
    calc unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖R τ‖ ^ 2)
        ≤ unifExpect (fun τ : Equiv.Perm (Fin n) ↦
            2 * L ^ 2 * Real.exp (2 / 5) *
              ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 +
                ((n : ℝ) - 1) *
                  ∑ i : Fin (n - 1),
                    ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2)) :=
          unifExpect_mono fun τ ↦ norm_sq_le_of_residual_bound hn v τ (hR τ)
      _ = 2 * L ^ 2 * Real.exp (2 / 5) *
            ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 +
              ((n : ℝ) - 1) *
                ∑ i : Fin (n - 1),
                  unifExpect (fun τ : Equiv.Perm (Fin n) ↦
                    ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2)) := by
          rw [unifExpect_const_mul, unifExpect_add, unifExpect_const, unifExpect_const_mul,
            unifExpect_finset_sum]
  have hwor := sum_unifExpect_wor_partial_sum_norm_sq_le hn v
  have hsum_le :
      ((n : ℝ) - 1) *
          ∑ i : Fin (n - 1),
            unifExpect (fun τ : Equiv.Perm (Fin n) ↦
              ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2) ≤
        (n : ℝ) ^ 3 / 6 * σ ^ 2 := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hwor' :
        ∑ i : Fin (n - 1),
            unifExpect (fun τ : Equiv.Perm (Fin n) ↦
              ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2) ≤
          ((n : ℝ) * ((n : ℝ) + 1) / 6) * σ ^ 2 :=
      hwor.trans (mul_le_mul_of_nonneg_left hvar (by positivity))
    calc ((n : ℝ) - 1) *
            ∑ i : Fin (n - 1),
              unifExpect (fun τ : Equiv.Perm (Fin n) ↦
                ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2)
        ≤ ((n : ℝ) - 1) * (((n : ℝ) * ((n : ℝ) + 1) / 6) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hwor' hn1
      _ = ((n : ℝ) ^ 3 - (n : ℝ)) / 6 * σ ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 3 / 6 * σ ^ 2 := by
          have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [sq_nonneg σ]
  have hexp := exp_two_fifths_le_three_halves
  have hcoeff : 2 * L ^ 2 * Real.exp (2 / 5) ≤ 3 * L ^ 2 := by nlinarith [sq_nonneg L]
  have h2 :
      2 * L ^ 2 * Real.exp (2 / 5) * ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + (n : ℝ) ^ 3 / 6 * σ ^ 2) ≤
        (3 * (n : ℝ) ^ 4 * L ^ 2 / 4) * ‖m‖ ^ 2 + σ ^ 2 * L ^ 2 * (n : ℝ) ^ 3 / 2 := by
    calc 2 * L ^ 2 * Real.exp (2 / 5) * ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + (n : ℝ) ^ 3 / 6 * σ ^ 2)
        ≤ 3 * L ^ 2 * ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + (n : ℝ) ^ 3 / 6 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (3 * (n : ℝ) ^ 4 * L ^ 2 / 4) * ‖m‖ ^ 2 + σ ^ 2 * L ^ 2 * (n : ℝ) ^ 3 / 2 := by ring
  exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_le) (by positivity)).trans h2)

/-- Generic Step 2 uniform deterministic norm bound (AGDA-AS linear bound). -/
private theorem norm_as_le_of_residual_bound {n : ℕ} (hn : 0 < n) {L σ : ℝ} (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (v : Fin n → E) {r : E} (τ : Equiv.Perm (Fin n))
    (hr : ‖r‖ ≤ L * Real.exp (1 / 5) *
      ((n : ℝ) ^ 2 / 2 * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ +
        ∑ i : Fin (n - 1),
          ‖∑ j : Fin (i.1 + 1),
            (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖))
    (hvar : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2 ≤ σ ^ 2) :
    ‖r‖ ≤ (2 * (n : ℝ) ^ 2 * L / 3) * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ + σ * L * (n : ℝ) ^ 2 := by
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k
  have hprefix_sq :
      (∑ i : Fin (n - 1),
          ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖) ^ 2 ≤
        ((n : ℝ) ^ 2 * σ / Real.sqrt 2) ^ 2 := by
    have hcs :
        (∑ i : Fin (n - 1),
            ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖) ^ 2 ≤
          ((n : ℝ) - 1) *
            ∑ i : Fin (n - 1),
              ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n - 1))))
        (f := fun i : Fin (n - 1) ↦
          ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖)
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one] using h1
    have hdet := mul_sum_prefix_norm_sq_as_le hn v τ hvar
    have hrhs : ((n : ℝ) ^ 2 * σ / Real.sqrt 2) ^ 2 = (n : ℝ) ^ 4 * σ ^ 2 / 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hrhs]
    exact hcs.trans hdet
  have hprefix :
      ∑ i : Fin (n - 1), ‖∑ j : Fin (i.1 + 1), (v (τ (Fin.castLE (by omega) j)) - m)‖ ≤
        (n : ℝ) ^ 2 * σ / Real.sqrt 2 :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).1 hprefix_sq
  have hterm1 :
      L * Real.exp (1 / 5) * ((n : ℝ) ^ 2 / 2 * ‖m‖) ≤ (2 * (n : ℝ) ^ 2 * L / 3) * ‖m‖ := by
    have hcoeff : L * Real.exp (1 / 5) ≤ L * (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left exp_one_fifth_le_four_thirds hL
    calc L * Real.exp (1 / 5) * ((n : ℝ) ^ 2 / 2 * ‖m‖)
        ≤ L * (4 / 3 : ℝ) * ((n : ℝ) ^ 2 / 2 * ‖m‖) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (2 * (n : ℝ) ^ 2 * L / 3) * ‖m‖ := by ring
  have hterm2 :
      L * Real.exp (1 / 5) * ((n : ℝ) ^ 2 * σ / Real.sqrt 2) ≤ σ * L * (n : ℝ) ^ 2 := by
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hratio : Real.exp (1 / 5) / Real.sqrt 2 ≤ 1 :=
      (div_le_one hsqrt2).2 exp_one_fifth_le_sqrt_two
    calc L * Real.exp (1 / 5) * ((n : ℝ) ^ 2 * σ / Real.sqrt 2)
        = (Real.exp (1 / 5) / Real.sqrt 2) * (σ * L * (n : ℝ) ^ 2) := by ring
      _ ≤ 1 * (σ * L * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = σ * L * (n : ℝ) ^ 2 := one_mul _
  calc ‖r‖
      ≤ L * Real.exp (1 / 5) * ((n : ℝ) ^ 2 / 2 * ‖m‖ + (n : ℝ) ^ 2 * σ / Real.sqrt 2) :=
        hr.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hprefix) (by positivity))
    _ = L * Real.exp (1 / 5) * ((n : ℝ) ^ 2 / 2 * ‖m‖) +
          L * Real.exp (1 / 5) * ((n : ℝ) ^ 2 * σ / Real.sqrt 2) := mul_add _ _ _
    _ ≤ (2 * (n : ℝ) ^ 2 * L / 3) * ‖m‖ + σ * L * (n : ℝ) ^ 2 := add_le_add hterm1 hterm2

/-- Generic Step 2 uniform deterministic squared-norm bound (AGDA-AS quadratic bound). -/
private theorem norm_sq_as_le_of_residual_bound {n : ℕ} (hn : 0 < n) {L σ : ℝ}
    (v : Fin n → E) {r : E} (τ : Equiv.Perm (Fin n))
    (hr : ‖r‖ ≤ L * Real.exp (1 / 5) *
      ((n : ℝ) ^ 2 / 2 * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ +
        ∑ i : Fin (n - 1),
          ‖∑ j : Fin (i.1 + 1),
            (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖))
    (hvar : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2 ≤ σ ^ 2) :
    ‖r‖ ^ 2 ≤
      (3 * (n : ℝ) ^ 4 * L ^ 2 / 4) * ‖(n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ ^ 2 +
        3 * σ ^ 2 * L ^ 2 * (n : ℝ) ^ 4 / 2 := by
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k
  have hsq := norm_sq_le_of_residual_bound hn v τ hr
  have hdet := mul_sum_prefix_norm_sq_as_le hn v τ hvar
  have hcoeff : 2 * L ^ 2 * Real.exp (2 / 5) ≤ 3 * L ^ 2 := by
    nlinarith [exp_two_fifths_le_three_halves, sq_nonneg L]
  calc ‖r‖ ^ 2
      ≤ 2 * L ^ 2 * Real.exp (2 / 5) * ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + (n : ℝ) ^ 4 * σ ^ 2 / 2) :=
        hsq.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdet) (by positivity))
    _ ≤ 3 * L ^ 2 * ((n : ℝ) ^ 4 / 4 * ‖m‖ ^ 2 + (n : ℝ) ^ 4 * σ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (3 * (n : ℝ) ^ 4 * L ^ 2 / 4) * ‖m‖ ^ 2 + 3 * σ ^ 2 * L ^ 2 * (n : ℝ) ^ 4 / 2 := by
        ring

end GenericNoiseBounds

section AgdaStep2Bounds

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- AGDA-RR expected norm bound for the `x`-pass residual:
`E[‖r_k‖] ≤ (2 n² l / 3) ‖∇_x F(x₀, y₀)‖ + σ l n √n`. -/
theorem unifExpect_norm_agdaXResidual_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {α : ℝ} (hα : 0 < α) (hαl : (n : ℝ) * α * (l : ℝ) ≤ 1 / 5)
    (x₀ : E₁) (y₀ : E₂) (hσ : 0 ≤ σ)
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gx i (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 ≤ σ ^ 2) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖agdaXResidual gx α τ x₀ y₀‖) ≤
      (2 * (n : ℝ) ^ 2 * (l : ℝ) / 3) * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ +
        σ * (l : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) :=
  unifExpect_norm_le_of_residual_bound hn l.coe_nonneg hσ
    (fun i ↦ gx i (WithLp.toLp 2 (x₀, y₀))) (fun τ ↦ agdaXResidual gx α τ x₀ y₀)
    (fun τ ↦ norm_agdaXResidual_le hn hcomp hα hαl τ x₀ y₀) hvar

/-- AGDA-RR expected squared-norm bound for the `x`-pass residual:
`E[‖r_k‖²] ≤ (3 n⁴ l² / 4) ‖∇_x F(x₀, y₀)‖² + σ² l² n³ / 2`. -/
theorem unifExpect_norm_sq_agdaXResidual_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {α : ℝ} (hα : 0 < α) (hαl : (n : ℝ) * α * (l : ℝ) ≤ 1 / 5)
    (x₀ : E₁) (y₀ : E₂)
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gx i (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 ≤ σ ^ 2) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖agdaXResidual gx α τ x₀ y₀‖ ^ 2) ≤
      (3 * (n : ℝ) ^ 4 * (l : ℝ) ^ 2 / 4) * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 +
        σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 3 / 2 :=
  unifExpect_norm_sq_le_of_residual_bound hn
    (fun i ↦ gx i (WithLp.toLp 2 (x₀, y₀))) (fun τ ↦ agdaXResidual gx α τ x₀ y₀)
    (fun τ ↦ norm_agdaXResidual_le hn hcomp hα hαl τ x₀ y₀) hvar

/-- AGDA-RR expected norm bound for the `y`-pass residual:
`E[‖s_k‖] ≤ (2 n² l / 3) ‖∇_y F(x₁, y₀)‖ + σ l n √n`. -/
theorem unifExpect_norm_agdaYResidual_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {β : ℝ} (hβ : 0 < β) (hβl : (n : ℝ) * β * (l : ℝ) ≤ 1 / 5)
    (x₁ : E₁) (y₀ : E₂) (hσ : 0 ≤ σ)
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gy i (WithLp.toLp 2 (x₁, y₀)) - avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ ^ 2 ≤ σ ^ 2) :
    unifExpect (fun π : Equiv.Perm (Fin n) ↦ ‖agdaYResidual gy β π x₁ y₀‖) ≤
      (2 * (n : ℝ) ^ 2 * (l : ℝ) / 3) * ‖avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ +
        σ * (l : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) :=
  unifExpect_norm_le_of_residual_bound hn l.coe_nonneg hσ
    (fun i ↦ gy i (WithLp.toLp 2 (x₁, y₀))) (fun π ↦ agdaYResidual gy β π x₁ y₀)
    (fun π ↦ norm_agdaYResidual_le hn hcomp hβ hβl π x₁ y₀) hvar

/-- AGDA-RR expected squared-norm bound for the `y`-pass residual:
`E[‖s_k‖²] ≤ (3 n⁴ l² / 4) ‖∇_y F(x₁, y₀)‖² + σ² l² n³ / 2`. -/
theorem unifExpect_norm_sq_agdaYResidual_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {β : ℝ} (hβ : 0 < β) (hβl : (n : ℝ) * β * (l : ℝ) ≤ 1 / 5)
    (x₁ : E₁) (y₀ : E₂)
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gy i (WithLp.toLp 2 (x₁, y₀)) - avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ ^ 2 ≤ σ ^ 2) :
    unifExpect (fun π : Equiv.Perm (Fin n) ↦ ‖agdaYResidual gy β π x₁ y₀‖ ^ 2) ≤
      (3 * (n : ℝ) ^ 4 * (l : ℝ) ^ 2 / 4) * ‖avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ ^ 2 +
        σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 3 / 2 :=
  unifExpect_norm_sq_le_of_residual_bound hn
    (fun i ↦ gy i (WithLp.toLp 2 (x₁, y₀))) (fun π ↦ agdaYResidual gy β π x₁ y₀)
    (fun π ↦ norm_agdaYResidual_le hn hcomp hβ hβl π x₁ y₀) hvar

/-- AGDA-AS deterministic norm bound for the `x`-pass residual:
`‖r_k‖ ≤ (2 n² l / 3) ‖∇_x F(x₀, y₀)‖ + σ l n²` for every permutation `τ`. -/
theorem norm_agdaXResidual_as_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {α : ℝ} (hα : 0 < α) (hαl : (n : ℝ) * α * (l : ℝ) ≤ 1 / 5)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) (hσ : 0 ≤ σ)
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gx i (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 ≤ σ ^ 2) :
    ‖agdaXResidual gx α τ x₀ y₀‖ ≤
      (2 * (n : ℝ) ^ 2 * (l : ℝ) / 3) * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ +
        σ * (l : ℝ) * (n : ℝ) ^ 2 :=
  norm_as_le_of_residual_bound hn l.coe_nonneg hσ
    (fun i ↦ gx i (WithLp.toLp 2 (x₀, y₀))) τ
    (norm_agdaXResidual_le hn hcomp hα hαl τ x₀ y₀) hvar

/-- AGDA-AS deterministic squared-norm bound for the `x`-pass residual:
`‖r_k‖² ≤ (3 n⁴ l² / 4) ‖∇_x F(x₀, y₀)‖² + 3 σ² l² n⁴ / 2` for every permutation `τ`. -/
theorem norm_sq_agdaXResidual_as_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {α : ℝ} (hα : 0 < α) (hαl : (n : ℝ) * α * (l : ℝ) ≤ 1 / 5)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂)
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gx i (WithLp.toLp 2 (x₀, y₀)) - avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 ≤ σ ^ 2) :
    ‖agdaXResidual gx α τ x₀ y₀‖ ^ 2 ≤
      (3 * (n : ℝ) ^ 4 * (l : ℝ) ^ 2 / 4) * ‖avgGradX gx (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 +
        3 * σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 4 / 2 :=
  norm_sq_as_le_of_residual_bound hn
    (fun i ↦ gx i (WithLp.toLp 2 (x₀, y₀))) τ
    (norm_agdaXResidual_le hn hcomp hα hαl τ x₀ y₀) hvar

/-- AGDA-AS deterministic norm bound for the `y`-pass residual:
`‖s_k‖ ≤ (2 n² l / 3) ‖∇_y F(x₁, y₀)‖ + σ l n²` for every permutation `π`. -/
theorem norm_agdaYResidual_as_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {β : ℝ} (hβ : 0 < β) (hβl : (n : ℝ) * β * (l : ℝ) ≤ 1 / 5)
    (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) (hσ : 0 ≤ σ)
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gy i (WithLp.toLp 2 (x₁, y₀)) - avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ ^ 2 ≤ σ ^ 2) :
    ‖agdaYResidual gy β π x₁ y₀‖ ≤
      (2 * (n : ℝ) ^ 2 * (l : ℝ) / 3) * ‖avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ +
        σ * (l : ℝ) * (n : ℝ) ^ 2 :=
  norm_as_le_of_residual_bound hn l.coe_nonneg hσ
    (fun i ↦ gy i (WithLp.toLp 2 (x₁, y₀))) π
    (norm_agdaYResidual_le hn hcomp hβ hβl π x₁ y₀) hvar

/-- AGDA-AS deterministic squared-norm bound for the `y`-pass residual:
`‖s_k‖² ≤ (3 n⁴ l² / 4) ‖∇_y F(x₁, y₀)‖² + 3 σ² l² n⁴ / 2` for every permutation `π`. -/
theorem norm_sq_agdaYResidual_as_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {σ : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hcomp : IsComponentSmooth (l : ℝ) f gx gy)
    {β : ℝ} (hβ : 0 < β) (hβl : (n : ℝ) * β * (l : ℝ) ≤ 1 / 5)
    (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂)
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gy i (WithLp.toLp 2 (x₁, y₀)) - avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ ^ 2 ≤ σ ^ 2) :
    ‖agdaYResidual gy β π x₁ y₀‖ ^ 2 ≤
      (3 * (n : ℝ) ^ 4 * (l : ℝ) ^ 2 / 4) * ‖avgGradY gy (WithLp.toLp 2 (x₁, y₀))‖ ^ 2 +
        3 * σ ^ 2 * (l : ℝ) ^ 2 * (n : ℝ) ^ 4 / 2 :=
  norm_sq_as_le_of_residual_bound hn
    (fun i ↦ gy i (WithLp.toLp 2 (x₁, y₀))) π
    (norm_agdaYResidual_le hn hcomp hβ hβl π x₁ y₀) hvar

end AgdaStep2Bounds

end Papers.arxiv_2206_02953
