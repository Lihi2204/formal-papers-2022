module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Baoyu Zhou, Lin Xiao,
   "Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method", arXiv:2206.06900 (v1),
   https://arxiv.org/abs/2206.06900. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06900.Telescoping

import Mathlib.Tactic.Positivity

/-!
# Iterate-Distance Bounds, Restricted-Increase Clipping, and Gradient-Error Telescoping

Formalizes the iterate-distance bound, restricted-increase clipping bounds, and recursive/
summed gradient-error bounds from Defazio, Zhou, and Xiao (*Grad-GradaGrad? A Non-Monotone
Adaptive Stochastic Gradient Method*, `arXiv:2206.06900v1`):

1. **Iterate-distance bound** (`iterate_bound_coord`, `iterate_bound_pathwise`,
   `iterate_bound_lemma`): Lemma 7 (`lem:iterate-bound-lemma`) under `0 < γ₀ ≤ D_∞` and
   `z₀ = x₀ ∈ X`.
2. **Restricted-increase clipping bounds** (`restricted_increase_coord_bound`,
   `restricted_increase_diag_coord`, `restricted_increase_scalar_vector`): Lemma 4 (`lem:hbound`)
   and Lemma 8 (`lem:r`) showing `‖g_k‖_{A_{k+1}⁻¹}² - ρ ⟨m_{k-1}, g_k⟩_{A_k⁻¹} ≤ 0` when
   `v_k ≤ 0`.
3. **Recursive & summed gradient-error bounds** (`gradient_error_recursive_bound`,
   `gradient_error_sum_coord_bound`, `gradient_error_sum_bound`): Lemma 9 (`lem:grecursive_bound`)
   and Lemma 10 (`lem:gerror_bound`) for the uniform momentum-augmented update.

## Main declarations

- `Papers.arxiv_2206_06900.iterate_bound_coord`,
  `Papers.arxiv_2206_06900.iterate_bound_pathwise`,
  `Papers.arxiv_2206_06900.iterate_bound_lemma`
- `Papers.arxiv_2206_06900.restricted_increase_coord_bound`,
  `Papers.arxiv_2206_06900.restricted_increase_scalar_vector`,
  `Papers.arxiv_2206_06900.restricted_increase_diag_coord`
- `Papers.arxiv_2206_06900.gradient_error_recursive_bound`,
  `Papers.arxiv_2206_06900.gradient_error_sum_coord_bound`,
  `Papers.arxiv_2206_06900.gradient_error_sum_bound`,
  `Papers.arxiv_2206_06900.capBranch_gradient_error_counterexample`

## Source correspondence

- Lemma 4 (`lem:hbound`, `adaptive2022.tex:469–473`) → `restricted_increase_scalar_vector`.
- Lemma 7 (`lem:iterate-bound-lemma`, `adaptive2022.tex:608–615`) → `iterate_bound_coord`,
  `iterate_bound_pathwise`, `iterate_bound_lemma`.
- Lemma 8 (`lem:r`, `adaptive2022.tex:643–658`) → `restricted_increase_coord_bound`,
  `restricted_increase_diag_coord`.
- Lemma 9 (`lem:grecursive_bound`, `adaptive2022.tex:698–703`) → `gradient_error_recursive_bound`.
- Lemma 10 (`lem:gerror_bound`, `adaptive2022.tex:734–739`) → `gradient_error_sum_coord_bound`,
  `gradient_error_sum_bound`.

## Formalization notes

- Under the verbatim `ELSIF γ_{i,k} = D_∞` override of Algorithm 2 (`adaptive2022.tex:395–396`,
  `diagGradaGradPaperTraj`), both Lemma 9 and Lemma 10 can fail
  (`capBranch_gradient_error_counterexample`); removing that override (`diagGradaGradTraj`,
  `useCapBranch = false`) restores both bounds.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2206_06900

/-! ### Iterate-distance bound (Lemma 7) -/

section IterateBound

/-- Coordinatewise pathwise iterate-distance bound (Lemma 7, `lem:iterate-bound-lemma`):
for both diagonal GradaGrad variants (`useCapBranch : Bool`), whenever `0 < γ₀ ≤ D_∞`,
`0 < ρ`, `0 < G_∞`, and `|z_{k,i} - x_{*,i}| ≤ D_∞` for all `k ≤ n`,
`(z_{0,i} - x_{*,i})² A_{1,i} + ∑_{k=1}^n (z_{k,i} - x_{*,i})² (A_{k+1,i} - A_{k,i})
  ≤ (D_∞² / γ₀) √(α_{n+1,i})`. -/
theorem iterate_bound_coord {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) {γ₀ ρ β Dinf Ginf : ℝ}
    (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (x₀ xStar : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (i : Fin d)
    (hz_bound : ∀ k ≤ n,
      |(diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).z i - xStar i| ≤ Dinf) :
    ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 0).z i - xStar i) ^ 2 *
        diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 0 i +
      ∑ k ∈ Finset.Icc 1 n,
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).z i - xStar i) ^ 2 *
          (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i -
            diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k - 1) i) ≤
      (Dinf ^ 2 / γ₀) * Real.sqrt
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (n + 1)).alpha i) := by
  set traj := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g
  set A := diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g
  have hD_nn : 0 ≤ Dinf := hγ₀.le.trans hγD
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero]
    have hA0 : A 0 i = Real.sqrt ((traj 1).alpha i) / γ₀ := by
      simp [A, traj, diagGradaGradA_def]
    have hz0_sq : ((traj 0).z i - xStar i) ^ 2 ≤ Dinf ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg hD_nn] using hz_bound 0 le_rfl)
    rw [hA0]
    have hmul : ((traj 0).z i - xStar i) ^ 2 * (Real.sqrt ((traj 1).alpha i) / γ₀) =
        (((traj 0).z i - xStar i) ^ 2 / γ₀) * Real.sqrt ((traj 1).alpha i) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz0_sq hγ₀.le)
      (Real.sqrt_nonneg _)
  | succ m ih =>
    have ih' := ih fun k hk ↦ hz_bound k (Nat.le_succ_of_le hk)
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    have hstep :
        ((traj (m + 1)).z i - xStar i) ^ 2 * (A (m + 1) i - A m i) ≤
          (Dinf ^ 2 / γ₀) *
            (Real.sqrt ((traj (m + 2)).alpha i) - Real.sqrt ((traj (m + 1)).alpha i)) := by
      by_cases hraw : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1)
          ((traj (m + 1)).gamma i) (g (m + 1) i) ((traj (m + 1)).m i)
      · have hγ_eq : (traj (m + 2)).gamma i = (traj (m + 1)).gamma i := by
          dsimp only [traj]
          rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma,
            diagGradaGradNextGamma_of_nonneg hraw]
        have hγ_ge : γ₀ ≤ (traj (m + 1)).gamma i :=
          (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (m + 1) i).1
        have hγ_pos : 0 < (traj (m + 1)).gamma i := hγ₀.trans_le hγ_ge
        have hA_diff : A (m + 1) i - A m i =
            (Real.sqrt ((traj (m + 2)).alpha i) - Real.sqrt ((traj (m + 1)).alpha i)) /
              (traj (m + 1)).gamma i := by
          have h1 : A m i = Real.sqrt ((traj (m + 1)).alpha i) / (traj (m + 1)).gamma i := rfl
          have h2 : A (m + 1) i =
              Real.sqrt ((traj (m + 2)).alpha i) / (traj (m + 2)).gamma i := rfl
          rw [h1, h2, hγ_eq, sub_div]
        have hα_mono : (traj (m + 1)).alpha i ≤ (traj (m + 2)).alpha i :=
          diagGradaGrad_alpha_mono useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i
        have hsq_nn : 0 ≤ Real.sqrt ((traj (m + 2)).alpha i) - Real.sqrt ((traj (m + 1)).alpha i) :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt hα_mono)
        have hA_nn : 0 ≤ A (m + 1) i - A m i := by
          rw [hA_diff]
          exact div_nonneg hsq_nn hγ_pos.le
        have hzm1_sq : ((traj (m + 1)).z i - xStar i) ^ 2 ≤ Dinf ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_nonneg hD_nn] using hz_bound (m + 1) le_rfl)
        have h1 : ((traj (m + 1)).z i - xStar i) ^ 2 * (A (m + 1) i - A m i) ≤
            Dinf ^ 2 * (A (m + 1) i - A m i) :=
          mul_le_mul_of_nonneg_right hzm1_sq hA_nn
        have h2 : Dinf ^ 2 * (A (m + 1) i - A m i) ≤
            (Dinf ^ 2 / γ₀) *
              (Real.sqrt ((traj (m + 2)).alpha i) - Real.sqrt ((traj (m + 1)).alpha i)) := by
          rw [hA_diff, show Dinf ^ 2 *
            ((Real.sqrt ((traj (m + 2)).alpha i) - Real.sqrt ((traj (m + 1)).alpha i)) /
              (traj (m + 1)).gamma i) =
            (Dinf ^ 2 / (traj (m + 1)).gamma i) *
              (Real.sqrt ((traj (m + 2)).alpha i) - Real.sqrt ((traj (m + 1)).alpha i)) by ring]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (sq_nonneg Dinf) hγ₀ hγ_ge) hsq_nn
        exact h1.trans h2
      · have hα_eq : (traj (m + 2)).alpha i = (traj (m + 1)).alpha i := by
          dsimp only [traj]
          rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
            diagGradaGradNextAlpha_of_neg hraw]
        have hγ_mono : (traj (m + 1)).gamma i ≤ (traj (m + 2)).gamma i :=
          (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (m + 1) i).2.2
        have hγ_pos : 0 < (traj (m + 1)).gamma i :=
          hγ₀.trans_le
            (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (m + 1) i).1
        have hA_le : A (m + 1) i ≤ A m i := by
          have h1 : A m i = Real.sqrt ((traj (m + 1)).alpha i) / (traj (m + 1)).gamma i := rfl
          have h2 : A (m + 1) i =
              Real.sqrt ((traj (m + 2)).alpha i) / (traj (m + 2)).gamma i := rfl
          rw [h1, h2, hα_eq]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hγ_pos hγ_mono
        have hprod_nonpos : ((traj (m + 1)).z i - xStar i) ^ 2 * (A (m + 1) i - A m i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hA_le)
        rw [hα_eq, sub_self, mul_zero]
        exact hprod_nonpos
    linarith

/-- Pathwise vector iterate-distance bound summing `iterate_bound_coord` over `i : Fin d`. -/
theorem iterate_bound_pathwise {d : ℕ} (useCapBranch : Bool)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {γ₀ ρ β Dinf Ginf : ℝ}
    (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (hX_bound : ∀ x ∈ X, ∀ i : Fin d, |x i - xStar i| ≤ Dinf)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    diagNormSq (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 0)
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 0).z - xStar) +
      ∑ k ∈ Finset.Icc 1 n,
        diagNormSq (fun i ↦ diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i -
          diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k - 1) i)
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).z - xStar) ≤
      (Dinf ^ 2 / γ₀) * ∑ i : Fin d, Real.sqrt
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (n + 1)).alpha i) := by
  set traj := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g
  have hz_mem : ∀ k, (traj k).z ∈ X := fun k ↦
    diagGradaGrad_z_mem useCapBranch hne hclosed hconv γ₀ ρ hβ0 hβ1 Ginf Dinf hx₀ g k
  have hcoord : ∀ i : Fin d,
      diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 0 i * ((traj 0).z i - xStar i) ^ 2 +
        ∑ k ∈ Finset.Icc 1 n,
          (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i -
            diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k - 1) i) *
            ((traj k).z i - xStar i) ^ 2 ≤
        (Dinf ^ 2 / γ₀) * Real.sqrt ((traj (n + 1)).alpha i) := by
    intro i
    simpa only [mul_comm] using
      iterate_bound_coord useCapBranch X hγ₀ hγD hρ hG x₀ xStar g n i
        (fun k _ ↦ hX_bound _ (hz_mem k) i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  simp only [diagNormSq_def, PiLp.sub_apply, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
  rw [Finset.sum_comm] at hsum
  exact hsum

/-- **Lemma 7 (`lem:iterate-bound-lemma`, expected form)**: taking expectation over the
stochastic trajectory yields
`𝔼[‖z_0 - x_*‖_{A_1}² + ∑_{k=1}^n ‖z_k - x_*‖_{A_{k+1} - A_k}²]
  ≤ (D_∞² / γ_0) 𝔼[∑_{i=1}^d √(α_{i,n+1})]`. -/
theorem iterate_bound_lemma {d : ℕ} (useCapBranch : Bool)
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {γ₀ ρ β Dinf Ginf : ℝ}
    (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (hX_bound : ∀ x ∈ X, ∀ i : Fin d, |x i - xStar i| ≤ Dinf)
    (g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hlhs_int : Integrable (fun ω ↦
      diagNormSq (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) 0)
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) 0).z - xStar) +
      ∑ k ∈ Finset.Icc 1 n,
        diagNormSq (fun i ↦
          diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k i -
            diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) (k - 1) i)
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k).z -
            xStar)) μ)
    (hrhs_int : Integrable (fun ω ↦ (Dinf ^ 2 / γ₀) * ∑ i : Fin d, Real.sqrt
      ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω)
        (n + 1)).alpha i)) μ) :
    ∫ ω, (diagNormSq (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) 0)
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) 0).z - xStar) +
      ∑ k ∈ Finset.Icc 1 n,
        diagNormSq (fun i ↦
          diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k i -
            diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) (k - 1) i)
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k).z -
            xStar)) ∂μ ≤
      ∫ ω, ((Dinf ^ 2 / γ₀) * ∑ i : Fin d, Real.sqrt
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω)
          (n + 1)).alpha i)) ∂μ :=
  integral_mono hlhs_int hrhs_int fun ω ↦
    iterate_bound_pathwise useCapBranch hne hclosed hconv hγ₀ hγD hρ hG hβ0 hβ1 hx₀ hX_bound
      (fun t ↦ g t ω) n

end IterateBound

/-! ### Restricted increase constraint (Lemmas 4 and 8) -/

section RestrictedIncrease

/-- **Lemma 8 (`lem:r`, scalar/coordinate algebraic core)**:
when `α_k > 0`, `γ_k > 0`, `v_raw = g_k² - ρ m_{k-1} g_k ≤ 0`,
`r = (ρ m_{k-1} / g_k)² - 1`, `v = max v_raw (-r α_k)`, `0 < γ_{k+1} ≤ γ_k √(1 - v / α_k)`, and
`A_k = √α_k / γ_k`, `A_{k+1} = √α_k / γ_{k+1}`, the gradient-error increment satisfies
`g_k² / A_{k+1} - ρ m_{k-1} g_k / A_k ≤ 0`. -/
theorem restricted_increase_coord_bound {α_k γ_k γ_next ρ Dinf g_k m_prev : ℝ}
    (hα : 0 < α_k) (hγ : 0 < γ_k)
    (hraw : g_k ^ 2 - ρ * g_k * m_prev ≤ 0)
    (hγ_next_pos : 0 < γ_next)
    (hγ_next_le : γ_next ≤
      min (γ_k * Real.sqrt (1 - max (g_k ^ 2 - ρ * g_k * m_prev)
        (-(((ρ * m_prev / g_k) ^ 2 - 1) * α_k)) / α_k)) Dinf) :
    g_k ^ 2 / (Real.sqrt α_k / γ_next) - ρ * m_prev * g_k / (Real.sqrt α_k / γ_k) ≤ 0 := by
  have hsqα : 0 < Real.sqrt α_k := Real.sqrt_pos.mpr hα
  have hA_k_pos : 0 < Real.sqrt α_k / γ_k := div_pos hsqα hγ
  have hA_next_pos : 0 < Real.sqrt α_k / γ_next := div_pos hsqα hγ_next_pos
  rcases eq_or_lt_of_le hraw with hraw0 | hraw_lt
  · by_cases hg0 : g_k = 0
    · simp [hg0]
    · have hg_eq : g_k ^ 2 = ρ * m_prev * g_k := by linarith
      have h1 : ρ * m_prev / g_k = 1 := by
        field_simp [hg0]
        exact mul_right_cancel₀ hg0 (by linarith [sq g_k])
      have hv0 : max (g_k ^ 2 - ρ * g_k * m_prev)
          (-(((ρ * m_prev / g_k) ^ 2 - 1) * α_k)) = 0 := by
        rw [hraw0, h1]
        simp
      have hγ_le_gk : γ_next ≤ γ_k := by
        have h1' := hγ_next_le.trans (min_le_left _ _)
        simpa [hv0] using h1'
      have hA_le : Real.sqrt α_k / γ_k ≤ Real.sqrt α_k / γ_next :=
        div_le_div_of_nonneg_left hsqα.le hγ_next_pos hγ_le_gk
      rw [hg_eq]
      have hnn : 0 ≤ ρ * m_prev * g_k := by rw [← hg_eq]; exact sq_nonneg g_k
      have hdiv_le : ρ * m_prev * g_k / (Real.sqrt α_k / γ_next) ≤
          ρ * m_prev * g_k / (Real.sqrt α_k / γ_k) :=
        div_le_div_of_nonneg_left hnn hA_k_pos hA_le
      linarith
  · have hg_sq_lt : g_k ^ 2 < ρ * m_prev * g_k := by linarith
    have hprod_pos : 0 < ρ * m_prev * g_k := lt_of_le_of_lt (sq_nonneg g_k) hg_sq_lt
    have hg_ne : g_k ≠ 0 := by
      intro hg0
      rw [hg0, mul_zero] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    have hm_ne : m_prev ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    have hg_sq_pos : 0 < g_k ^ 2 := sq_pos_of_ne_zero hg_ne
    set h : ℝ := g_k ^ 2 / (ρ * m_prev * g_k)
    have hh_pos : 0 < h := div_pos hg_sq_pos hprod_pos
    set r : ℝ := (ρ * m_prev / g_k) ^ 2 - 1
    have hr_eq : r = 1 / h ^ 2 - 1 := by
      dsimp only [r, h]
      field_simp [hg_ne, hprod_pos.ne']
    have hr_pos : 0 < r := by
      have hsq_gt : (g_k ^ 2) ^ 2 < (ρ * m_prev * g_k) ^ 2 :=
        pow_lt_pow_left₀ hg_sq_lt (sq_nonneg g_k) (by norm_num)
      have hdiv_gt : 1 < (ρ * m_prev / g_k) ^ 2 := by
        have h1 : (ρ * m_prev / g_k) ^ 2 = (ρ * m_prev * g_k) ^ 2 / (g_k ^ 2) ^ 2 := by
          field_simp [hg_ne]
        rw [h1, one_lt_div (sq_pos_of_pos hg_sq_pos)]
        exact hsq_gt
      linarith
    set v : ℝ := max (g_k ^ 2 - ρ * g_k * m_prev) (-(((ρ * m_prev / g_k) ^ 2 - 1) * α_k))
    have hv_ge : -r * α_k ≤ v := by
      have h1 : -(((ρ * m_prev / g_k) ^ 2 - 1) * α_k) ≤ v := le_max_right _ _
      linarith
    have hrad_le : 1 - v / α_k ≤ 1 / h ^ 2 := by
      have hdiv_ge : -r ≤ v / α_k := by
        rw [le_div_iff₀ hα]
        exact hv_ge
      rw [hr_eq] at hdiv_ge
      linarith
    have hrad_pos : 0 < 1 - v / α_k := by
      have hv_nonpos : v ≤ 0 := max_le hraw_lt.le (by nlinarith)
      have hdiv_nonpos : v / α_k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv_nonpos hα.le
      linarith
    have hsqrt_le : Real.sqrt (1 - v / α_k) ≤ 1 / h := by
      have hsq : Real.sqrt (1 - v / α_k) ^ 2 ≤ (1 / h) ^ 2 := by
        rw [Real.sq_sqrt hrad_pos.le]
        simpa [one_div, inv_pow] using hrad_le
      exact (abs_le_of_sq_le_sq' hsq (one_div_nonneg.mpr hh_pos.le)).2
    have hγ_le_prod : γ_next ≤ γ_k * Real.sqrt (1 - v / α_k) :=
      hγ_next_le.trans (min_le_left _ _)
    have hγ_le_div : γ_next ≤ γ_k / h := by
      calc γ_next ≤ γ_k * Real.sqrt (1 - v / α_k) := hγ_le_prod
        _ ≤ γ_k * (1 / h) := mul_le_mul_of_nonneg_left hsqrt_le hγ.le
        _ = γ_k / h := by ring
    have hA_ratio : h * (Real.sqrt α_k / γ_k) ≤ Real.sqrt α_k / γ_next := by
      have h1 : Real.sqrt α_k / (γ_k / h) ≤ Real.sqrt α_k / γ_next :=
        div_le_div_of_nonneg_left hsqα.le hγ_next_pos hγ_le_div
      have h2 : Real.sqrt α_k / (γ_k / h) = h * (Real.sqrt α_k / γ_k) := by
        field_simp [hγ.ne', hh_pos.ne', hm_ne]
      rwa [h2] at h1
    have hg_sq_eq : g_k ^ 2 = h * (ρ * m_prev * g_k) := by
      dsimp only [h]
      exact (div_mul_cancel₀ _ hprod_pos.ne').symm
    have hA_prod_ge : g_k ^ 2 * (Real.sqrt α_k / γ_k) ≤
        (ρ * m_prev * g_k) * (Real.sqrt α_k / γ_next) := by
      rw [hg_sq_eq]
      calc (h * (ρ * m_prev * g_k)) * (Real.sqrt α_k / γ_k)
          = (ρ * m_prev * g_k) * (h * (Real.sqrt α_k / γ_k)) := by ring
        _ ≤ (ρ * m_prev * g_k) * (Real.sqrt α_k / γ_next) :=
            mul_le_mul_of_nonneg_left hA_ratio hprod_pos.le
    rw [div_sub_div _ _ hA_next_pos.ne' hA_k_pos.ne']
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hA_next_pos hA_k_pos).le

/-- **Lemma 4 (`lem:hbound`, scalar/vector form)**: for `α_k > 0`, `γ_k > 0`, if
`v_raw = ‖g_k‖² - ρ ⟨g_{k-1}, g_k⟩ ≤ 0` and `v = max v_raw (-r α_k)` where
`r = (ρ ⟨g_{k-1}, g_k⟩ / ‖g_k‖²)² - 1`, with `γ_{k+1} = γ_k √(1 - v / α_k)`, then
`‖g_k‖² / A_{k+1} - ρ ⟨g_{k-1}, g_k⟩ / A_k ≤ 0`. -/
theorem restricted_increase_scalar_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α_k γ_k ρ : ℝ} (hα : 0 < α_k) (hγ : 0 < γ_k)
    (g_prev g_curr : E)
    (hraw : ‖g_curr‖ ^ 2 - ρ * ⟪g_prev, g_curr⟫_ℝ ≤ 0) :
    let v := max (‖g_curr‖ ^ 2 - ρ * ⟪g_prev, g_curr⟫_ℝ)
      (-(((ρ * ⟪g_prev, g_curr⟫_ℝ / ‖g_curr‖ ^ 2) ^ 2 - 1) * α_k))
    let γ_next := γ_k * Real.sqrt (1 - v / α_k)
    let A_k := Real.sqrt α_k / γ_k
    let A_next := Real.sqrt α_k / γ_next
    ‖g_curr‖ ^ 2 / A_next - ρ * ⟪g_prev, g_curr⟫_ℝ / A_k ≤ 0 := by
  dsimp only
  set s := ⟪g_prev, g_curr⟫_ℝ
  by_cases hg0 : ‖g_curr‖ = 0
  · have hs0 : s = 0 := by
      have h1 := abs_real_inner_le_norm g_prev g_curr
      rw [hg0, mul_zero] at h1
      exact abs_nonpos_iff.mp h1
    simp [hg0, hs0]
  · have hg_pos : 0 < ‖g_curr‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
    have hraw' : ‖g_curr‖ ^ 2 - ρ * ‖g_curr‖ * (s / ‖g_curr‖) ≤ 0 := by
      have heq : ‖g_curr‖ * (s / ‖g_curr‖) = s := by field_simp [hg0]
      rwa [mul_assoc, heq]
    set v := max (‖g_curr‖ ^ 2 - ρ * s) (-(((ρ * s / ‖g_curr‖ ^ 2) ^ 2 - 1) * α_k))
    have hv_eq : v = max (‖g_curr‖ ^ 2 - ρ * ‖g_curr‖ * (s / ‖g_curr‖))
        (-(((ρ * (s / ‖g_curr‖) / ‖g_curr‖) ^ 2 - 1) * α_k)) := by
      have h1 : ‖g_curr‖ * (s / ‖g_curr‖) = s := by field_simp [hg0]
      have h2 : ρ * (s / ‖g_curr‖) / ‖g_curr‖ = ρ * s / ‖g_curr‖ ^ 2 := by
        field_simp [hg0]
      rw [mul_assoc, h1, h2]
    have hv_nonpos : v ≤ 0 := by
      refine max_le hraw ?_
      have hsq_ge : (‖g_curr‖ ^ 2) ^ 2 ≤ (ρ * s) ^ 2 := by
        have hle : ‖g_curr‖ ^ 2 ≤ ρ * s := by linarith
        exact pow_le_pow_left₀ (sq_nonneg _) hle 2
      have hr_nn : 0 ≤ (ρ * s / ‖g_curr‖ ^ 2) ^ 2 - 1 := by
        rw [div_pow, le_sub_iff_add_le, zero_add, one_le_div (sq_pos_of_pos (sq_pos_of_pos hg_pos))]
        exact hsq_ge
      nlinarith
    have hrad_ge : 1 ≤ 1 - v / α_k := by
      have hdiv : v / α_k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv_nonpos hα.le
      linarith
    have hγ_next_pos : 0 < γ_k * Real.sqrt (1 - v / α_k) :=
      mul_pos hγ (Real.sqrt_pos.mpr (by linarith))
    have h := restricted_increase_coord_bound (Dinf := γ_k * Real.sqrt (1 - v / α_k))
      hα hγ hraw' hγ_next_pos (by rw [← hv_eq]; exact le_min le_rfl le_rfl)
    have hprod : ρ * (s / ‖g_curr‖) * ‖g_curr‖ = ρ * s := by field_simp [hg0]
    rw [hprod] at h
    exact h

/-- **Lemma 8 (`lem:r`) for diagonal GradaGrad**: at any step `k ≥ 1` and coordinate `i` where
`g_{k,i}² - ρ g_{k,i} m_{k-1,i} ≤ 0`,
`g_{k,i}² / A_{k+1,i} - ρ m_{k-1,i} g_{k,i} / A_{k,i} ≤ 0`. -/
theorem restricted_increase_diag_coord {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) {γ₀ ρ β Dinf Ginf : ℝ}
    (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) (i : Fin d)
    (hraw : g k i ^ 2 - ρ * g k i *
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).m i ≤ 0) :
    g k i ^ 2 / diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i -
      ρ * (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).m i * g k i /
        diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k - 1) i ≤ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [Nat.succ_eq_add_one] at *
  simp only [Nat.add_sub_cancel]
  set traj := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g
  set st := traj (m + 1)
  have hα_pos : 0 < st.alpha i :=
    diagGradaGrad_alpha_succ_pos useCapBranch X γ₀ ρ β Ginf Dinf x₀ g hG m i
  have hγ_ge : γ₀ ≤ st.gamma i :=
    (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (m + 1) i).1
  have hγ_le : st.gamma i ≤ Dinf :=
    (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (m + 1) i).2.1
  have hγ_pos : 0 < st.gamma i := hγ₀.trans_le hγ_ge
  have hγ_next_pos : 0 < (traj (m + 2)).gamma i :=
    hγ₀.trans_le
      (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (m + 2) i).1
  by_cases hcap : useCapBranch ∧ st.gamma i = Dinf
  · have hraw_alg : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1)
        (st.gamma i) (g (m + 1) i) (st.m i) := by
      simp [diagGradaGradRawV_def, hcap, sq_nonneg]
    have hα_next : (traj (m + 2)).alpha i = st.alpha i + g (m + 1) i ^ 2 := by
      dsimp only [st, traj]
      rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
        diagGradaGradNextAlpha_of_nonneg hraw_alg]
      simp [diagGradaGradRawV_def, hcap]
    have hγ_next : (traj (m + 2)).gamma i = st.gamma i := by
      dsimp only [st, traj]
      rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma,
        diagGradaGradNextGamma_of_nonneg hraw_alg]
    have hA_le : diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i ≤
        diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i := by
      have h1 : diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i =
          Real.sqrt (st.alpha i) / st.gamma i := rfl
      have h2 : diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i =
          Real.sqrt ((traj (m + 2)).alpha i) / (traj (m + 2)).gamma i := rfl
      rw [h1, h2, hγ_next, hα_next]
      exact div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg (g (m + 1) i)])) hγ_pos.le
    have hA_m_pos : 0 < diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i :=
      div_pos (Real.sqrt_pos.mpr hα_pos) hγ_pos
    have hdiv1 : g (m + 1) i ^ 2 / diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i ≤
        g (m + 1) i ^ 2 / diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i :=
      div_le_div_of_nonneg_left (sq_nonneg _) hA_m_pos hA_le
    have hdiv2 : g (m + 1) i ^ 2 / diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i ≤
        ρ * st.m i * g (m + 1) i / diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i :=
      div_le_div_of_nonneg_right (by linarith) hA_m_pos.le
    linarith
  · by_cases hg0 : g (m + 1) i = 0
    · simp [hg0]
    · have hraw_alg : diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1)
          (st.gamma i) (g (m + 1) i) (st.m i) =
          g (m + 1) i ^ 2 - ρ * g (m + 1) i * st.m i := by
        simp [diagGradaGradRawV_def, hcap]
      have hraw_alg_le : diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1)
          (st.gamma i) (g (m + 1) i) (st.m i) ≤ 0 := by
        rwa [hraw_alg]
      have hα_next : (traj (m + 2)).alpha i = st.alpha i := by
        dsimp only [st, traj]
        rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha]
        rcases eq_or_lt_of_le hraw_alg_le with h0 | hlt
        · rw [diagGradaGradNextAlpha_of_nonneg h0.ge, h0, add_zero]
        · rw [diagGradaGradNextAlpha_of_neg hlt.not_ge]
      have hγ_next_le : (traj (m + 2)).gamma i ≤
          min (st.gamma i * Real.sqrt (1 - max (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st.m i)
            (-(((ρ * st.m i / g (m + 1) i) ^ 2 - 1) * st.alpha i)) / st.alpha i)) Dinf := by
        rcases eq_or_lt_of_le hraw_alg_le with h0 | hlt
        · have hraw_eq0 : g (m + 1) i ^ 2 - ρ * g (m + 1) i * st.m i = 0 := by linarith
          have h1 : (ρ * st.m i / g (m + 1) i) ^ 2 = 1 := by
            have h2 : ρ * st.m i / g (m + 1) i = 1 := by
              field_simp [hg0]
              exact mul_right_cancel₀ hg0 (by linarith [sq (g (m + 1) i)])
            rw [h2, one_pow]
          have hv0 : max (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st.m i)
              (-(((ρ * st.m i / g (m + 1) i) ^ 2 - 1) * st.alpha i)) = 0 := by
            rw [hraw_eq0, h1]
            simp
          have hγ_eq : (traj (m + 2)).gamma i = st.gamma i := by
            dsimp only [st, traj]
            rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma,
              diagGradaGradNextGamma_of_nonneg h0.ge]
          rw [hγ_eq, hv0]
          simpa using le_min le_rfl hγ_le
        · have hγ_eq : (traj (m + 2)).gamma i =
              min (st.gamma i * Real.sqrt (1 -
                diagGradaGradClipV useCapBranch ρ Dinf Ginf (m + 1)
                  (st.alpha i) (st.gamma i) (g (m + 1) i) (st.m i) / st.alpha i)) Dinf := by
            dsimp only [st, traj]
            rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma,
              diagGradaGradNextGamma_of_neg hlt.not_ge]
          have hclip_eq :
              diagGradaGradClipV useCapBranch ρ Dinf Ginf (m + 1)
                (st.alpha i) (st.gamma i) (g (m + 1) i) (st.m i) =
              max (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st.m i)
                (-(((ρ * st.m i / g (m + 1) i) ^ 2 - 1) * st.alpha i)) := by
            have hneg_raw : ¬ 0 ≤ g (m + 1) i ^ 2 - ρ * g (m + 1) i * st.m i :=
              not_le.mpr (hraw_alg ▸ hlt)
            simp only [diagGradaGradClipV_def, hraw_alg, hneg_raw, ↓reduceIte]
            rw [neg_mul]
          rw [hγ_eq, hclip_eq]
      have hA_m_eq : diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i =
          Real.sqrt (st.alpha i) / st.gamma i := rfl
      have hA_next_eq : diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i =
          Real.sqrt (st.alpha i) / (traj (m + 2)).gamma i := by
        have h1 : diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i =
            Real.sqrt ((traj (m + 2)).alpha i) / (traj (m + 2)).gamma i := rfl
        rw [h1, hα_next]
      rw [hA_m_eq, hA_next_eq]
      exact restricted_increase_coord_bound hα_pos hγ_pos hraw hγ_next_pos hγ_next_le

end RestrictedIncrease

/-! ### Recursive and summed gradient-error bounds (Lemmas 9 and 10) -/

section GradientError

/-- **Lemma 9 (`lem:grecursive_bound`)**: for the uniform diagonal GradaGrad trajectory
(`diagGradaGradTraj`, i.e., `useCapBranch = false`) on `X = Optimization.productSet Ω`
(nonempty closed convex factors) with `x₀ ∈ X`, `0 < γ₀ ≤ D_∞`, `0 < ρ`, `0 < G_∞`, `0 ≤ β < 1`,
and `‖g_t‖_∞ ≤ G_∞` for `t ≤ k`, at any step `k ≥ 1` where
`v_{k,i} = g_{k,i}² - ρ g_{k,i} m_{k-1,i} ≥ 0`, for every `q ≥ 2 √(2 + ρ) γ_{k+1,i}²`:
`q A_{k,i} + g_{k,i}² / A_{k+1,i} - ρ g_{k,i} m_{k-1,i} / A_{k,i} ≤ q A_{k+1,i}`. -/
theorem gradient_error_recursive_bound {d : ℕ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Optimization.productSet Ω)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) (i : Fin d)
    (hg : ∀ t ≤ k, |g t i| ≤ Ginf)
    (hv_nn : 0 ≤ g k i ^ 2 - ρ * g k i *
      (diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g k).m i)
    {q : ℝ}
    (hq : 2 * Real.sqrt (2 + ρ) *
      (diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g (k + 1)).gamma i ^ 2 ≤
      q) :
    q * diagGradaGradA false (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g (k - 1) i +
      g k i ^ 2 / diagGradaGradA false (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g k i -
      ρ * g k i *
        (diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g k).m i /
        diagGradaGradA false (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g (k - 1) i ≤
      q * diagGradaGradA false (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g k i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [Nat.succ_eq_add_one] at *
  simp only [Nat.add_sub_cancel]
  set X := Optimization.productSet Ω
  set traj := diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g
  set st1 := traj (m + 1)
  set st2 := traj (m + 2)
  set A_k := diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ g m i
  set A_next := diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i
  have hraw_alg : 0 ≤ diagGradaGradRawV false ρ Dinf Ginf (m + 1)
      (st1.gamma i) (g (m + 1) i) (st1.m i) := by
    simpa [diagGradaGradRawV_def] using hv_nn
  have hγ_eq : st2.gamma i = st1.gamma i := by
    dsimp only [st2, st1, traj]
    rw [diagGradaGradTraj_succ, diagGradaGradStep_gamma, diagGradaGradNextGamma_of_nonneg hraw_alg]
  set γ : ℝ := st1.gamma i
  have hγ_pos : 0 < γ :=
    hγ₀.trans_le (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀ g (m + 1) i).1
  have hα1_pos : 0 < st1.alpha i :=
    diagGradaGrad_alpha_succ_pos false X γ₀ ρ β Ginf Dinf x₀ g hG m i
  have hα2_eq : st2.alpha i = st1.alpha i + (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i) := by
    dsimp only [st2, st1, traj]
    rw [diagGradaGradTraj_succ, diagGradaGradStep_alpha, diagGradaGradNextAlpha_of_nonneg hraw_alg,
      diagGradaGradRawV_false_succ]
  have hα2_pos : 0 < st2.alpha i := by linarith
  have hAk_eq : A_k = Real.sqrt (st1.alpha i) / γ := rfl
  have hAnext_eq : A_next = Real.sqrt (st2.alpha i) / γ := by
    have h1 : A_next = Real.sqrt (st2.alpha i) / st2.gamma i := rfl
    rw [h1, hγ_eq]
  have hAk_pos : 0 < A_k := div_pos (Real.sqrt_pos.mpr hα1_pos) hγ_pos
  have hAnext_pos : 0 < A_next := by
    rw [hAnext_eq]
    exact div_pos (Real.sqrt_pos.mpr hα2_pos) hγ_pos
  have hAk_le_Anext : A_k ≤ A_next := by
    rw [hAk_eq, hAnext_eq]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hγ_pos.le
  -- Bound `α_{k+1} ≤ (2 + ρ) * α_k`, hence `1 / A_k ≤ √(2 + ρ) / A_{k+1}`.
  have hα2_le : st2.alpha i ≤ (2 + ρ) * st1.alpha i := by
    have hG_le : Ginf ^ 2 ≤ st1.alpha i :=
      diagGradaGrad_Ginf_sq_le_alpha_succ false X γ₀ ρ β Ginf Dinf x₀ g m i
    have hg1 : |g (m + 1) i| ≤ Ginf := hg (m + 1) le_rfl
    have hg_sq : g (m + 1) i ^ 2 ≤ st1.alpha i :=
      (sq_le_sq.mpr (by simpa [abs_of_pos hG] using hg1)).trans hG_le
    have hm1 : |st1.m i| ≤ Real.sqrt (st1.alpha i) :=
      diagGradaGrad_m_sq_le_alpha_succ false hne hclosed hconv hγ₀ hγD hρ hG
        hβ0 hβ1 hx₀ g m i (fun t ht ↦ hg t (Nat.le_succ_of_le ht))
    have hcross : -(ρ * g (m + 1) i * st1.m i) ≤ ρ * st1.alpha i := by
      calc -(ρ * g (m + 1) i * st1.m i)
          ≤ |-(ρ * g (m + 1) i * st1.m i)| := le_abs_self _
        _ = ρ * |g (m + 1) i| * |st1.m i| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos hρ]
        _ ≤ ρ * Real.sqrt (st1.alpha i) * Real.sqrt (st1.alpha i) := by
            gcongr
            exact hg1.trans (Real.le_sqrt_of_sq_le hG_le)
        _ = ρ * st1.alpha i := by
            rw [mul_assoc, Real.mul_self_sqrt hα1_pos.le]
    rw [hα2_eq]
    linarith
  have hinv_A : 1 / A_k ≤ Real.sqrt (2 + ρ) / A_next := by
    rw [hAk_eq, hAnext_eq, one_div_div, div_div_eq_mul_div,
      div_le_div_iff₀ (Real.sqrt_pos.mpr hα1_pos) (Real.sqrt_pos.mpr hα2_pos)]
    have hsq : Real.sqrt (st2.alpha i) ≤ Real.sqrt (2 + ρ) * Real.sqrt (st1.alpha i) := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt hα2_le
    nlinarith [hγ_pos]
  have hsqrt_rho_ge : 1 ≤ Real.sqrt (2 + ρ) := Real.one_le_sqrt.mpr (by linarith)
  set v : ℝ := g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i
  have hgrad_err : g (m + 1) i ^ 2 / A_next - ρ * g (m + 1) i * st1.m i / A_k ≤
      Real.sqrt (2 + ρ) * (v / A_next) := by
    by_cases hneg : 0 ≤ -(g (m + 1) i * st1.m i)
    · have hterm1 : g (m + 1) i ^ 2 / A_next ≤ Real.sqrt (2 + ρ) * (g (m + 1) i ^ 2 / A_next) :=
        le_mul_of_one_le_left (div_nonneg (sq_nonneg _) hAnext_pos.le) hsqrt_rho_ge
      have hterm2 : -(ρ * g (m + 1) i * st1.m i) / A_k ≤
          Real.sqrt (2 + ρ) * (-(ρ * g (m + 1) i * st1.m i) / A_next) := by
        have hnn : 0 ≤ -(ρ * g (m + 1) i * st1.m i) := by nlinarith
        rw [show -(ρ * g (m + 1) i * st1.m i) / A_k =
          -(ρ * g (m + 1) i * st1.m i) * (1 / A_k) by ring,
          show Real.sqrt (2 + ρ) * (-(ρ * g (m + 1) i * st1.m i) / A_next) =
          -(ρ * g (m + 1) i * st1.m i) * (Real.sqrt (2 + ρ) / A_next) by ring]
        exact mul_le_mul_of_nonneg_left hinv_A hnn
      have hsum : g (m + 1) i ^ 2 / A_next - ρ * g (m + 1) i * st1.m i / A_k =
          g (m + 1) i ^ 2 / A_next + -(ρ * g (m + 1) i * st1.m i) / A_k := by ring
      rw [hsum]
      calc g (m + 1) i ^ 2 / A_next + -(ρ * g (m + 1) i * st1.m i) / A_k
          ≤ Real.sqrt (2 + ρ) * (g (m + 1) i ^ 2 / A_next) +
              Real.sqrt (2 + ρ) * (-(ρ * g (m + 1) i * st1.m i) / A_next) :=
            add_le_add hterm1 hterm2
        _ = Real.sqrt (2 + ρ) * (v / A_next) := by
            dsimp only [v]; ring
    · have hpos_prod : 0 < ρ * g (m + 1) i * st1.m i := by nlinarith
      have hterm2 : -(ρ * g (m + 1) i * st1.m i) / A_k ≤
          -(ρ * g (m + 1) i * st1.m i) / A_next := by
        have hdiv := div_le_div_of_nonneg_left hpos_prod.le hAk_pos hAk_le_Anext
        rw [neg_div, neg_div]
        exact neg_le_neg hdiv
      have hv_div_nn : 0 ≤ v / A_next := div_nonneg hv_nn hAnext_pos.le
      have hsub_le : g (m + 1) i ^ 2 / A_next - ρ * g (m + 1) i * st1.m i / A_k ≤
          g (m + 1) i ^ 2 / A_next - ρ * g (m + 1) i * st1.m i / A_next := by
        have hneg1 : -(ρ * g (m + 1) i * st1.m i) / A_k =
            -(ρ * g (m + 1) i * st1.m i / A_k) := neg_div _ _
        have hneg2 : -(ρ * g (m + 1) i * st1.m i) / A_next =
            -(ρ * g (m + 1) i * st1.m i / A_next) := neg_div _ _
        linarith [hterm2, hneg1, hneg2]
      calc g (m + 1) i ^ 2 / A_next - ρ * g (m + 1) i * st1.m i / A_k
          ≤ g (m + 1) i ^ 2 / A_next - ρ * g (m + 1) i * st1.m i / A_next := hsub_le
        _ = v / A_next := by dsimp only [v]; ring
        _ ≤ Real.sqrt (2 + ρ) * (v / A_next) := le_mul_of_one_le_left hv_div_nn hsqrt_rho_ge
  -- Concavity of `√·`: `√α_k ≤ √α_{k+1} - v / (2 √α_{k+1})`.
  have hsqrt_conc : Real.sqrt (st1.alpha i) ≤
      Real.sqrt (st2.alpha i) - v / (2 * Real.sqrt (st2.alpha i)) := by
    have hsq2_pos : 0 < Real.sqrt (st2.alpha i) := Real.sqrt_pos.mpr hα2_pos
    have hsq_diff : 0 ≤ (Real.sqrt (st2.alpha i) - Real.sqrt (st1.alpha i)) ^ 2 := sq_nonneg _
    have hmul_le : 2 * Real.sqrt (st2.alpha i) * Real.sqrt (st1.alpha i) ≤
        st2.alpha i + st1.alpha i := by
      nlinarith [Real.sq_sqrt hα1_pos.le, Real.sq_sqrt hα2_pos.le]
    have h2 : 2 * Real.sqrt (st2.alpha i) * Real.sqrt (st1.alpha i) ≤
        2 * st2.alpha i - v := by
      have hv_eq : st1.alpha i = st2.alpha i - v := by dsimp only [v]; linarith
      linarith
    have hdiv_le : Real.sqrt (st1.alpha i) + v / (2 * Real.sqrt (st2.alpha i)) ≤
        Real.sqrt (st2.alpha i) := by
      calc Real.sqrt (st1.alpha i) + v / (2 * Real.sqrt (st2.alpha i))
          = (2 * Real.sqrt (st2.alpha i) * Real.sqrt (st1.alpha i) + v) /
              (2 * Real.sqrt (st2.alpha i)) := by field_simp [hsq2_pos.ne']
        _ ≤ (2 * st2.alpha i) / (2 * Real.sqrt (st2.alpha i)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = Real.sqrt (st2.alpha i) := by
            field_simp [hsq2_pos.ne']
            exact (Real.sq_sqrt hα2_pos.le).symm
    linarith
  have hq_nn : 0 ≤ q := le_trans (by positivity) hq
  have hq_Ak : q * A_k ≤ q * A_next - Real.sqrt (2 + ρ) * (v / A_next) := by
    have hq_ge : Real.sqrt (2 + ρ) ≤ q / (2 * γ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hq' : 2 * Real.sqrt (2 + ρ) * γ ^ 2 ≤ q := by simpa [hγ_eq, γ] using hq
      linarith
    have h1 : q * A_k = (q / γ) * Real.sqrt (st1.alpha i) := by rw [hAk_eq]; ring
    have h2 : (q / γ) * (Real.sqrt (st2.alpha i) - v / (2 * Real.sqrt (st2.alpha i))) =
        q * A_next - (q / (2 * γ ^ 2)) * (v / A_next) := by
      rw [hAnext_eq]
      have hsq2_pos : 0 < Real.sqrt (st2.alpha i) := Real.sqrt_pos.mpr hα2_pos
      field_simp [hγ_pos.ne', hsq2_pos.ne']
    have h3 : q * A_k ≤ q * A_next - (q / (2 * γ ^ 2)) * (v / A_next) := by
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_left hsqrt_conc (div_nonneg hq_nn hγ_pos.le)
    have h4 : Real.sqrt (2 + ρ) * (v / A_next) ≤ (q / (2 * γ ^ 2)) * (v / A_next) :=
      mul_le_mul_of_nonneg_right hq_ge (div_nonneg hv_nn hAnext_pos.le)
    linarith
  linarith

/-- **Lemma 10 (`lem:gerror_bound`, coordinatewise form)**: for the uniform diagonal GradaGrad
trajectory (`diagGradaGradTraj`, i.e., `useCapBranch = false`) on `X = Optimization.productSet Ω`
with `x₀ ∈ X`, `0 < γ₀ ≤ D_∞`, `0 < ρ`, `0 < G_∞`, `0 ≤ β < 1`, and `‖g_t‖_∞ ≤ G_∞` for
`t ≤ n`, letting `q_i = 2 √(2 + ρ) γ_{n,i}²`,
`g_{0,i}² / A_{1,i} + ∑_{k=1}^n (g_{k,i}² / A_{k+1,i} - ρ g_{k,i} m_{k-1,i} / A_{k,i})
  ≤ q_i A_{1,i} + (q_i / γ₀) √(α_{n+1,i})`. -/
theorem gradient_error_sum_coord_bound {d : ℕ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Optimization.productSet Ω)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin d)
    (hg : ∀ t ≤ n, |g t i| ≤ Ginf) :
    let traj := diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g
    let A := diagGradaGradA false (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g
    let q_i := 2 * Real.sqrt (2 + ρ) * (traj n).gamma i ^ 2
    g 0 i ^ 2 / A 0 i +
      ∑ k ∈ Finset.Icc 1 n, (g k i ^ 2 / A k i - ρ * g k i * (traj k).m i / A (k - 1) i) ≤
      q_i * A 0 i + (q_i / γ₀) * Real.sqrt ((traj (n + 1)).alpha i) := by
  dsimp only
  set X := Optimization.productSet Ω
  set traj := diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g
  set A := diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ g
  set q_i : ℝ := 2 * Real.sqrt (2 + ρ) * (traj n).gamma i ^ 2
  have hγ_mono_le : ∀ a b : ℕ, a ≤ b → (traj a).gamma i ≤ (traj b).gamma i := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      exact ih.trans (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀ g _ i).2.2
  have hγ_ge : ∀ t, γ₀ ≤ (traj t).gamma i := fun t ↦
    (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀ g t i).1
  -- Inductive bound up to `m ≤ n`:
  -- `S m ≤ q_i * A m i + q_i * ∑ k ∈ Icc 1 m, (if v_{k,i} < 0 then A (k - 1) i - A k i else 0)`.
  have hind : ∀ m ≤ n,
      g 0 i ^ 2 / A 0 i +
        ∑ k ∈ Finset.Icc 1 m, (g k i ^ 2 / A k i - ρ * g k i * (traj k).m i / A (k - 1) i) ≤
        q_i * A m i +
          q_i * ∑ k ∈ Finset.Icc 1 m,
            (if g k i ^ 2 - ρ * g k i * (traj k).m i < 0 then A (k - 1) i - A k i else 0) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero, mul_zero]
      have hA0 : A 0 i = Ginf / γ₀ := by
        have h1 : A 0 i = Real.sqrt ((traj 1).alpha i) / (traj 1).gamma i := rfl
        rw [h1, diagGradaGrad_alpha_one, diagGradaGrad_gamma_one, Real.sqrt_sq hG.le]
      have hA0_pos : 0 < A 0 i := diagGradaGrad_A_pos false X β hγ₀ hγD hρ hG x₀ g 0 i
      have hg0_sq : g 0 i ^ 2 ≤ Ginf ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_pos hG] using hg 0 (Nat.zero_le n))
      have hdiv_le : g 0 i ^ 2 / A 0 i ≤ γ₀ ^ 2 * A 0 i := by
        rw [hA0]
        calc g 0 i ^ 2 / (Ginf / γ₀)
            ≤ Ginf ^ 2 / (Ginf / γ₀) :=
              div_le_div_of_nonneg_right hg0_sq (div_nonneg hG.le hγ₀.le)
          _ = γ₀ ^ 2 * (Ginf / γ₀) := by field_simp [hG.ne', hγ₀.ne']
      have hcoeff : γ₀ ^ 2 ≤ q_i := by
        have hγ0_le : γ₀ ≤ (traj n).gamma i := hγ_ge n
        have hsq_le : γ₀ ^ 2 ≤ (traj n).gamma i ^ 2 :=
          sq_le_sq.mpr (by
            simpa [abs_of_pos hγ₀, abs_of_pos (hγ₀.trans_le hγ0_le)] using hγ0_le)
        have h2sqrt : 1 ≤ 2 * Real.sqrt (2 + ρ) := by
          have h1 : 1 ≤ Real.sqrt (2 + ρ) := Real.one_le_sqrt.mpr (by linarith)
          linarith
        dsimp only [q_i]
        nlinarith [sq_nonneg γ₀]
      exact hdiv_le.trans (mul_le_mul_of_nonneg_right hcoeff hA0_pos.le)
    | succ j ih =>
      have hj_le : j ≤ n := Nat.le_of_succ_le hm
      have ih' := ih hj_le
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      by_cases hneg : g (j + 1) i ^ 2 - ρ * g (j + 1) i * (traj (j + 1)).m i < 0
      · have hri : g (j + 1) i ^ 2 / A (j + 1) i -
            ρ * g (j + 1) i * (traj (j + 1)).m i / A j i ≤ 0 := by
          have h0 := restricted_increase_diag_coord false X hγ₀ hγD hρ hG x₀ g
            (Nat.succ_pos j) i hneg.le
          rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h0
          have hmul : ρ * (traj (j + 1)).m i * g (j + 1) i =
              ρ * g (j + 1) i * (traj (j + 1)).m i := by ring
          rwa [hmul] at h0
        simp only [hneg, ↓reduceIte]
        linarith
      · have hv_nn : 0 ≤ g (j + 1) i ^ 2 - ρ * g (j + 1) i * (traj (j + 1)).m i :=
          le_of_not_gt hneg
        have hγ_succ_eq : (traj (j + 2)).gamma i = (traj (j + 1)).gamma i := by
          have hraw_alg : 0 ≤ diagGradaGradRawV false ρ Dinf Ginf (j + 1)
              ((traj (j + 1)).gamma i) (g (j + 1) i) ((traj (j + 1)).m i) := by
            simpa [diagGradaGradRawV_def] using hv_nn
          dsimp only [traj]
          rw [diagGradaGradTraj_succ, diagGradaGradStep_gamma,
            diagGradaGradNextGamma_of_nonneg hraw_alg]
        have hq_ge : 2 * Real.sqrt (2 + ρ) * (traj (j + 2)).gamma i ^ 2 ≤ q_i := by
          rw [hγ_succ_eq]
          have hγ_le_n : (traj (j + 1)).gamma i ≤ (traj n).gamma i :=
            hγ_mono_le (j + 1) n hm
          have hγ_pos : 0 < (traj (j + 1)).gamma i := hγ₀.trans_le (hγ_ge (j + 1))
          have hsq : (traj (j + 1)).gamma i ^ 2 ≤ (traj n).gamma i ^ 2 :=
            sq_le_sq.mpr (by
              simpa [abs_of_pos hγ_pos, abs_of_pos (hγ_pos.trans_le hγ_le_n)] using hγ_le_n)
          dsimp only [q_i]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        have hrec := gradient_error_recursive_bound hne hclosed hconv hγ₀ hγD hρ hG
          hβ0 hβ1 hx₀ g (Nat.succ_pos j) i (fun t ht ↦ hg t (ht.trans hm)) hv_nn hq_ge
        rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hrec
        simp only [hneg, ↓reduceIte]
        linarith
  have hmain_n := hind n le_rfl
  -- Telescope `A n i + ∑ k ∈ Icc 1 n, (if v_{k,i} < 0 then A (k - 1) i - A k i else 0)`.
  have hA_tele :
      A n i + ∑ k ∈ Finset.Icc 1 n,
        (if g k i ^ 2 - ρ * g k i * (traj k).m i < 0 then A (k - 1) i - A k i else 0) ≤
      A 0 i + Real.sqrt ((traj (n + 1)).alpha i) / γ₀ := by
    have hsplit : ∀ m : ℕ, A m i = A 0 i + ∑ k ∈ Finset.Icc 1 m, (A k i - A (k - 1) i) := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Nat.add_sub_cancel]
        linear_combination ih
    have hsqrt_tele : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc 1 m,
          (Real.sqrt ((traj (k + 1)).alpha i) - Real.sqrt ((traj k).alpha i)) / γ₀ =
          (Real.sqrt ((traj (m + 1)).alpha i) - Real.sqrt ((traj 1).alpha i)) / γ₀ := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        ring
    have hterm_le : ∀ k ∈ Finset.Icc 1 n,
        (A k i - A (k - 1) i) +
          (if g k i ^ 2 - ρ * g k i * (traj k).m i < 0 then A (k - 1) i - A k i else 0) ≤
          (Real.sqrt ((traj (k + 1)).alpha i) - Real.sqrt ((traj k).alpha i)) / γ₀ := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk.1)
      rw [Nat.succ_eq_add_one]
      simp only [Nat.add_sub_cancel]
      by_cases hneg : g (m + 1) i ^ 2 - ρ * g (m + 1) i * (traj (m + 1)).m i < 0
      · simp only [hneg, ↓reduceIte]
        have hα_eq : (traj (m + 2)).alpha i = (traj (m + 1)).alpha i := by
          have hraw_alg : diagGradaGradRawV false ρ Dinf Ginf (m + 1)
              ((traj (m + 1)).gamma i) (g (m + 1) i) ((traj (m + 1)).m i) < 0 := by
            simpa [diagGradaGradRawV_def] using hneg
          dsimp only [traj]
          rw [diagGradaGradTraj_succ, diagGradaGradStep_alpha,
            diagGradaGradNextAlpha_of_neg hraw_alg.not_ge]
        rw [hα_eq]
        ring_nf
        exact le_rfl
      · simp only [hneg, ↓reduceIte, add_zero]
        have hv_nn : 0 ≤ g (m + 1) i ^ 2 - ρ * g (m + 1) i * (traj (m + 1)).m i :=
          le_of_not_gt hneg
        have hγ_eq : (traj (m + 2)).gamma i = (traj (m + 1)).gamma i := by
          have hraw_alg : 0 ≤ diagGradaGradRawV false ρ Dinf Ginf (m + 1)
              ((traj (m + 1)).gamma i) (g (m + 1) i) ((traj (m + 1)).m i) := by
            simpa [diagGradaGradRawV_def] using hv_nn
          dsimp only [traj]
          rw [diagGradaGradTraj_succ, diagGradaGradStep_gamma,
            diagGradaGradNextGamma_of_nonneg hraw_alg]
        have hA_diff : A (m + 1) i - A m i =
            (Real.sqrt ((traj (m + 2)).alpha i) - Real.sqrt ((traj (m + 1)).alpha i)) /
              (traj (m + 1)).gamma i := by
          have h1 : A m i = Real.sqrt ((traj (m + 1)).alpha i) / (traj (m + 1)).gamma i := rfl
          have h2 : A (m + 1) i =
              Real.sqrt ((traj (m + 2)).alpha i) / (traj (m + 2)).gamma i := rfl
          rw [h1, h2, hγ_eq, sub_div]
        have hsq_nn : 0 ≤ Real.sqrt ((traj (m + 2)).alpha i) - Real.sqrt ((traj (m + 1)).alpha i) :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt
            (diagGradaGrad_alpha_mono false X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i))
        rw [hA_diff]
        exact div_le_div_of_nonneg_left hsq_nn hγ₀ (hγ_ge (m + 1))
    rw [hsplit n, add_assoc, ← Finset.sum_add_distrib]
    have hsum_le := (Finset.sum_le_sum hterm_le).trans_eq (hsqrt_tele n)
    have hsqrt_le : (Real.sqrt ((traj (n + 1)).alpha i) - Real.sqrt ((traj 1).alpha i)) / γ₀ ≤
        Real.sqrt ((traj (n + 1)).alpha i) / γ₀ :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.sqrt_nonneg _)) hγ₀.le
    linarith
  have hq_nn : 0 ≤ q_i := by positivity
  calc g 0 i ^ 2 / A 0 i +
        ∑ k ∈ Finset.Icc 1 n, (g k i ^ 2 / A k i - ρ * g k i * (traj k).m i / A (k - 1) i)
      ≤ q_i * (A n i + ∑ k ∈ Finset.Icc 1 n,
          (if g k i ^ 2 - ρ * g k i * (traj k).m i < 0 then A (k - 1) i - A k i else 0)) := by
        linarith
    _ ≤ q_i * (A 0 i + Real.sqrt ((traj (n + 1)).alpha i) / γ₀) :=
        mul_le_mul_of_nonneg_left hA_tele hq_nn
    _ = q_i * A 0 i + (q_i / γ₀) * Real.sqrt ((traj (n + 1)).alpha i) := by ring

/-- **Lemma 10 (`lem:gerror_bound`, vector sum form with uniform `q = 2 √(2 + ρ) D_∞²`)**:
summing over `i : Fin d` and using `γ_{n,i} ≤ D_∞` yields
`∑_{k=0}^n (‖g_k‖_{A_{k+1}⁻¹}² - ρ ⟨m_{k-1}, g_k⟩_{A_k⁻¹})
  ≤ q ∑_{i=1}^d A_{1,i} + (q / γ₀) ∑_{i=1}^d √(α_{n+1,i})` where `q = 2 √(2 + ρ) D_∞²`. -/
theorem gradient_error_sum_bound {d : ℕ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Optimization.productSet Ω)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hg : ∀ t ≤ n, ∀ i : Fin d, |g t i| ≤ Ginf) :
    let traj := diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g
    let A := diagGradaGradA false (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g
    let A_prev : ℕ → Fin d → ℝ := fun k ↦ if k = 0 then fun _ ↦ 1 else A (k - 1)
    let q := 2 * Real.sqrt (2 + ρ) * Dinf ^ 2
    ∑ k ∈ Finset.range (n + 1),
      (diagNormSq (diagInv (A k)) (g k) -
        ρ * diagInner (diagInv (A_prev k)) (g k) (traj k).m) ≤
      q * ∑ i : Fin d, A 0 i +
        (q / γ₀) * ∑ i : Fin d, Real.sqrt ((traj (n + 1)).alpha i) := by
  dsimp only
  set X := Optimization.productSet Ω
  set traj := diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g
  set A := diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ g
  set A_prev : ℕ → Fin d → ℝ := fun k ↦ if k = 0 then fun _ ↦ 1 else A (k - 1)
  set q : ℝ := 2 * Real.sqrt (2 + ρ) * Dinf ^ 2
  have hrange_split : ∀ (m : ℕ) (φ : ℕ → ℝ),
      ∑ k ∈ Finset.range (m + 1), φ k = φ 0 + ∑ k ∈ Finset.Icc 1 m, φ k := by
    intro m φ
    induction m with
    | zero => simp
    | succ j ih =>
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp)]
      ring
  have hcoord_le : ∀ i : Fin d,
      g 0 i ^ 2 / A 0 i +
        ∑ k ∈ Finset.Icc 1 n, (g k i ^ 2 / A k i - ρ * g k i * (traj k).m i / A (k - 1) i) ≤
        q * A 0 i + (q / γ₀) * Real.sqrt ((traj (n + 1)).alpha i) := by
    intro i
    have hc := gradient_error_sum_coord_bound hne hclosed hconv hγ₀ hγD hρ hG
      hβ0 hβ1 hx₀ g n i (fun t ht ↦ hg t ht i)
    set q_i : ℝ := 2 * Real.sqrt (2 + ρ) * (traj n).gamma i ^ 2
    have hγ_ge : 0 < (traj n).gamma i :=
      hγ₀.trans_le (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀ g n i).1
    have hγ_le : (traj n).gamma i ≤ Dinf :=
      (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀ g n i).2.1
    have hqi_le : q_i ≤ q := by
      have hsq : (traj n).gamma i ^ 2 ≤ Dinf ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_pos hγ_ge, abs_of_pos (hγ_ge.trans_le hγ_le)] using hγ_le)
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hA0_nn : 0 ≤ A 0 i :=
      (diagGradaGrad_A_pos false X β hγ₀ hγD hρ hG x₀ g 0 i).le
    have hsq_nn : 0 ≤ Real.sqrt ((traj (n + 1)).alpha i) := Real.sqrt_nonneg _
    have h1 : q_i * A 0 i ≤ q * A 0 i := mul_le_mul_of_nonneg_right hqi_le hA0_nn
    have h2 : (q_i / γ₀) * Real.sqrt ((traj (n + 1)).alpha i) ≤
        (q / γ₀) * Real.sqrt ((traj (n + 1)).alpha i) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqi_le hγ₀.le) hsq_nn
    linarith
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_le i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_i
  rw [Finset.sum_comm] at hsum_i
  rw [hrange_split n]
  have h0_eq : diagNormSq (diagInv (A 0)) (g 0) -
      ρ * diagInner (diagInv (A_prev 0)) (g 0) (traj 0).m =
      ∑ i : Fin d, g 0 i ^ 2 / A 0 i := by
    simp [traj, div_eq_inv_mul]
  have hk_eq : ∑ k ∈ Finset.Icc 1 n,
      (diagNormSq (diagInv (A k)) (g k) - ρ * diagInner (diagInv (A_prev k)) (g k) (traj k).m) =
      ∑ k ∈ Finset.Icc 1 n, ∑ i : Fin d,
        (g k i ^ 2 / A k i - ρ * g k i * (traj k).m i / A (k - 1) i) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk1
    simp only [diagNormSq_def, diagInner_def, diagInv_apply, A_prev, hk0, ↓reduceIte]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h0_eq, hk_eq]
  exact hsum_i

/-- **Counterexample to Lemmas 9 and 10 (`lem:grecursive_bound`, `lem:gerror_bound`) under the
verbatim `γ_{i,k} = D_∞` branch of Algorithm 2**:
on `X = [-1, 1] ⊆ ℝ¹` with convex objective `f(x) = |x_0|`, `x₀ = 1/2`, `x_* = 0`,
`γ₀ = D_∞ = 1`, `G_∞ = 1`, `β = 0`, `ρ = 100`, and closed-loop subgradients
`g_k = sign(x_k) ∈ ∂f(x_k)` (`g₀ = 1`, `g₁ = -1`), the verbatim Algorithm 2 trajectory
`diagGradaGradPaperTraj` (`useCapBranch = true`) satisfies all standing and local assumptions of
the paper (`0 < γ₀ ≤ D_∞`, `ρ > 0`, `G_∞ > 0`, `β ∈ [0, 1)`, `x₀, x_* ∈ X`,
`|x - x_*| ≤ D_∞` on `X`, `f(x_*) ≤ f(x)` on `X`, `|g_t| ≤ G_∞`, and `g_t ∈ ∂f(x_t)` for all
`t`), yet at `k = 1` (`γ_{1,1} = D_∞ = 1`) the branch `v_{1,1} = g_{1,1}² = 1` omits
`-ρ g_{1,1} m_{1,0} = 100`, violating both Lemma 9 at `q = 2 √(2 + ρ) γ_{1,2}²` and Lemma 10 at
`n = 1`, `q = 2 √(2 + ρ) γ_{1,1}²`. -/
theorem capBranch_gradient_error_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin 1)),
      let X : Set (EuclideanSpace ℝ (Fin 1)) :=
        Optimization.productSet (fun _ ↦ Set.Icc (-1 : ℝ) 1)
      let γ₀ : ℝ := 1
      let Dinf : ℝ := 1
      let Ginf : ℝ := 1
      let β : ℝ := 0
      let ρ : ℝ := 100
      let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
      let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
      let traj := diagGradaGradPaperTraj X γ₀ ρ β Ginf Dinf x₀ g
      let A := diagGradaGradA true X γ₀ ρ β Ginf Dinf x₀ g
      let A_prev : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then fun _ ↦ 1 else A (k - 1)
      ConvexOn ℝ Set.univ f ∧
      (0 < γ₀ ∧ γ₀ ≤ Dinf ∧ 0 < ρ ∧ 0 < Ginf ∧ 0 ≤ β ∧ β < 1) ∧
      (x₀ ∈ X ∧ xStar ∈ X ∧ (∀ x ∈ X, ∀ i : Fin 1, |x i - xStar i| ≤ Dinf)) ∧
      (∀ x ∈ X, f xStar ≤ f x) ∧
      (∀ t (i : Fin 1), |g t i| ≤ Ginf) ∧
      (∀ t, g t ∈ Optimization.hilbertSubdiff f ((traj t).x)) ∧
      ¬ (2 * Real.sqrt (2 + ρ) * (traj 2).gamma 0 ^ 2 * A 0 0 +
          g 1 0 ^ 2 / A 1 0 - ρ * g 1 0 * (traj 1).m 0 / A 0 0 ≤
        2 * Real.sqrt (2 + ρ) * (traj 2).gamma 0 ^ 2 * A 1 0) ∧
      ¬ (∑ k ∈ Finset.range 2,
          (diagNormSq (diagInv (A k)) (g k) -
            ρ * diagInner (diagInv (A_prev k)) (g k) (traj k).m) ≤
        (2 * Real.sqrt (2 + ρ) * (traj 1).gamma 0 ^ 2) * ∑ i : Fin 1, A 0 i +
          ((2 * Real.sqrt (2 + ρ) * (traj 1).gamma 0 ^ 2) / γ₀) *
            ∑ i : Fin 1, Real.sqrt ((traj 2).alpha i)) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) :=
    Optimization.productSet (fun _ ↦ Set.Icc (-1 : ℝ) 1)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let subgradAbs : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 ![if 0 ≤ x 0 then (1 : ℝ) else -1]
  let trajRec : ℕ → DiagGradaGradState 1 := fun k ↦
    Nat.rec { alpha := fun _ ↦ 0, gamma := fun _ ↦ 1, z := x₀, x := x₀, m := 0 }
      (fun j st ↦ diagGradaGradStep true X 100 0 1 1 j (subgradAbs st.x) st) k
  let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ subgradAbs (trajRec k).x
  refine ⟨f, g, ?_⟩
  dsimp only
  set traj := diagGradaGradPaperTraj X 1 100 0 1 1 x₀ g
  set A := diagGradaGradA true X 1 100 0 1 1 x₀ g
  set A_prev : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then fun _ ↦ 1 else A (k - 1)
  have htraj_eq : ∀ k, traj k = trajRec k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      have ih' : diagGradaGradGenTraj true X 1 100 0 1 1 x₀ g j = trajRec j := ih
      change diagGradaGradGenTraj true X 1 100 0 1 1 x₀ g (j + 1) =
        diagGradaGradStep true X 100 0 1 1 j (subgradAbs (trajRec j).x) (trajRec j)
      rw [diagGradaGradGenTraj_succ, ih']
  have hconv_f : ConvexOn ℝ Set.univ f := by
    rw [convexOn_iff_forall_pos]
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * u 0 + b * v 0| ≤ |a * u 0| + |b * v 0| := abs_add_le _ _
      _ = a * |u 0| + b * |v 0| := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  have hx₀ : x₀ ∈ X := fun i ↦ by fin_cases i; norm_num [x₀]
  have hxStar : xStar ∈ X := fun i ↦ by fin_cases i; norm_num [xStar]
  have hX_bdd : ∀ x ∈ X, ∀ i : Fin 1, |x i - xStar i| ≤ (1 : ℝ) := by
    intro x hx i
    fin_cases i
    have h1 := (hx 0).1
    have h2 := (hx 0).2
    change |x 0 - 0| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf_min : ∀ x ∈ X, f xStar ≤ f x := by
    intro x _
    simp [f, xStar]
  have hg_bdd : ∀ t (i : Fin 1), |g t i| ≤ (1 : ℝ) := by
    intro t i
    fin_cases i
    simp only [g, subgradAbs]
    split_ifs <;> norm_num
  have hg_subgrad : ∀ t, g t ∈ Optimization.hilbertSubdiff f ((traj t).x) := by
    intro t
    rw [htraj_eq t, Optimization.mem_hilbertSubdiff_iff]
    intro y
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, f, g, subgradAbs, Matrix.cons_val_zero,
      PiLp.sub_apply]
    split_ifs with hx0
    · rw [abs_of_nonneg hx0]
      linarith [le_abs_self (y 0)]
    · have hx0' : (trajRec t).x 0 ≤ 0 := le_of_not_ge hx0
      rw [abs_of_nonpos hx0']
      linarith [neg_le_abs (y 0)]
  have hg0 : g 0 = WithLp.toLp 2 ![1] := by
    ext i
    fin_cases i
    simp [g, trajRec, subgradAbs, x₀]
  have hα1 : (traj 1).alpha 0 = 1 := by simp [traj]
  have hγ1 : (traj 1).gamma 0 = 1 := by simp [traj]
  have hA0 : A 0 0 = 1 := by simp [A, diagGradaGradA_def]
  have hz1_mem : (WithLp.toLp 2 ![-1 / 2] : EuclideanSpace ℝ (Fin 1)) ∈ X :=
    fun i ↦ by fin_cases i; norm_num
  have hz1 : (traj 1).z = WithLp.toLp 2 ![-1 / 2] := by
    rw [diagGradaGrad_z_succ]
    have hin : (traj 0).z -
        diagMul (diagInv (diagGradaGradA true X 1 100 0 1 1 x₀ g 0)) (g 0) =
        WithLp.toLp 2 ![-1 / 2] := by
      ext i
      fin_cases i
      simp [traj, diagGradaGradA_def, x₀, hg0]
      norm_num
    rw [hin, Optimization.metricProj_eq_self hz1_mem]
  have hx1 : (traj 1).x = WithLp.toLp 2 ![-1 / 2] := by
    rw [diagGradaGrad_x_succ, hz1]
    ext i
    fin_cases i
    simp
  have hg1 : g 1 = WithLp.toLp 2 ![-1] := by
    have htx1 : (trajRec 1).x = WithLp.toLp 2 ![-1 / 2] := by rw [← htraj_eq 1, hx1]
    ext i
    fin_cases i
    simp only [g, htx1, subgradAbs, Matrix.cons_val_zero]
    norm_num
  have hm1 : (traj 1).m 0 = 1 := by
    rw [diagGradaGrad_m_succ, hx1]
    simp [diagGradaGradA_def, x₀]
    norm_num
  have hraw1 : diagGradaGradRawV true 100 1 1 1 ((traj 1).gamma 0) (g 1 0) ((traj 1).m 0) = 1 := by
    simp [diagGradaGradRawV_def, hγ1, hg1]
  have hα2 : (traj 2).alpha 0 = 2 := by
    dsimp only [traj]
    rw [diagGradaGradPaperTraj_def, diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
      diagGradaGradNextAlpha_of_nonneg (by linarith)]
    linarith
  have hγ2 : (traj 2).gamma 0 = 1 := by
    dsimp only [traj]
    rw [diagGradaGradPaperTraj_def, diagGradaGradGenTraj_succ, diagGradaGradStep_gamma,
      diagGradaGradNextGamma_of_nonneg (by linarith)]
    exact hγ1
  have hA1 : A 1 0 = Real.sqrt 2 := by
    dsimp only [A]
    rw [diagGradaGradA_def, show (traj 2).alpha 0 = 2 from hα2, show (traj 2).gamma 0 = 1 from hγ2]
    norm_num
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs102_pos : 0 < Real.sqrt 102 := Real.sqrt_pos.mpr (by norm_num)
  have hs102_lt : Real.sqrt 102 < 11 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨hconv_f, by norm_num, ⟨hx₀, hxStar, hX_bdd⟩, hf_min, hg_bdd, hg_subgrad, ?_, ?_⟩
  · intro hle
    have hg1_val : g 1 0 = -1 := by rw [hg1]; rfl
    have hnorm : (2 : ℝ) + 100 = 102 := by norm_num
    rw [hγ2, hA0, hA1, hm1, hg1_val, hnorm] at hle
    have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hs2_pos
    nlinarith
  · intro hle
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
    have hm0_val : (traj 0).m 0 = 0 := rfl
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      diagNormSq_def, diagInner_def, diagInv_apply, hm0_val, hm1] at hle
    norm_num [A_prev, hg0, hg1, x₀] at hle
    rw [hA0, hA1, hγ1, hα2] at hle
    have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hs2_pos
    nlinarith

end GradientError

end Papers.arxiv_2206_06900
