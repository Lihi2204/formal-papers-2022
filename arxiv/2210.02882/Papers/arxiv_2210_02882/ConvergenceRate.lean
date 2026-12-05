module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2210_02882.Convergence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Repaired Ergodic Convergence Rates (Corollary 1 and Balanced Learning Rates)

Formalizes the equal-step-size convergence rate (repaired Corollary 1, `DPSGD_main.tex`,
Section 3.3, lines 345–358 and Section 6, Eqs. `\label{proof_15}`–`\label{proof_20}`) together
with the decoupled balanced learning-rate choice eliminating the exponential $\mu^{\tilde B}$
and local-delay $D$ dependence on $T$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_02882.dpsgdEqualLrConst`,
  `Papers.arxiv_2210_02882.dpsgdBalancedLrConst`: equal- and balanced-learning-rate constants.
- `Papers.arxiv_2210_02882.dpsgd_ergodic_rate_equal_lr`,
  `Papers.arxiv_2210_02882.dpsgd_ergodic_rate_equal_lr_of_one_le`: repaired Corollary 1
  $O(1/\sqrt{T M \tilde B})$ ergodic convergence rate under equal constant step sizes.
- `Papers.arxiv_2210_02882.dpsgd_ergodic_rate_balanced_lr`,
  `Papers.arxiv_2210_02882.dpsgd_ergodic_rate_balanced_lr_of_one_le`,
  `Papers.arxiv_2210_02882.dpsgd_ergodic_rate_balanced_lr_var_add`: decoupled $(\eta, \rho_0)$
  rate bounds removing the $D$-dependent threshold on $T$ and choosing $\mu = 1 + 1/\tilde B$.

## Source correspondence & errata

- `DPSGD_main.tex`, Corollary 1 (lines 345–358) and Section 6, Eqs. `\label{proof_15}`–
  `\label{proof_20}` (lines 684–719).
- Errata (`README.md#formalization-notes`): repairs Corollary 1 to require $\mu > 1$, the repaired
  constant
  `dpsgdEqualLrConst`, the factor $16$ and $8$ stability thresholds for $T$, and the bound
  $(2A + 1)\sqrt{\Delta / (TM\tilde B)}$ (recovering $3A\sqrt{\Delta / (TM\tilde B)}$ when
  $1 \le A$).
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory ProbabilityTheory Matrix Filter

section RateConstants

/-- Repaired Corollary 1 constant $A$ for equal step sizes $\rho_t = \eta$
(`DPSGD_main.tex`, line 350 and Eq. `\label{proof_20}`). -/
noncomputable def dpsgdEqualLrConst (tildeB : ℕ) (α V σ L μRate : ℝ) : ℝ :=
  (2 * L / α ^ 2) *
    (V ^ 2 +
      L * V ^ 2 *
        (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
        (tildeB : ℝ) +
      σ ^ 2 + (1 - α) * V ^ 2)

theorem dpsgdEqualLrConst_def (tildeB : ℕ) (α V σ L μRate : ℝ) :
    dpsgdEqualLrConst tildeB α V σ L μRate =
      (2 * L / α ^ 2) *
        (V ^ 2 +
          L * V ^ 2 *
            (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
            (tildeB : ℝ) +
          σ ^ 2 + (1 - α) * V ^ 2) := by
  rfl

@[simp]
theorem dpsgdEqualLrConst_apply (tildeB : ℕ) (α V σ L μRate : ℝ) :
    dpsgdEqualLrConst tildeB α V σ L μRate =
      (2 * L / α ^ 2) *
        (V ^ 2 +
          L * V ^ 2 *
            (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
            (tildeB : ℝ) +
          σ ^ 2 + (1 - α) * V ^ 2) := by
  rfl

/-- For $\tilde B = 1$ (no multi-step local drift), `dpsgdEqualLrConst` is independent of $\mu$. -/
theorem dpsgdEqualLrConst_one (α V σ L μRate : ℝ) :
    dpsgdEqualLrConst 1 α V σ L μRate =
      (2 * L / α ^ 2) * (V ^ 2 + σ ^ 2 + (1 - α) * V ^ 2) := by
  simp [dpsgdEqualLrConst_apply]

theorem dpsgdEqualLrConst_pos {tildeB : ℕ} {α V σ L μRate : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hV : 0 < V) (hL : 0 < L) (hμ : 1 < μRate) :
    0 < dpsgdEqualLrConst tildeB α V σ L μRate := by
  rw [dpsgdEqualLrConst_apply]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hsb : 0 ≤ ∑ b ∈ Finset.range tildeB,
      (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) := by
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (Nat.cast_nonneg b) ?_
    have hpow : 1 ≤ μRate ^ b := one_le_pow₀ hμ.le
    exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hpow)) (sub_nonneg.mpr hμ.le)
  have hnum : 0 < V ^ 2 +
      L * V ^ 2 *
        (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
        (tildeB : ℝ) +
      σ ^ 2 + (1 - α) * V ^ 2 := by
    have hterm : 0 ≤ L * V ^ 2 *
        (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
        (tildeB : ℝ) := by positivity
    positivity
  positivity

/-- Balanced decoupled learning-rate constant $A_{\mathrm{bal}} = \frac{L}{\alpha^2}(3V^2 +
2\sigma^2 + 2(1 - \alpha)V^2)$ independent of $\tilde B$, $D$, and $\mu$. -/
noncomputable def dpsgdBalancedLrConst (α V σ L : ℝ) : ℝ :=
  (L / α ^ 2) * (3 * V ^ 2 + 2 * σ ^ 2 + 2 * (1 - α) * V ^ 2)

theorem dpsgdBalancedLrConst_def (α V σ L : ℝ) :
    dpsgdBalancedLrConst α V σ L =
      (L / α ^ 2) * (3 * V ^ 2 + 2 * σ ^ 2 + 2 * (1 - α) * V ^ 2) := by
  rfl

@[simp]
theorem dpsgdBalancedLrConst_apply (α V σ L : ℝ) :
    dpsgdBalancedLrConst α V σ L =
      (L / α ^ 2) * (3 * V ^ 2 + 2 * σ ^ 2 + 2 * (1 - α) * V ^ 2) := by
  rfl

theorem dpsgdBalancedLrConst_pos {α V σ L : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hV : 0 < V) (hL : 0 < L) :
    0 < dpsgdBalancedLrConst α V σ L := by
  rw [dpsgdBalancedLrConst_apply]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  positivity

end RateConstants

section ConvergenceRates

variable {d n M tildeB D D' : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
  {readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {idx : ℕ → Fin M → ℕ → Ω → Fin n} {S : Matrix (Fin d) (Fin d) ℝ} {α V σ L μRate : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma dpsgd_zero_gap_ergodic_eq_zero (ρ : ℕ → ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hmin : IsMinOn f Set.univ vStar) (h1 : Assumption1Smooth L f)
    (hgap : f v₀ - f vStar = 0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
        ‖gradient f
          (dpsgdMasterSeq fComp ρ 0 tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ = 0 := by
  have hv_eq : ∀ (t : ℕ) (ω : Ω),
      dpsgdMasterSeq fComp ρ 0 tildeB a τ readMask writeMask idx v₀ t ω = v₀ := by
    intro t ω
    induction t with
    | zero => exact dpsgdMasterSeq_zero fComp ρ 0 tildeB a τ readMask writeMask idx v₀ ω
    | succ t ih =>
      have hsub := dpsgdMasterSeq_succ_sub fComp ρ 0 tildeB a τ readMask writeMask idx v₀ t ω
      simp only [zero_mul, neg_zero, zero_smul] at hsub
      rw [sub_eq_zero.mp hsub, ih]
  have hmin0 : IsMinOn f Set.univ v₀ := by
    intro x hx
    have hfv : f v₀ = f vStar := sub_eq_zero.mp hgap
    rw [hfv]
    exact hmin hx
  have hgrad0 : gradient f v₀ = 0 := (assumption1Smooth_iff.mp h1).2.grad_eq_zero_of_isMin hmin0
  simp_rw [hv_eq, hgrad0]
  simp

private lemma lemma1_denom_pos_and_le {η μRate L : ℝ} {D : ℕ}
    (hμ : 1 < μRate)
    (hbd : η * (μRate * (μRate - 1) +
      9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ≤ (μRate - 1) ^ 2) :
    0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1) ∧
      (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤
        μRate := by
  have hμ0 : 0 < μRate := by linarith
  have hμ1 : 0 < μRate - 1 := sub_pos.mpr hμ
  set den := 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1)
  have hmul_eq : μRate * (μRate - 1) * den =
      μRate * (μRate - 1) - η * (μRate * (μRate - 1) +
        9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) := by
    dsimp only [den]; field_simp [hμ1.ne']; ring
  have hmul_ge : μRate - 1 ≤ μRate * (μRate - 1) * den := by
    have h1 : (μRate - 1) = μRate * (μRate - 1) - (μRate - 1) ^ 2 := by ring
    linarith
  have hdiv : 1 ≤ μRate * den := by
    have hmul' : (μRate - 1) * 1 ≤ (μRate - 1) * (μRate * den) := by linarith
    exact le_of_mul_le_mul_left hmul' hμ1
  have hden_pos : 0 < den := by nlinarith
  exact ⟨hden_pos, (inv_le_iff_one_le_mul₀' hden_pos).mpr (by linarith)⟩

private lemma dpsgd_const_lr_stab {M tildeB D' T : ℕ} {L η ρ₀ : ℝ}
    (hγ1 : 2 * L * (M : ℝ) * tildeB * (η * ρ₀) ≤ 1 / 2)
    (hγ2 : 4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * (η * ρ₀) ^ 2 ≤ 1 / 2) :
    ∀ t < T,
      2 * L * (M : ℝ) * tildeB * η * ρ₀ +
        4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ₀ * (D' : ℝ) *
          ∑ _k ∈ Finset.Icc 1 D', ρ₀ ≤ 1 := fun _ _ ↦ by
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have heq : 2 * L * (M : ℝ) * tildeB * η * ρ₀ +
      4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ₀ * (D' : ℝ) *
        ((D' : ℝ) * ρ₀) =
      2 * L * (M : ℝ) * tildeB * (η * ρ₀) +
      4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * (η * ρ₀) ^ 2 := by ring
  linarith

private lemma dpsgd_const_lr_simplify {M tildeB T D' : ℕ} {Δ η ρ₀ α L V σ μRate C_N : ℝ}
    (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T) (hρ0 : 0 < ρ₀) (hη : 0 < η)
    (hL0 : 0 ≤ L) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hγ2 : 4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * (η * ρ₀) ^ 2 ≤ 1 / 2) :
    let γ := η * ρ₀
    let SB := ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
    2 * Δ / ((M : ℝ) * tildeB * η * α * ∑ _t ∈ Finset.range T, ρ₀) +
        (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α * ∑ _t ∈ Finset.range T, ρ₀)) *
          ∑ t ∈ Finset.range T, ρ₀ *
            (V ^ 2 * SB +
              2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
                ∑ _j ∈ Finset.Ico (t - D') t, ρ₀ ^ 2) +
        (2 * L * η * C_N / (α * ∑ _t ∈ Finset.range T, ρ₀)) *
          ∑ _t ∈ Finset.range T, ρ₀ ^ 2 ≤
      2 * Δ / ((T : ℝ) * M * tildeB * γ * α) +
        2 * η ^ 2 * L ^ 2 * V ^ 2 * SB / ((tildeB : ℝ) * α) +
        γ * (2 * L * (σ ^ 2 + (1 - α) * V ^ 2) / α + 2 * L * C_N / α) := by
  intro γ SB
  have hMR : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hBR : (tildeB : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
  have hTR : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum_ρ : ∑ _t ∈ Finset.range T, ρ₀ = (T : ℝ) * ρ₀ := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_ρ2 : ∑ _t ∈ Finset.range T, ρ₀ ^ 2 = (T : ℝ) * ρ₀ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hσα : 0 ≤ σ ^ 2 + (1 - α) * V ^ 2 := by positivity
  have hdelay_each : ∀ t : ℕ, ∑ _j ∈ Finset.Ico (t - D') t, ρ₀ ^ 2 ≤ (D' : ℝ) * ρ₀ ^ 2 := by
    intro t
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t - (t - D') ≤ D'))
      (sq_nonneg ρ₀)
  have hmid_le : ∑ t ∈ Finset.range T, ρ₀ *
        (V ^ 2 * SB +
          2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
            ∑ _j ∈ Finset.Ico (t - D') t, ρ₀ ^ 2) ≤
      (T : ℝ) * ρ₀ * (V ^ 2 * SB +
        2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) * ((D' : ℝ) * ρ₀ ^ 2)) := by
    calc ∑ t ∈ Finset.range T, ρ₀ * (V ^ 2 * SB +
            2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
              ∑ _j ∈ Finset.Ico (t - D') t, ρ₀ ^ 2)
        ≤ ∑ _t ∈ Finset.range T, ρ₀ * (V ^ 2 * SB +
            2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
              ((D' : ℝ) * ρ₀ ^ 2)) := by
          refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ hρ0.le
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdelay_each t) (by positivity))
      _ = (T : ℝ) * ρ₀ * (V ^ 2 * SB +
            2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
              ((D' : ℝ) * ρ₀ ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hmid_mul := mul_le_mul_of_nonneg_left hmid_le
    (by positivity : 0 ≤ 2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α * ((T : ℝ) * ρ₀)))
  have hterm2b_small : 2 * (M : ℝ) * tildeB * L * (D' : ℝ) * γ ≤ 1 := by
    have hnn : 0 ≤ 2 * (M : ℝ) * tildeB * L * (D' : ℝ) * γ := by positivity
    have hsq : (2 * (M : ℝ) * tildeB * L * (D' : ℝ) * γ) ^ 2 ≤ 1 ^ 2 := by
      have heq : (2 * (M : ℝ) * tildeB * L * (D' : ℝ) * γ) ^ 2 =
          4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * γ ^ 2 := by ring
      linarith
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hterm2b : 4 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) * γ ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) / α ≤
      γ * (2 * L * (σ ^ 2 + (1 - α) * V ^ 2) / α) := by
    have heq1 :
        4 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) * γ ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) / α =
        (2 * (M : ℝ) * tildeB * L * (D' : ℝ) * γ) *
          (γ * (2 * L * (σ ^ 2 + (1 - α) * V ^ 2) / α)) := by ring
    rw [heq1]
    exact mul_le_of_le_one_left (by positivity) hterm2b_small
  have hmid_eq : (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α * ((T : ℝ) * ρ₀))) *
        ((T : ℝ) * ρ₀ * (V ^ 2 * SB +
          2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
            ((D' : ℝ) * ρ₀ ^ 2))) =
      2 * η ^ 2 * L ^ 2 * V ^ 2 * SB / ((tildeB : ℝ) * α) +
        4 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) * γ ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) / α := by
    dsimp only [γ]; field_simp [hBR, hα0.ne', hTR, hρ0.ne']; ring
  have h1_eq : 2 * Δ / ((M : ℝ) * tildeB * η * α * ((T : ℝ) * ρ₀)) =
      2 * Δ / ((T : ℝ) * M * tildeB * γ * α) := by
    dsimp only [γ]; field_simp [hMR, hBR, hη.ne', hα0.ne', hTR, hρ0.ne']
  have h3_eq : (2 * L * η * C_N / (α * ((T : ℝ) * ρ₀))) * ((T : ℝ) * ρ₀ ^ 2) =
      γ * (2 * L * C_N / α) := by
    dsimp only [γ]; field_simp [hα0.ne', hTR, hρ0.ne']
  rw [hsum_ρ, hsum_ρ2, h1_eq, h3_eq]
  linarith

private lemma dpsgd_const_lr_bound (ρ₀ η : ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T) (hρ0 : 0 < ρ₀)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 < η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
    (hγ1 : 2 * L * (M : ℝ) * tildeB * (η * ρ₀) ≤ 1 / 2)
    (hγ2 : 4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * (η * ρ₀) ^ 2 ≤ 1 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f
        (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2
        ∂μ ≤
      2 * (f v₀ - f vStar) / ((T : ℝ) * M * tildeB * (η * ρ₀) * α) +
        2 * η ^ 2 * L ^ 2 * V ^ 2 *
            (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
            ((tildeB : ℝ) * α) +
        (η * ρ₀) * (2 * L * (σ ^ 2 + (1 - α) * V ^ 2) / α + 2 * L * V ^ 2 / α) := by
  rcases assumption1Smooth_iff.mp h1 with ⟨hL0, _⟩
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, _, _, _, hα0, _⟩
  have hρ_sum : 0 < ∑ _t ∈ Finset.range T, ρ₀ := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hT) hρ0
  have hthm := dpsgd_ergodic_grad_bound (fun _ ↦ ρ₀) η v₀ vStar T hM hB (fun _ ↦ hρ0.le)
    hρ_sum hmin h1 h2 h3 h4 h5 h6 hSmoothComp hα1 hη hμ hden hstep
    (dpsgd_const_lr_stab hγ1 hγ2)
  have hlhs : ((∑ _t ∈ Finset.range T, ρ₀)⁻¹ * ∑ t ∈ Finset.range T, ρ₀ *
        ∫ ω, ‖gradient f (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η tildeB a τ readMask writeMask
          idx v₀ t ω)‖ ^ 2 ∂μ) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η
        tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hTR : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    field_simp [hTR, hρ0.ne']
  rw [hlhs] at hthm
  exact hthm.trans (dpsgd_const_lr_simplify hM hB hT hρ0 hη hL0.le hα0 hα1 hγ2)

private lemma dpsgd_const_lr_bound_var_add (ρ₀ η : ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T) (hρ0 : 0 < ρ₀)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 < η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
    (hγ1 : 2 * L * (M : ℝ) * tildeB * (η * ρ₀) ≤ 1 / 2)
    (hγ2 : 4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * (η * ρ₀) ^ 2 ≤ 1 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f
        (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2
        ∂μ ≤
      2 * (f v₀ - f vStar) / ((T : ℝ) * M * tildeB * (η * ρ₀) * α) +
        2 * η ^ 2 * L ^ 2 * V ^ 2 *
            (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
            ((tildeB : ℝ) * α) +
        (η * ρ₀) * (4 * L * (σ ^ 2 + (1 - α) * V ^ 2) / α) := by
  rcases assumption1Smooth_iff.mp h1 with ⟨hL0, _⟩
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, _, _, _, hα0, _⟩
  have hρ_sum : 0 < ∑ _t ∈ Finset.range T, ρ₀ := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hT) hρ0
  have hthm := dpsgd_ergodic_grad_bound_var_add (fun _ ↦ ρ₀) η v₀ vStar T hM hB (fun _ ↦ hρ0.le)
    hρ_sum hmin h1 h2 h3 h4 h5 h6 hSmoothComp hα1 hη hμ hden hstep
    (dpsgd_const_lr_stab hγ1 hγ2)
  have hlhs : ((∑ _t ∈ Finset.range T, ρ₀)⁻¹ * ∑ t ∈ Finset.range T, ρ₀ *
        ∫ ω, ‖gradient f (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η tildeB a τ readMask writeMask
          idx v₀ t ω)‖ ^ 2 ∂μ) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η
        tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hTR : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    field_simp [hTR, hρ0.ne']
  rw [hlhs] at hthm
  refine hthm.trans ((dpsgd_const_lr_simplify hM hB hT hρ0 hη hL0.le hα0 hα1 hγ2).trans_eq ?_)
  ring

private lemma equal_lr_gamma_bounds {M tildeB D' T : ℕ} {Δ A α L γ : ℝ}
    (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T) (hΔ : 0 < Δ) (hA : 0 < A) (hα : 0 < α)
    (hγ : γ = Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * M * tildeB)))
    (hT1 : 16 * (M : ℝ) * tildeB * L ^ 2 * Δ / (A ^ 2 * α ^ 2) ≤ T)
    (hT2 : (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * (8 * Δ) / (A ^ 2 * α ^ 2) ≤ T) :
    2 * L * (M : ℝ) * tildeB * γ ≤ 1 / 2 ∧
      4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * γ ^ 2 ≤ 1 / 2 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hγ_nn : 0 ≤ γ := by rw [hγ]; positivity
  have hγ_sq : γ ^ 2 = Δ / (A ^ 2 * α ^ 2 * ((T : ℝ) * M * tildeB)) := by
    rw [hγ, div_pow, Real.sq_sqrt hΔ.le, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (T : ℝ) * M * tildeB)]
  have hden_pos : 0 < A ^ 2 * α ^ 2 * ((T : ℝ) * M * tildeB) := by positivity
  have h1_sq : (4 * L * (M : ℝ) * tildeB * γ) ^ 2 ≤ 1 ^ 2 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < A ^ 2 * α ^ 2)).mp hT1
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (M : ℝ) * tildeB)
    have h16 : 16 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * Δ ≤
        A ^ 2 * α ^ 2 * ((T : ℝ) * M * tildeB) := by linarith
    have hle : 16 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * γ ^ 2 ≤ 1 := by
      rw [hγ_sq, ← mul_div_assoc, div_le_one hden_pos]; linarith
    have heq : (4 * L * (M : ℝ) * tildeB * γ) ^ 2 =
        16 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * γ ^ 2 := by ring
    linarith
  have h1 : 2 * L * (M : ℝ) * tildeB * γ ≤ 1 / 2 := by
    have h4 := (abs_le_of_sq_le_sq' h1_sq zero_le_one).2
    linarith
  have h2 : 4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * γ ^ 2 ≤ 1 / 2 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < A ^ 2 * α ^ 2)).mp hT2
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (M : ℝ) * tildeB)
    have h8 : 8 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * Δ ≤
        A ^ 2 * α ^ 2 * ((T : ℝ) * M * tildeB) := by linarith
    have hle : 8 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * γ ^ 2 ≤ 1 := by
      rw [hγ_sq, ← mul_div_assoc, div_le_one hden_pos]; linarith
    linarith
  exact ⟨h1, h2⟩

private lemma equal_lr_main_sum_eq {M tildeB T : ℕ} {Δ A α γ : ℝ}
    (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T) (hΔ : 0 < Δ) (hA : 0 < A) (hα : 0 < α)
    (hγ : γ = Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * M * tildeB))) :
    2 * Δ / ((T : ℝ) * M * tildeB * γ * α) + γ * α * A =
      (2 * A + 1) * Real.sqrt (Δ / ((T : ℝ) * M * tildeB)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTMB : 0 < (T : ℝ) * M * tildeB := by positivity
  have hsΔ : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hsT : Real.sqrt ((T : ℝ) * M * tildeB) ≠ 0 := (Real.sqrt_pos.mpr hTMB).ne'
  rw [hγ, Real.sqrt_div hΔ.le]
  have h1 : 2 * Δ / ((T : ℝ) * M * tildeB *
      (Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * M * tildeB))) * α) =
      2 * A * (Real.sqrt Δ / Real.sqrt ((T : ℝ) * M * tildeB)) := by
    have hsq1 : Δ = Real.sqrt Δ * Real.sqrt Δ := (Real.mul_self_sqrt hΔ.le).symm
    have hsq2 : (T : ℝ) * M * tildeB =
        Real.sqrt ((T : ℝ) * M * tildeB) * Real.sqrt ((T : ℝ) * M * tildeB) :=
      (Real.mul_self_sqrt hTMB.le).symm
    calc 2 * Δ / ((T : ℝ) * M * tildeB *
          (Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * M * tildeB))) * α)
        = 2 * (Real.sqrt Δ * Real.sqrt Δ) / ((Real.sqrt ((T : ℝ) * M * tildeB) *
            Real.sqrt ((T : ℝ) * M * tildeB)) *
            (Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * M * tildeB))) * α) := by
          rw [← hsq1, ← hsq2]
      _ = 2 * A * (Real.sqrt Δ / Real.sqrt ((T : ℝ) * M * tildeB)) := by
          field_simp [hsΔ, hsT, hA.ne', hα.ne']
  have h2 : Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * M * tildeB)) * α * A =
      Real.sqrt Δ / Real.sqrt ((T : ℝ) * M * tildeB) := by
    field_simp [hA.ne', hα.ne', hsT]
  rw [h1, h2]; ring

/-- **Repaired Corollary 1** (`DPSGD_main.tex`, Corollary 1, lines 345–358 and Section 6,
Eqs. `\label{proof_15}`–`\label{proof_20}`): with equal constant learning rates
$\rho_t = \eta = \sqrt{\sqrt{\Delta}/(A \alpha \sqrt{TM\tilde B})}$, $\mu > 1$, the repaired
constant $A = \mathrm{dpsgdEqualLrConst}$, and the repaired $T$ thresholds (including the factor
$16$ and $8$ stability bounds), the ergodic expected squared gradient norm satisfies
$\frac{1}{T}\sum_{t<T}\mathbb{E}\|\nabla f(v_t)\|^2 \le (2A + 1)\sqrt{\Delta / (TM\tilde B)}$. -/
theorem dpsgd_ergodic_rate_equal_lr (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hV : 0 < V) (hμ : 1 < μRate)
    {A η : ℝ} (hA : A = dpsgdEqualLrConst tildeB α V σ L μRate)
    (hη : η = Real.sqrt (Real.sqrt (f v₀ - f vStar) /
      (A * α * Real.sqrt ((T : ℝ) * M * tildeB))))
    (hT1 : 16 * (M : ℝ) * tildeB * L ^ 2 * (f v₀ - f vStar) / (A ^ 2 * α ^ 2) ≤ T)
    (hT2 : 8 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * (f v₀ - f vStar) / (A ^ 2 * α ^ 2) ≤ T)
    (hT3 : (f v₀ - f vStar) * (μRate * (μRate - 1) +
        9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ^ 4 /
      ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8) ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
        ‖gradient f
          (dpsgdMasterSeq fComp (fun _ ↦ η) η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2
        ∂μ ≤
      (2 * A + 1) * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * M * tildeB)) := by
  rcases assumption1Smooth_iff.mp h1 with ⟨hL, _⟩
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, _, _, _, hα, _⟩
  have hApos : 0 < A := hA ▸ dpsgdEqualLrConst_pos hα hα1 hV hL hμ
  have hΔ_nn : 0 ≤ f v₀ - f vStar := sub_nonneg.mpr (hmin (Set.mem_univ v₀))
  rcases hΔ_nn.eq_or_lt with hΔ0 | hΔ
  · have hη0 : η = 0 := by rw [hη, ← hΔ0]; simp
    rw [hη0, dpsgd_zero_gap_ergodic_eq_zero _ v₀ vStar T hmin h1 hΔ0.symm]
    positivity
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have harg_pos :
        0 < Real.sqrt (f v₀ - f vStar) / (A * α * Real.sqrt ((T : ℝ) * M * tildeB)) := by
      positivity
    have hη_pos : 0 < η := by rw [hη]; exact Real.sqrt_pos.mpr harg_pos
    have hη_sq :
        η * η = Real.sqrt (f v₀ - f vStar) / (A * α * Real.sqrt ((T : ℝ) * M * tildeB)) := by
      rw [hη]; exact Real.mul_self_sqrt harg_pos.le
    have hT2' : (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * (8 * (f v₀ - f vStar)) /
        (A ^ 2 * α ^ 2) ≤ T := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hT2
    obtain ⟨hγ1, hγ2⟩ := equal_lr_gamma_bounds hM hB hT hΔ hApos hα hη_sq hT1 hT2'
    have h1μ : 1 < μRate := hμ
    have hμ1 : 0 < μRate - 1 := sub_pos.mpr h1μ
    have hpow_ge : 1 ≤ μRate ^ (D + 1) := one_le_pow₀ h1μ.le
    set K := μRate * (μRate - 1) +
      9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)
    have hK_pos : 0 < K := by
      have hsec : 0 ≤ 9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1) := by
        have : 0 ≤ μRate ^ (D + 1) - 1 := sub_nonneg.mpr hpow_ge
        positivity
      have hfst : 0 < μRate * (μRate - 1) := by positivity
      linarith
    have hη4_eq : η ^ 4 = (f v₀ - f vStar) / (A ^ 2 * α ^ 2 * ((T : ℝ) * M * tildeB)) := by
      have heq : η ^ 4 = (η * η) ^ 2 := by ring
      rw [heq, hη_sq, div_pow, Real.sq_sqrt hΔ_nn, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (T : ℝ) * M * tildeB)]
    have hη4_le : η ^ 4 ≤ (μRate - 1) ^ 8 / K ^ 4 := by
      have hden_t3 : 0 < (M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8 := by positivity
      have hmul := (div_le_iff₀ hden_t3).mp hT3
      have hstep1 : (f v₀ - f vStar) * K ^ 4 ≤
          (μRate - 1) ^ 8 * (A ^ 2 * α ^ 2 * ((T : ℝ) * M * tildeB)) := by linarith
      rw [hη4_eq]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hstep1
    have hηK_le : η * K ≤ (μRate - 1) ^ 2 := by
      have hpow4 : (η * K) ^ 4 ≤ ((μRate - 1) ^ 2) ^ 4 := by
        calc (η * K) ^ 4 = η ^ 4 * K ^ 4 := by ring
          _ ≤ ((μRate - 1) ^ 8 / K ^ 4) * K ^ 4 :=
            mul_le_mul_of_nonneg_right hη4_le (by positivity)
          _ = ((μRate - 1) ^ 2) ^ 4 := by field_simp [hK_pos.ne']
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
    obtain ⟨hden, hstep⟩ := lemma1_denom_pos_and_le h1μ hηK_le
    have hbound := dpsgd_const_lr_bound η η v₀ vStar T hM hB hT hη_pos hmin h1 h2 h3 h4 h5 h6
      hSmoothComp hα1 hη_pos h1μ hden hstep hγ1 hγ2
    set SB := ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
    have hconst_eq : 2 * η ^ 2 * L ^ 2 * V ^ 2 * SB / ((tildeB : ℝ) * α) +
        (η * η) * (2 * L * (σ ^ 2 + (1 - α) * V ^ 2) / α + 2 * L * V ^ 2 / α) =
        (η * η) * α * A := by
      rw [hA, dpsgdEqualLrConst_apply, show η ^ 2 = η * η from sq η]
      change 2 * (η * η) * L ^ 2 * V ^ 2 * SB / ((tildeB : ℝ) * α) +
          (η * η) * (2 * L * (σ ^ 2 + (1 - α) * V ^ 2) / α + 2 * L * V ^ 2 / α) =
        (η * η) * α * ((2 * L / α ^ 2) *
          (V ^ 2 + L * V ^ 2 * SB / (tildeB : ℝ) + σ ^ 2 + (1 - α) * V ^ 2))
      field_simp [hBpos.ne', hα.ne']
      ring
    have hrhs := equal_lr_main_sum_eq hM hB hT hΔ hApos hα hη_sq
    linarith [hbound, hconst_eq, hrhs]

/-- Under the additional intended condition $1 \le A$, repaired Corollary 1 recovers the exact
paper constant $3A\sqrt{(f(v_0) - f(v_*)) / (TM\tilde B)}$ (`DPSGD_main.tex`, line 357). -/
theorem dpsgd_ergodic_rate_equal_lr_of_one_le (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hV : 0 < V) (hμ : 1 < μRate)
    {A η : ℝ} (hA : A = dpsgdEqualLrConst tildeB α V σ L μRate) (hA1 : 1 ≤ A)
    (hη : η = Real.sqrt (Real.sqrt (f v₀ - f vStar) /
      (A * α * Real.sqrt ((T : ℝ) * M * tildeB))))
    (hT1 : 16 * (M : ℝ) * tildeB * L ^ 2 * (f v₀ - f vStar) / (A ^ 2 * α ^ 2) ≤ T)
    (hT2 : 8 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * (f v₀ - f vStar) / (A ^ 2 * α ^ 2) ≤ T)
    (hT3 : (f v₀ - f vStar) * (μRate * (μRate - 1) +
        9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ^ 4 /
      ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8) ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
        ‖gradient f
          (dpsgdMasterSeq fComp (fun _ ↦ η) η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2
        ∂μ ≤
      3 * A * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * M * tildeB)) := by
  have hrate := dpsgd_ergodic_rate_equal_lr v₀ vStar T hM hB hT hmin h1 h2 h3 h4 h5 h6
    hSmoothComp hα1 hV hμ hA hη hT1 hT2 hT3
  exact hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

private lemma sb_le_two_mul_cube {tildeB : ℕ} (hB : 0 < tildeB) :
    let μRate := 1 + (tildeB : ℝ)⁻¹
    ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) ≤
      2 * (tildeB : ℝ) ^ 3 := by
  intro μRate
  have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
  have hB1 : (1 : ℝ) ≤ tildeB := by exact_mod_cast hB
  have hμ1 : 1 ≤ μRate := by dsimp only [μRate]; linarith [inv_pos.mpr hBpos]
  have hμ2 : μRate ≤ 2 := by
    dsimp only [μRate]
    have : (tildeB : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    linarith
  have hpow_B : μRate ^ tildeB ≤ 3 := by
    have hadd : μRate ≤ Real.exp (tildeB : ℝ)⁻¹ := by
      rw [show μRate = (tildeB : ℝ)⁻¹ + 1 by dsimp only [μRate]; ring]
      exact Real.add_one_le_exp _
    have hpow : μRate ^ tildeB ≤ (Real.exp (tildeB : ℝ)⁻¹) ^ tildeB :=
      pow_le_pow_left₀ (by linarith) hadd tildeB
    have hexp : (Real.exp (tildeB : ℝ)⁻¹) ^ tildeB = Real.exp 1 := by
      rw [← Real.exp_nat_mul, mul_inv_cancel₀ hBpos.ne']
    rw [hexp] at hpow
    exact hpow.trans (by linarith [Real.exp_one_lt_d9])
  have hterm : ∀ b ∈ Finset.range tildeB,
      (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) ≤ (b : ℝ) * (4 * (tildeB : ℝ)) := by
    intro b hb
    have hb_le : b ≤ tildeB := (Finset.mem_range.mp hb).le
    have hpow_b : μRate ^ b ≤ 3 := (pow_le_pow_right₀ hμ1 hb_le).trans hpow_B
    have hdiff : μRate - 1 = (tildeB : ℝ)⁻¹ := by dsimp only [μRate]; ring
    have hfrac : μRate * (μRate ^ b - 1) / (μRate - 1) ≤ 4 * (tildeB : ℝ) := by
      rw [hdiff, div_inv_eq_mul]
      have h1 : μRate * (μRate ^ b - 1) ≤ 2 * (3 - 1) :=
        mul_le_mul hμ2 (by linarith) (sub_nonneg.mpr (one_le_pow₀ hμ1)) zero_le_two
      nlinarith
    exact mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg b)
  have hsum_nat : 2 * ∑ b ∈ Finset.range tildeB, b ≤ tildeB ^ 2 := by
    clear hB hBpos hB1 hμ1 hμ2 hpow_B hterm
    induction tildeB with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; nlinarith
  have hsum_real : ∑ b ∈ Finset.range tildeB, (b : ℝ) ≤ (tildeB : ℝ) ^ 2 / 2 := by
    have hcast : ((2 * ∑ b ∈ Finset.range tildeB, b : ℕ) : ℝ) ≤ ((tildeB ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsum_nat
    push_cast at hcast
    linarith
  calc ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
      ≤ ∑ b ∈ Finset.range tildeB, (b : ℝ) * (4 * (tildeB : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ b ∈ Finset.range tildeB, (b : ℝ)) * (4 * (tildeB : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((tildeB : ℝ) ^ 2 / 2) * (4 * (tildeB : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum_real (by positivity)
    _ = 2 * (tildeB : ℝ) ^ 3 := by ring

private lemma balanced_lr_eta_rho_exists {tildeB D : ℕ} {L V γ cap : ℝ}
    (hB : 0 < tildeB) (hL : 0 < L) (hγ : 0 < γ) (hcap : 0 < cap) :
    let μRate := 1 + (tildeB : ℝ)⁻¹
    let SB := ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
    ∃ η ρ₀ : ℝ, 0 < η ∧ 0 < ρ₀ ∧ η * ρ₀ = γ ∧
      0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1) ∧
      (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤
        μRate ∧
      2 * η ^ 2 * L ^ 2 * V ^ 2 * SB / (tildeB : ℝ) ≤ L * V ^ 2 * cap := by
  intro μRate SB
  have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
  have h1μ : 1 < μRate := by dsimp only [μRate]; linarith [inv_pos.mpr hBpos]
  have hμ1 : 0 < μRate - 1 := sub_pos.mpr h1μ
  have hpow_ge : 1 ≤ μRate ^ (D + 1) := one_le_pow₀ h1μ.le
  let K : ℝ := μRate * (μRate - 1) +
    9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)
  have hK_pos : 0 < K := by
    have hsec : 0 ≤ 9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1) := by
      have : 0 ≤ μRate ^ (D + 1) - 1 := sub_nonneg.mpr hpow_ge
      positivity
    have hfst : 0 < μRate * (μRate - 1) := by positivity
    linarith
  let η₁ : ℝ := (μRate - 1) ^ 2 / K
  let η₂ : ℝ := Real.sqrt (cap * tildeB / (2 * L * (2 * (tildeB : ℝ) ^ 3 + 1)))
  have hη1_pos : 0 < η₁ := by dsimp only [η₁]; positivity
  have hη2_pos : 0 < η₂ := Real.sqrt_pos.mpr (by positivity)
  let η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη1_pos hη2_pos
  let ρ₀ : ℝ := γ / η
  have hρ0_pos : 0 < ρ₀ := div_pos hγ hη_pos
  have hηγ : η * ρ₀ = γ := mul_div_cancel₀ γ hη_pos.ne'
  have hηK_le : η * K ≤ (μRate - 1) ^ 2 := by
    have hle : η ≤ (μRate - 1) ^ 2 / K := min_le_left _ _
    exact (le_div_iff₀ hK_pos).mp hle
  obtain ⟨hden, hstep⟩ := lemma1_denom_pos_and_le h1μ hηK_le
  have hSB_le : SB ≤ 2 * (tildeB : ℝ) ^ 3 := sb_le_two_mul_cube hB
  have hη_sq_le : η ^ 2 ≤ cap * tildeB / (2 * L * (2 * (tildeB : ℝ) ^ 3 + 1)) := by
    have hle : η ≤ η₂ := min_le_right _ _
    have hsq : η ^ 2 ≤ η₂ ^ 2 := sq_le_sq' (by linarith) hle
    rwa [show η₂ ^ 2 = cap * tildeB / (2 * L * (2 * (tildeB : ℝ) ^ 3 + 1)) from
      Real.sq_sqrt (by positivity)] at hsq
  have hSB_nn : 0 ≤ SB := Finset.sum_nonneg fun b _ ↦
    mul_nonneg (Nat.cast_nonneg b) (div_nonneg
      (mul_nonneg (by linarith) (sub_nonneg.mpr (one_le_pow₀ h1μ.le))) hμ1.le)
  have h1_le : 2 * η ^ 2 * L * SB / (tildeB : ℝ) ≤ cap := by
    have hnum_le : 2 * η ^ 2 * L * SB ≤
        2 * (cap * tildeB / (2 * L * (2 * (tildeB : ℝ) ^ 3 + 1))) * L *
          (2 * (tildeB : ℝ) ^ 3 + 1) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hη_sq_le zero_le_two) hL.le)
        (by linarith) hSB_nn (by positivity)
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hBpos.le
    have hsimp : 2 * (cap * tildeB / (2 * L * (2 * (tildeB : ℝ) ^ 3 + 1))) * L *
        (2 * (tildeB : ℝ) ^ 3 + 1) / (tildeB : ℝ) = cap := by
      have hpoly : 2 * (tildeB : ℝ) ^ 3 + 1 ≠ 0 := by positivity
      field_simp [hBpos.ne', hL.ne', hpoly]
    linarith
  have hSB_term : 2 * η ^ 2 * L ^ 2 * V ^ 2 * SB / (tildeB : ℝ) ≤ L * V ^ 2 * cap := by
    have hmul := mul_le_mul_of_nonneg_right h1_le (mul_nonneg hL.le (sq_nonneg V))
    refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_) <;> ring
  exact ⟨η, ρ₀, hη_pos, hρ0_pos, hηγ, hden, hstep, hSB_term⟩

/-- **Balanced decoupled learning-rate convergence theorem**: by choosing $\mu = 1 + 1/\tilde B$
and decoupling the local step size $\eta$ from the master step size $\rho_0$ while holding
$\eta \rho_0 = \sqrt{\Delta} / (A_{\mathrm{bal}} \alpha \sqrt{TM\tilde B})$, both the
exponential $\mu^{\tilde B}$ factor and the local-delay $D$-threshold on $T$ are eliminated,
leaving only $D'$-dependent conditions on $T$. -/
theorem dpsgd_ergodic_rate_balanced_lr (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hV : 0 < V)
    {Abal : ℝ} (hAbal : Abal = dpsgdBalancedLrConst α V σ L)
    (hT1 : 16 * (M : ℝ) * tildeB * L ^ 2 * (f v₀ - f vStar) / (Abal ^ 2 * α ^ 2) ≤ T)
    (hT2 : 8 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * (f v₀ - f vStar) /
      (Abal ^ 2 * α ^ 2) ≤ T) :
    ∃ η ρ₀ : ℝ, 0 ≤ η ∧ 0 ≤ ρ₀ ∧
      (0 < f v₀ - f vStar → 0 < η ∧ 0 < ρ₀) ∧
      η * ρ₀ = Real.sqrt (f v₀ - f vStar) / (Abal * α * Real.sqrt ((T : ℝ) * M * tildeB)) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
          ‖gradient f
            (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2
          ∂μ ≤
        (2 * Abal + 1) * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * M * tildeB)) := by
  rcases assumption1Smooth_iff.mp h1 with ⟨hL, _⟩
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, _, _, _, hα, _⟩
  have hApos : 0 < Abal := hAbal ▸ dpsgdBalancedLrConst_pos hα hα1 hV hL
  have hΔ_nn : 0 ≤ f v₀ - f vStar := sub_nonneg.mpr (hmin (Set.mem_univ v₀))
  rcases hΔ_nn.eq_or_lt with hΔ0 | hΔ
  · refine ⟨0, 0, le_rfl, le_rfl, fun h ↦ absurd hΔ0.symm h.ne', by rw [← hΔ0]; simp, ?_⟩
    rw [dpsgd_zero_gap_ergodic_eq_zero _ v₀ vStar T hmin h1 hΔ0.symm]
    positivity
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    let γ : ℝ := Real.sqrt (f v₀ - f vStar) / (Abal * α * Real.sqrt ((T : ℝ) * M * tildeB))
    have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
    let μRate : ℝ := 1 + (tildeB : ℝ)⁻¹
    have h1μ : 1 < μRate := by dsimp only [μRate]; linarith [inv_pos.mpr hBpos]
    obtain ⟨η, ρ₀, hη_pos, hρ0_pos, hηγ, hden, hstep, hSB_base⟩ :=
      balanced_lr_eta_rho_exists (D := D) (V := V) hB hL hγ_pos hγ_pos
    have hT2' : (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * (8 * (f v₀ - f vStar)) /
        (Abal ^ 2 * α ^ 2) ≤ T := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hT2
    obtain ⟨hγ1, hγ2⟩ := equal_lr_gamma_bounds hM hB hT hΔ hApos hα hηγ hT1 hT2'
    have hbound := dpsgd_const_lr_bound ρ₀ η v₀ vStar T hM hB hT hρ0_pos hmin h1 h2 h3 h4 h5 h6
      hSmoothComp hα1 hη_pos h1μ hden hstep hγ1 hγ2
    have hSB_term :
        2 * η ^ 2 * L ^ 2 * V ^ 2 *
            (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
            ((tildeB : ℝ) * α) ≤
          γ * (L * V ^ 2 / α) := by
      have hdiv := div_le_div_of_nonneg_right hSB_base hα.le
      refine hdiv.trans_eq' (by ring) |>.trans_eq (by ring)
    have hconst_eq : γ * (L * V ^ 2 / α) +
        γ * (2 * L * (σ ^ 2 + (1 - α) * V ^ 2) / α + 2 * L * V ^ 2 / α) =
        γ * α * Abal := by
      rw [hAbal, dpsgdBalancedLrConst_apply]
      field_simp [hα.ne']; ring
    have hrhs := equal_lr_main_sum_eq hM hB hT hΔ hApos hα rfl
    refine ⟨η, ρ₀, hη_pos.le, hρ0_pos.le, fun _ ↦ ⟨hη_pos, hρ0_pos⟩, hηγ, ?_⟩
    rw [hηγ] at hbound
    dsimp only [γ] at hbound hSB_term hconst_eq
    linarith [hbound, hSB_term, hconst_eq, hrhs]

/-- Under $1 \le A_{\mathrm{bal}}$, balanced decoupled learning rates give the exact rate bound
$3 A_{\mathrm{bal}} \sqrt{\Delta / (TM\tilde B)}$ free of $\mu^{\tilde B}$ and $D$-thresholds
on $T$. -/
theorem dpsgd_ergodic_rate_balanced_lr_of_one_le (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hV : 0 < V)
    {Abal : ℝ} (hAbal : Abal = dpsgdBalancedLrConst α V σ L) (hA1 : 1 ≤ Abal)
    (hT1 : 16 * (M : ℝ) * tildeB * L ^ 2 * (f v₀ - f vStar) / (Abal ^ 2 * α ^ 2) ≤ T)
    (hT2 : 8 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * (f v₀ - f vStar) /
      (Abal ^ 2 * α ^ 2) ≤ T) :
    ∃ η ρ₀ : ℝ, 0 ≤ η ∧ 0 ≤ ρ₀ ∧
      (0 < f v₀ - f vStar → 0 < η ∧ 0 < ρ₀) ∧
      η * ρ₀ = Real.sqrt (f v₀ - f vStar) / (Abal * α * Real.sqrt ((T : ℝ) * M * tildeB)) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
          ‖gradient f
            (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2
          ∂μ ≤
        3 * Abal * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * M * tildeB)) := by
  obtain ⟨η, ρ₀, hη0, hρ0, hpos, hprod, hrate⟩ :=
    dpsgd_ergodic_rate_balanced_lr v₀ vStar T hM hB hT hmin h1 h2 h3 h4 h5 h6 hSmoothComp
      hα1 hV hAbal hT1 hT2
  exact ⟨η, ρ₀, hη0, hρ0, hpos, hprod,
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩

/-- **Variance-dominated balanced learning-rate convergence**: when $\alpha = 1$ (no write-mask
overwriting loss) and $\sigma > 0$, using `dpsgd_ergodic_grad_bound_var_add` with balanced
step sizes $\eta \rho_0 = \sqrt{\Delta} / (\sigma \sqrt{L T M \tilde B})$ yields the
variance-controlled rate $7 \sigma \sqrt{L \Delta / (T M \tilde B)}$. -/
theorem dpsgd_ergodic_rate_balanced_lr_var_add (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S 1)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hV : 0 < V) (hσ : 0 < σ)
    (hT1 : 16 * (M : ℝ) * tildeB * L * (f v₀ - f vStar) / σ ^ 2 ≤ T)
    (hT2 : 8 * (M : ℝ) * tildeB * L * (D' : ℝ) ^ 2 * (f v₀ - f vStar) / σ ^ 2 ≤ T) :
    ∃ η ρ₀ : ℝ, 0 ≤ η ∧ 0 ≤ ρ₀ ∧
      (0 < f v₀ - f vStar → 0 < η ∧ 0 < ρ₀) ∧
      η * ρ₀ = Real.sqrt (f v₀ - f vStar) / (σ * Real.sqrt (L * (T : ℝ) * M * tildeB)) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
          ‖gradient f
            (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2
          ∂μ ≤
        7 * σ * Real.sqrt (L * (f v₀ - f vStar) / ((T : ℝ) * M * tildeB)) := by
  rcases assumption1Smooth_iff.mp h1 with ⟨hL, _⟩
  have hΔ_nn : 0 ≤ f v₀ - f vStar := sub_nonneg.mpr (hmin (Set.mem_univ v₀))
  rcases hΔ_nn.eq_or_lt with hΔ0 | hΔ
  · refine ⟨0, 0, le_rfl, le_rfl, fun h ↦ absurd hΔ0.symm h.ne', by rw [← hΔ0]; simp, ?_⟩
    rw [dpsgd_zero_gap_ergodic_eq_zero _ v₀ vStar T hmin h1 hΔ0.symm]
    positivity
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    let Δ := f v₀ - f vStar
    let γ : ℝ := Real.sqrt Δ / (σ * Real.sqrt (L * (T : ℝ) * M * tildeB))
    have hγ_pos : 0 < γ := by dsimp only [γ, Δ]; positivity
    let cap : ℝ := L * σ ^ 2 * γ / (L * V ^ 2)
    have hcap_pos : 0 < cap := by dsimp only [cap]; positivity
    let μRate : ℝ := 1 + (tildeB : ℝ)⁻¹
    have h1μ : 1 < μRate := by dsimp only [μRate]; linarith [inv_pos.mpr hBpos]
    obtain ⟨η, ρ₀, hη_pos, hρ0_pos, hηγ, hden, hstep, hSB_base⟩ :=
      balanced_lr_eta_rho_exists (D := D) (V := V) hB hL hγ_pos hcap_pos
    have hγ_sq : γ ^ 2 = Δ / (σ ^ 2 * (L * (T : ℝ) * M * tildeB)) := by
      dsimp only [γ, Δ]
      rw [div_pow, Real.sq_sqrt hΔ.le, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ L * (T : ℝ) * M * tildeB)]
    have hden_pos : 0 < σ ^ 2 * (L * (T : ℝ) * M * tildeB) := by positivity
    have hγ1 : 2 * L * (M : ℝ) * tildeB * (η * ρ₀) ≤ 1 / 2 := by
      rw [hηγ]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hσ)).mp hT1
      have h16 : 16 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * Δ ≤
          σ ^ 2 * (L * (T : ℝ) * M * tildeB) := by
        have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ L * (M : ℝ) * tildeB)
        linarith
      have hle : 16 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * γ ^ 2 ≤ 1 := by
        rw [hγ_sq, ← mul_div_assoc, div_le_one hden_pos]; exact h16
      have hsq : (4 * L * (M : ℝ) * tildeB * γ) ^ 2 ≤ 1 ^ 2 := by
        have heq : (4 * L * (M : ℝ) * tildeB * γ) ^ 2 =
            16 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * γ ^ 2 := by ring
        linarith
      linarith [(abs_le_of_sq_le_sq' hsq zero_le_one).2]
    have hγ2 : 4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * (η * ρ₀) ^ 2 ≤
        1 / 2 := by
      rw [hηγ]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hσ)).mp hT2
      have h8 : 8 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * Δ ≤
          σ ^ 2 * (L * (T : ℝ) * M * tildeB) := by
        have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ L * (M : ℝ) * tildeB)
        linarith
      have hle : 8 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * L ^ 2 * (D' : ℝ) ^ 2 * γ ^ 2 ≤ 1 := by
        rw [hγ_sq, ← mul_div_assoc, div_le_one hden_pos]; exact h8
      linarith
    have hbound := dpsgd_const_lr_bound_var_add ρ₀ η v₀ vStar T hM hB hT hρ0_pos hmin h1 h2 h3
      h4 h5 h6 hSmoothComp le_rfl hη_pos h1μ hden hstep hγ1 hγ2
    have hSB_le : 2 * η ^ 2 * L ^ 2 * V ^ 2 *
        (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) /
        ((tildeB : ℝ) * 1) ≤ L * σ ^ 2 * γ := by
      rw [mul_one]
      refine hSB_base.trans_eq ?_
      dsimp only [cap]
      field_simp [hL.ne', hV.ne']
    have hvar_eq : (σ ^ 2 + (1 - (1 : ℝ)) * V ^ 2) = σ ^ 2 := by ring
    have hTMB : 0 < (T : ℝ) * M * tildeB := by positivity
    have hmain : 2 * Δ / ((T : ℝ) * M * tildeB * γ * 1) + 5 * L * σ ^ 2 * γ =
        7 * σ * Real.sqrt (L * Δ / ((T : ℝ) * M * tildeB)) := by
      have hsΔ : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
      have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hsT : Real.sqrt ((T : ℝ) * M * tildeB) ≠ 0 := (Real.sqrt_pos.mpr hTMB).ne'
      have hsq_rt : Real.sqrt (L * (T : ℝ) * M * tildeB) =
          Real.sqrt L * Real.sqrt ((T : ℝ) * M * tildeB) := by
        rw [show L * (T : ℝ) * M * tildeB = L * ((T : ℝ) * M * tildeB) by ring,
          Real.sqrt_mul hL.le]
      have hsq_num : Real.sqrt (L * Δ / ((T : ℝ) * M * tildeB)) =
          Real.sqrt L * Real.sqrt Δ / Real.sqrt ((T : ℝ) * M * tildeB) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hL.le]
      have hterm1 : 2 * Δ / ((T : ℝ) * M * tildeB * γ * 1) =
          2 * σ * Real.sqrt L * Real.sqrt Δ / Real.sqrt ((T : ℝ) * M * tildeB) := by
        dsimp only [γ]; rw [hsq_rt]
        have hstep : 2 * (Real.sqrt Δ * Real.sqrt Δ) / ((Real.sqrt ((T : ℝ) * M * tildeB) *
              Real.sqrt ((T : ℝ) * M * tildeB)) *
              (Real.sqrt Δ / (σ * (Real.sqrt L * Real.sqrt ((T : ℝ) * M * tildeB)))) * 1) =
            2 * σ * Real.sqrt L * Real.sqrt Δ / Real.sqrt ((T : ℝ) * M * tildeB) := by
          field_simp [hsΔ, hsL, hsT, hσ.ne']
        rwa [Real.mul_self_sqrt hΔ.le, Real.mul_self_sqrt hTMB.le] at hstep
      have hterm2 : 5 * L * σ ^ 2 * γ =
          5 * σ * Real.sqrt L * Real.sqrt Δ / Real.sqrt ((T : ℝ) * M * tildeB) := by
        dsimp only [γ]; rw [hsq_rt]
        have hstep : 5 * (Real.sqrt L * Real.sqrt L) * σ ^ 2 *
              (Real.sqrt Δ / (σ * (Real.sqrt L * Real.sqrt ((T : ℝ) * M * tildeB)))) =
            5 * σ * Real.sqrt L * Real.sqrt Δ / Real.sqrt ((T : ℝ) * M * tildeB) := by
          field_simp [hsL, hsT, hσ.ne']
        rwa [Real.mul_self_sqrt hL.le] at hstep
      rw [hterm1, hterm2, hsq_num]
      ring
    refine ⟨η, ρ₀, hη_pos.le, hρ0_pos.le, fun _ ↦ ⟨hη_pos, hρ0_pos⟩, hηγ, ?_⟩
    rw [hηγ, hvar_eq] at hbound
    dsimp only [Δ] at hmain hbound
    linarith [hbound, hSB_le, hmain]

end ConvergenceRates

end Papers.arxiv_2210_02882
