module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Convex.Function

/-!
# SSP Multi-Step Time Integration and `sspML2`

Formalization of strong-stability-preserving (SSP) linear multistep methods, convex-combination
strong stability, linear-invariant conservation under conservative truncation for multi-step and
Shu–Osher Runge–Kutta integrators, and the 2nd-order 3-step method `sspML2` for Guo and Qiu
(`arXiv:2201.10397`).

## Main declarations

* **SSP multi-step and Runge–Kutta invariant preservation**:
  `IsSSP`, `linearMultistepStep`, `IsSSP.strong_stability`,
  `linearMultistep_cons_linear_invariant`, `IsSSP.cons_linear_invariant`,
  `shuOsherTruncStages`, `shuOsherStages_cons_linear_invariant`,
  `shuOsherTruncStages_cons_linear_invariant`, `sspML2`, `sspML2_isSSP`,
  `sspML2_isConsistentOfOrder_two`, `sspML2_step_eq_convex_comb`, `sspML2_witness`.

## Source correspondence

* `algorithm.tex`:
  * Proposition (`\label{prop: cons}`, lines 296–317): `IsSSP`,
    `linearMultistep_cons_linear_invariant`, `shuOsherStages_cons_linear_invariant`.
* `numerical.tex`:
  * Line 4 (2nd-order SSP multi-step method `SSPML2`): `sspML2`, `sspML2_isSSP`,
    `sspML2_isConsistentOfOrder_two`.

## Source notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_10397

section SSPTimeIntegration

/-- A `k`-step linear multistep method is Strong Stability Preserving (SSP) if it is normalized
(`α_k = 1`), explicit (`β_k = 0`), consistent (`C_0 = C_1 = 0`), and has nonnegative
step-combination weights `-α_j ≥ 0` and nonnegative derivative weights `β_j ≥ 0` for `j < k`. -/
def IsSSP {k : ℕ} (M : LinearMultistep k) : Prop :=
  M.IsNormalized ∧ M.IsExplicit ∧ M.IsConsistent ∧
    (∀ j : Fin k, M.alpha j.castSucc ≤ 0) ∧ (∀ j : Fin k, 0 ≤ M.beta j.castSucc)

theorem isSSP_def {k : ℕ} (M : LinearMultistep k) :
    IsSSP M = (M.IsNormalized ∧ M.IsExplicit ∧ M.IsConsistent ∧
      (∀ j : Fin k, M.alpha j.castSucc ≤ 0) ∧ (∀ j : Fin k, 0 ≤ M.beta j.castSucc)) := rfl

@[simp, grind =] theorem isSSP_iff {k : ℕ} {M : LinearMultistep k} :
    IsSSP M ↔ M.IsNormalized ∧ M.IsExplicit ∧ M.IsConsistent ∧
      (∀ j : Fin k, M.alpha j.castSucc ≤ 0) ∧ (∀ j : Fin k, 0 ≤ M.beta j.castSucc) := Iff.rfl

/-- Sum of `-α_j` over `j < k` equals `1` for any normalized method consistent of order `0`. -/
theorem sum_neg_alpha_eq_one {k : ℕ} {M : LinearMultistep k}
    (hnorm : M.IsNormalized) (hcons0 : M.IsConsistentOfOrder 0) :
    ∑ j : Fin k, (-M.alpha j.castSucc) = 1 := by
  have h0 : M.errorConstant 0 = 0 := hcons0 0 (Nat.zero_le 0)
  rw [LinearMultistep.errorConstant_zero, Fin.sum_univ_castSucc,
    LinearMultistep.isNormalized_iff.mp hnorm] at h0
  rw [Finset.sum_neg_distrib]; linarith

theorem IsSSP.isNormalized {k : ℕ} {M : LinearMultistep k} (hM : IsSSP M) : M.IsNormalized := hM.1
theorem IsSSP.isExplicit {k : ℕ} {M : LinearMultistep k} (hM : IsSSP M) : M.IsExplicit := hM.2.1
theorem IsSSP.isConsistent {k : ℕ} {M : LinearMultistep k} (hM : IsSSP M) :
    M.IsConsistent := hM.2.2.1

theorem IsSSP.isConsistentOfOrder_zero {k : ℕ} {M : LinearMultistep k} (hM : IsSSP M) :
    M.IsConsistentOfOrder 0 := fun q hq ↦ by rw [Nat.le_zero.mp hq]; exact hM.isConsistent.1

/-- Explicit `k`-step linear multistep advance map
`∑ j : Fin k, (-α_j) • u j + dt • ∑ j : Fin k, β_j • L (u j)`. -/
def linearMultistepStep {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMultistep k) (L : E → E) (dt : ℝ) (u : Fin k → E) : E :=
  ∑ j : Fin k, (-M.alpha j.castSucc) • u j + dt • ∑ j : Fin k, M.beta j.castSucc • L (u j)

theorem linearMultistepStep_def {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMultistep k) (L : E → E) (dt : ℝ) (u : Fin k → E) :
    linearMultistepStep M L dt u =
      ∑ j : Fin k, (-M.alpha j.castSucc) • u j + dt • ∑ j : Fin k, M.beta j.castSucc • L (u j) :=
  rfl

@[simp, grind =] theorem linearMultistepStep_apply {k : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (M : LinearMultistep k) (L : E → E) (dt : ℝ) (u : Fin k → E) :
    linearMultistepStep M L dt u =
      ∑ j : Fin k, (-M.alpha j.castSucc) • u j + dt • ∑ j : Fin k, M.beta j.castSucc • L (u j) :=
  rfl

/-- **Convex-combination strong stability of SSP linear multistep methods**: if `J : E → ℝ` is
convex and stabilized by forward Euler on `[0, τ_FE]`, then any `IsSSP` method preserves
`J (u_next) ≤ B` under the pairwise CFL condition `dt * β_j ≤ τ_FE * (-α_j)`. -/
theorem IsSSP.strong_stability {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : LinearMultistep k} (hM : IsSSP M) {J : E → ℝ} {L : E → E} {τ_FE dt B : ℝ}
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ w : E, J (forwardEulerStep L τ w) ≤ J w)
    (hdt : 0 ≤ dt) (hcfl : ∀ j : Fin k, dt * M.beta j.castSucc ≤ τ_FE * (-M.alpha j.castSucc))
    {u : Fin k → E} (hu : ∀ j : Fin k, J (u j) ≤ B) :
    J (linearMultistepStep M L dt u) ≤ B := by
  let τ : Fin k → ℝ := fun j ↦
    if (-M.alpha j.castSucc) = 0 then 0 else dt * M.beta j.castSucc / (-M.alpha j.castSucc)
  have hstep_eq : linearMultistepStep M L dt u =
      ∑ j : Fin k, (-M.alpha j.castSucc) • forwardEulerStep L (τ j) (u j) := by
    rw [linearMultistepStep_apply, Finset.smul_sum]
    have hterm : ∀ j : Fin k,
        (-M.alpha j.castSucc) • forwardEulerStep L (τ j) (u j) =
          (-M.alpha j.castSucc) • u j + (dt * M.beta j.castSucc) • L (u j) := fun j ↦ by
      by_cases hα : -M.alpha j.castSucc = 0
      · have hβ0 : dt * M.beta j.castSucc = 0 := le_antisymm
          (by simpa [hα] using hcfl j) (mul_nonneg hdt (hM.2.2.2.2 j))
        simp [τ, hα, hβ0, forwardEulerStep_apply]
      · simp only [τ, hα, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
        rw [mul_div_cancel₀ _ hα]
    simp_rw [hterm, Finset.sum_add_distrib, smul_smul]
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ -M.alpha j.castSucc :=
    fun j _ ↦ neg_nonneg.mpr (hM.2.2.2.1 j)
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin k)), (-M.alpha j.castSucc) = 1 :=
    sum_neg_alpha_eq_one hM.isNormalized hM.isConsistentOfOrder_zero
  have hjensen : J (linearMultistepStep M L dt u) ≤
      ∑ j : Fin k, (-M.alpha j.castSucc) • J (forwardEulerStep L (τ j) (u j)) := by
    rw [hstep_eq]; exact hJ.map_sum_le hw_nonneg hw_sum (fun _ _ ↦ Set.mem_univ _)
  have hsum_le :
      (∑ j : Fin k, (-M.alpha j.castSucc) • J (forwardEulerStep L (τ j) (u j))) ≤
        ∑ j : Fin k, (-M.alpha j.castSucc) • B := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [smul_eq_mul]
    rcases (neg_nonneg.mpr (hM.2.2.2.1 j)).eq_or_lt with hα0 | hα_pos
    · simp [← hα0]
    · have hτ : τ j ∈ Set.Icc 0 τ_FE := by
        simp only [τ, hα_pos.ne', ↓reduceIte, Set.mem_Icc]
        exact ⟨div_nonneg (mul_nonneg hdt (hM.2.2.2.2 j)) hα_pos.le,
          (div_le_iff₀ hα_pos).mpr (hcfl j)⟩
      exact mul_le_mul_of_nonneg_left ((hFE (τ j) hτ (u j)).trans (hu j)) hα_pos.le
  refine hjensen.trans (hsum_le.trans_eq ?_)
  simp_rw [smul_eq_mul, ← Finset.sum_mul, hw_sum, one_mul]

/-- **Linear-invariant conservation for normalized consistent-order-`0` linear multistep methods
with conservative truncation** (`prop: cons` in SSP multi-step generality):
if `I : E →ₗ[ℝ] F` satisfies `I ∘ Tc = I` and `I (L x) = G x`, then
`u_next = Tc (∑ j, (-α_j) • u j + dt • ∑ j, β_j • L (u j))` obeys the exact discrete
linear-invariant balance law, and preserves constant invariants `I (u j) = c` when `G = 0`. -/
theorem linearMultistep_cons_linear_invariant {k : ℕ} {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (M : LinearMultistep k) (hnorm : M.IsNormalized) (hcons0 : M.IsConsistentOfOrder 0)
    (I : E →ₗ[ℝ] F) (Tc L : E → E) (G : E → F)
    (hTc : ∀ x : E, I (Tc x) = I x) (hL : ∀ x : E, I (L x) = G x) (dt : ℝ) (u : Fin k → E) :
    let u_next :=
      Tc (∑ j : Fin k, (-M.alpha j.castSucc) • u j +
        dt • ∑ j : Fin k, M.beta j.castSucc • L (u j))
    I u_next =
        ∑ j : Fin k, (-M.alpha j.castSucc) • I (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc • G (u j) ∧
      (G = 0 → ∀ c : F, (∀ j : Fin k, I (u j) = c) → I u_next = c) := by
  intro u_next
  have heq : I u_next =
      ∑ j : Fin k, (-M.alpha j.castSucc) • I (u j) +
        dt • ∑ j : Fin k, M.beta j.castSucc • G (u j) := by
    dsimp only [u_next]; rw [hTc, map_add, map_sum, map_smul, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hL]
  refine ⟨heq, fun hG0 c huc ↦ ?_⟩
  rw [heq, hG0]
  simp_rw [Pi.zero_apply, smul_zero, Finset.sum_const_zero, smul_zero, add_zero, huc,
    ← Finset.sum_smul, sum_neg_alpha_eq_one hnorm hcons0, one_smul]

/-- Specialization of `linearMultistep_cons_linear_invariant` to any `IsSSP` multistep method. -/
theorem IsSSP.cons_linear_invariant {k : ℕ} {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {M : LinearMultistep k} (hM : IsSSP M)
    (I : E →ₗ[ℝ] F) (Tc L : E → E) (G : E → F)
    (hTc : ∀ x : E, I (Tc x) = I x) (hL : ∀ x : E, I (L x) = G x) (dt : ℝ) (u : Fin k → E) :
    let u_next :=
      Tc (∑ j : Fin k, (-M.alpha j.castSucc) • u j +
        dt • ∑ j : Fin k, M.beta j.castSucc • L (u j))
    I u_next =
        ∑ j : Fin k, (-M.alpha j.castSucc) • I (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc • G (u j) ∧
      (G = 0 → ∀ c : F, (∀ j : Fin k, I (u j) = c) → I u_next = c) :=
  linearMultistep_cons_linear_invariant M hM.isNormalized hM.isConsistentOfOrder_zero
    I Tc L G hTc hL dt u

/-- Stage-wise truncated Shu–Osher Runge–Kutta sequence applying conservative truncation `Tc`
after each stage `i + 1`. -/
def shuOsherTruncStages {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α β : ℕ → ℕ → ℝ) (L Tc : E → E) (dt : ℝ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | i + 1 => Tc (∑ k : Fin (i + 1),
      (α (i + 1) k • shuOsherTruncStages α β L Tc dt u₀ k +
        (dt * β (i + 1) k) • L (shuOsherTruncStages α β L Tc dt u₀ k)))

@[simp, grind =] theorem shuOsherTruncStages_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α β : ℕ → ℕ → ℝ) (L Tc : E → E) (dt : ℝ) (u₀ : E) :
    shuOsherTruncStages α β L Tc dt u₀ 0 = u₀ := by rw [shuOsherTruncStages]

@[simp, grind =] theorem shuOsherTruncStages_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α β : ℕ → ℕ → ℝ) (L Tc : E → E) (dt : ℝ) (u₀ : E) (i : ℕ) :
    shuOsherTruncStages α β L Tc dt u₀ (i + 1) = Tc (∑ k : Fin (i + 1),
      (α (i + 1) k • shuOsherTruncStages α β L Tc dt u₀ k +
        (dt * β (i + 1) k) • L (shuOsherTruncStages α β L Tc dt u₀ k))) := by
  rw [shuOsherTruncStages]

/-- Generalization of `CarryoverStrang.shuOsherStages_preserves_linear` to any linear invariant
`I : E →ₗ[ℝ] F` and post-stage conservative truncation `Tc` satisfying `I ∘ Tc = I`. -/
theorem shuOsherStages_cons_linear_invariant {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (I : E →ₗ[ℝ] F) {α β : ℕ → ℕ → ℝ} (L Tc : E → E)
    (hL : ∀ u : E, I (L u) = 0) (hTc : ∀ u : E, I (Tc u) = I u) {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1) (dt : ℝ) (u₀ : E) :
    ∀ i ≤ s, I (Tc (shuOsherStages α β L dt u₀ i)) = I u₀ := by
  intro i hi; rw [hTc]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [shuOsherStages_zero]
    | succ m =>
      rw [shuOsherStages_succ, map_sum]
      have hterm : ∀ k : Fin (m + 1),
          I (α (m + 1) k • shuOsherStages α β L dt u₀ k +
              (dt * β (m + 1) k) • L (shuOsherStages α β L dt u₀ k)) =
            α (m + 1) k • I u₀ := fun k ↦ by
        rw [map_add, map_smul, map_smul, hL, smul_zero, add_zero,
          ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi))]
      simp_rw [hterm, ← Finset.sum_smul, hα_sum (m + 1) (Nat.succ_pos m) hi, one_smul]

/-- Stage-wise truncated Shu–Osher invariant preservation: applying conservative truncation `Tc`
(`I ∘ Tc = I`) after every stage `1, …, s` still preserves `I` exactly. -/
theorem shuOsherTruncStages_cons_linear_invariant {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (I : E →ₗ[ℝ] F) {α β : ℕ → ℕ → ℝ} (L Tc : E → E)
    (hL : ∀ u : E, I (L u) = 0) (hTc : ∀ u : E, I (Tc u) = I u) {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1) (dt : ℝ) (u₀ : E) :
    ∀ i ≤ s, I (shuOsherTruncStages α β L Tc dt u₀ i) = I u₀ := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [shuOsherTruncStages_zero]
    | succ m =>
      rw [shuOsherTruncStages_succ, hTc, map_sum]
      have hterm : ∀ k : Fin (m + 1),
          I (α (m + 1) k • shuOsherTruncStages α β L Tc dt u₀ k +
              (dt * β (m + 1) k) • L (shuOsherTruncStages α β L Tc dt u₀ k)) =
            α (m + 1) k • I u₀ := fun k ↦ by
        rw [map_add, map_smul, map_smul, hL, smul_zero, add_zero,
          ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi))]
      simp_rw [hterm, ← Finset.sum_smul, hα_sum (m + 1) (Nat.succ_pos m) hi, one_smul]

/-- The 2nd-order 3-step Strong Stability Preserving linear multistep method (`SSPML2`,
Shu 1988 / Gottlieb–Shu–Tadmor 2001): `α = (-1/4, 0, -3/4, 1)` and `β = (0, 0, 3/2, 0)`. -/
noncomputable def sspML2 : LinearMultistep 3 := ⟨![-1 / 4, 0, -3 / 4, 1], ![0, 0, 3 / 2, 0]⟩

theorem sspML2_def : sspML2 = ⟨![-1 / 4, 0, -3 / 4, 1], ![0, 0, 3 / 2, 0]⟩ := rfl

@[simp, grind =] theorem sspML2_alpha_zero : sspML2.alpha 0 = -1 / 4 := rfl
@[simp, grind =] theorem sspML2_alpha_one : sspML2.alpha 1 = 0 := rfl
@[simp, grind =] theorem sspML2_alpha_two : sspML2.alpha 2 = -3 / 4 := rfl
@[simp, grind =] theorem sspML2_alpha_three : sspML2.alpha 3 = 1 := rfl
@[simp, grind =] theorem sspML2_beta_zero : sspML2.beta 0 = 0 := rfl
@[simp, grind =] theorem sspML2_beta_one : sspML2.beta 1 = 0 := rfl
@[simp, grind =] theorem sspML2_beta_two : sspML2.beta 2 = 3 / 2 := rfl
@[simp, grind =] theorem sspML2_beta_three : sspML2.beta 3 = 0 := rfl

theorem sspML2_isNormalized : sspML2.IsNormalized := rfl
theorem sspML2_isExplicit : sspML2.IsExplicit := rfl

/-- `sspML2` is consistent of order `2` (`C_0 = C_1 = C_2 = 0`). -/
theorem sspML2_isConsistentOfOrder_two : sspML2.IsConsistentOfOrder 2 := by
  rw [LinearMultistep.isConsistentOfOrder_iff]
  intro q hq
  interval_cases q
  · rw [LinearMultistep.errorConstant_zero, Fin.sum_univ_four]; simp; norm_num
  · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four]; simp [Nat.factorial]; norm_num
  · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four]; simp [Nat.factorial]; norm_num

/-- `sspML2` is consistent (`C_0 = C_1 = 0`). -/
theorem sspML2_isConsistent : sspML2.IsConsistent :=
  ⟨sspML2_isConsistentOfOrder_two 0 (by decide), sspML2_isConsistentOfOrder_two 1 (by decide)⟩

/-- `sspML2` satisfies `IsSSP`. -/
theorem sspML2_isSSP : IsSSP sspML2 := by
  refine ⟨sspML2_isNormalized, sspML2_isExplicit, sspML2_isConsistent, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [Fin.castSucc] <;> norm_num
  · intro j; fin_cases j <;> simp [Fin.castSucc]; norm_num

/-- Convex-combination Shu–Osher form of `sspML2`:
`u_{n+3} = (1 / 4) • u_n + (3 / 4) • (u_{n+2} + (2 * dt) • L(u_{n+2}))` (CFL coefficient `1/2`). -/
theorem sspML2_step_eq_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (u : Fin 3 → E) :
    linearMultistepStep sspML2 L dt u =
      (1 / 4 : ℝ) • u 0 + (3 / 4 : ℝ) • (u 2 + (2 * dt) • L (u 2)) := by
  rw [linearMultistepStep_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [Fin.castSucc]; module

/-- Positive and sharpness witnesses for `sspML2`: `sspML2` satisfies `IsSSP` and order-`2`
consistency, but is not order-`3` consistent (`errorConstant 3 = 1 / 2 ≠ 0`), while the
2nd-order Adams–Bashforth method is normalized, explicit, and order-`2` consistent yet not SSP. -/
theorem sspML2_witness :
    IsSSP sspML2 ∧ sspML2.IsConsistentOfOrder 2 ∧ ¬ sspML2.IsConsistentOfOrder 3 ∧
      let ab2 : LinearMultistep 2 := ⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩
      ab2.IsNormalized ∧ ab2.IsExplicit ∧ ab2.IsConsistentOfOrder 2 ∧ ¬ IsSSP ab2 := by
  have hnot3 : ¬ sspML2.IsConsistentOfOrder 3 := by
    intro h3; have hc3 := h3 3 (le_refl 3)
    rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four] at hc3
    simp [Nat.factorial] at hc3; norm_num at hc3
  let ab2 : LinearMultistep 2 := ⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩
  have hab2_cons : ab2.IsConsistentOfOrder 2 := by
    rw [LinearMultistep.isConsistentOfOrder_iff]
    intro q hq
    interval_cases q
    · rw [LinearMultistep.errorConstant_zero, Fin.sum_univ_three]; simp [ab2]
    · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_three]
      simp [ab2, Nat.factorial]; norm_num
    · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_three]
      simp [ab2, Nat.factorial]; norm_num
  have hnot_ssp : ¬ IsSSP ab2 := by
    intro hssp; have hβ0 := hssp.2.2.2.2 0
    simp only [ab2, Fin.castSucc_zero, Matrix.cons_val_zero] at hβ0; norm_num at hβ0
  exact ⟨sspML2_isSSP, sspML2_isConsistentOfOrder_two, hnot3, rfl, rfl, hab2_cons, hnot_ssp⟩

end SSPTimeIntegration

end Papers.arxiv_2201_10397
