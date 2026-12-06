module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitas Ray, Dmitriy Drusvyatskiy, Maryam
   Fazel, Lillian J. Ratliff, "Decision-Dependent Risk Minimization in Geometrically Decaying
   Dynamic Environments", arXiv:2204.08281 (v1), https://arxiv.org/abs/2204.08281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08281.FirstOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Repaired Corollary 2: Super-Epoch Step-Decay Convergence and Complexity

This module formalizes Corollary 2 (`cor:main_fo`) of `arXiv:2204.08281v1` on top of
`Papers.arxiv_2204_08281.FirstOrder`, establishing multi-super-epoch step-decay convergence
to target MSE `≤ ε` and total epoch complexity `O((G / α)^2 log(2 R₀ / ε) + σ^2 / (α^2 ε))`
with the repaired super-epoch count `K = max 1 ⌈1 + log₂(16 η₁ σ² / (α ε))⌉`, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.superEpochStart`, `Papers.arxiv_2204_08281.superEpochMap`:
  cumulative epoch counts and constructive piecewise-constant super-epoch schedule mapping.
- `Papers.arxiv_2204_08281.fo_superEpoch_convergence_repaired`,
  `Papers.arxiv_2204_08281.fo_superEpoch_convergence_concrete`: repaired Corollary 2
  convergence and explicit epoch-complexity bound for arbitrary and constructive schedules.

## Source correspondence

- Section 3.2 (`results_empirical.tex:129–138`): `superEpochStart`, `superEpochMap`,
  `fo_superEpoch_convergence_repaired`, `fo_superEpoch_convergence_concrete`.

## Formalization Notes

In `arXiv:2204.08281v1`, Corollary 2 (`results_empirical.tex:131–138`) sets
`K = ⌈1 + log₂(2 η₁ σ² / (α ε))⌉` instead of `max 1 ⌈1 + log₂(16 η₁ σ² / (α ε))⌉`
(matching the factor `4` in Theorem 2's noise term and ensuring `K ≥ 1`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 6. Repaired Corollary 2 (`cor:main_fo`): super-epoch step-decay convergence -/

section SuperEpoch

/-- Cumulative epoch count after `k` super-epochs of lengths `TSup 1, ..., TSup k`. -/
@[expose, nolint defsWithUnderscore] def superEpochStart (TSup : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => superEpochStart TSup k + TSup (k + 1)

/-- Definitional unfolding of `superEpochStart` at `0`. -/
@[simp, grind =]
theorem superEpochStart_zero (TSup : ℕ → ℕ) : superEpochStart TSup 0 = 0 := rfl

/-- Definitional unfolding of `superEpochStart` at `k + 1`. -/
@[simp, grind =]
theorem superEpochStart_succ (TSup : ℕ → ℕ) (k : ℕ) :
    superEpochStart TSup (k + 1) = superEpochStart TSup k + TSup (k + 1) := rfl

/-- Closed-form sum `superEpochStart TSup k = ∑ i ∈ Finset.range k, TSup (i + 1)`. -/
theorem superEpochStart_eq_sum (TSup : ℕ → ℕ) (k : ℕ) :
    superEpochStart TSup k = ∑ i ∈ Finset.range k, TSup (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [superEpochStart_succ, ih, Finset.sum_range_succ]


private lemma exists_superEpoch_index (TSup : ℕ → ℕ) :
    ∀ K s : ℕ, 1 ≤ s → s ≤ superEpochStart TSup K →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ superEpochStart TSup (k - 1) < s ∧ s ≤ superEpochStart TSup k
  | 0, s, hs1, hsK => by simp at hsK; omega
  | K + 1, s, hs1, hsK => by
    by_cases hleK : s ≤ superEpochStart TSup K
    · obtain ⟨k, hk1, hkK, h1, h2⟩ := exists_superEpoch_index TSup K s hs1 hleK
      exact ⟨k, hk1, hkK.trans (Nat.le_succ K), h1, h2⟩
    · exact ⟨K + 1, Nat.succ_le_succ (Nat.zero_le K), le_rfl, lt_of_not_ge hleK, hsK⟩

private def superEpochMapAux {α : Type*} (f : ℕ → α) (TSup : ℕ → ℕ) (K s k acc : ℕ) : α :=
  if k ≤ K then
    if s ≤ acc + TSup k then f k
    else superEpochMapAux f TSup K s (k + 1) (acc + TSup k)
  else f K
termination_by K + 1 - k

/-- Constructive piecewise-constant schedule assigning `f k` to every epoch `s` inside
super-epoch `k` (`superEpochStart TSup (k - 1) < s ≤ superEpochStart TSup k`) for `1 ≤ k ≤ K`. -/
@[nolint defsWithUnderscore]
def superEpochMap {α : Type*} (f : ℕ → α) (TSup : ℕ → ℕ) (K s : ℕ) : α :=
  superEpochMapAux f TSup K s 1 0

private lemma superEpochMapAux_eq {α : Type*} (f : ℕ → α) (TSup : ℕ → ℕ) (K s : ℕ) :
    ∀ k₀ k : ℕ, 1 ≤ k₀ → k₀ ≤ k → k ≤ K →
      superEpochStart TSup (k - 1) < s → s ≤ superEpochStart TSup k →
        superEpochMapAux f TSup K s k₀ (superEpochStart TSup (k₀ - 1)) = f k := by
  intro k₀ k hk₀ hkk₀ hkK hgt hle
  have hterm : ∀ m k₀, K + 1 - k₀ = m → 1 ≤ k₀ → k₀ ≤ k →
      superEpochMapAux f TSup K s k₀ (superEpochStart TSup (k₀ - 1)) = f k := by
    intro m
    induction m with
    | zero => intro k₀ hm _ hle'; omega
    | succ m ih =>
      intro k₀ hm hk₀' hle'
      rw [superEpochMapAux]
      have hkK' : k₀ ≤ K := hle'.trans hkK
      have hacc : superEpochStart TSup (k₀ - 1) + TSup k₀ = superEpochStart TSup k₀ := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
        rw [hj, Nat.succ_sub_one, superEpochStart_succ]
      split_ifs
      · rcases Nat.eq_or_lt_of_le hle' with rfl | hlt
        · rfl
        · exfalso
          have hmono : ∀ a b, a ≤ b → superEpochStart TSup a ≤ superEpochStart TSup b := by
            intro a b hab
            induction hab with
            | refl => exact le_rfl
            | step _ ih => exact ih.trans (Nat.le_add_right _ _)
          have := hmono k₀ (k - 1) (by omega)
          omega
      · rcases Nat.eq_or_lt_of_le hle' with rfl | hlt
        · exfalso; omega
        · rw [hacc]
          have heq_sub : superEpochStart TSup k₀ = superEpochStart TSup (k₀ + 1 - 1) := by simp
          rw [heq_sub]
          exact ih (k₀ + 1) (by omega) (by omega) hlt
  exact hterm (K + 1 - k₀) k₀ rfl hk₀ hkk₀

/-- Characterization of `superEpochMap`: for `1 ≤ k ≤ K` and
`superEpochStart TSup (k - 1) < s ≤ superEpochStart TSup k`, `superEpochMap f TSup K s = f k`. -/
theorem superEpochMap_eq {α : Type*} (f : ℕ → α) (TSup : ℕ → ℕ) {K k s : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hgt : superEpochStart TSup (k - 1) < s) (hle : s ≤ superEpochStart TSup k) :
    superEpochMap f TSup K s = f k :=
  superEpochMapAux_eq f TSup K s 1 k le_rfl hk1 hkK hgt hle

/-- For `0 ≤ u ≤ 1`, `(1 + u)⁻¹ ≤ Real.exp (-u / 2)`. -/
private lemma inv_one_add_le_exp_neg_half {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    (1 + u)⁻¹ ≤ Real.exp (-u / 2) := by
  have h1 : 1 - u / 2 ≤ Real.exp (-u / 2) := by
    have h := Real.add_one_le_exp (-u / 2)
    linarith
  have hprod : 1 ≤ (1 - u / 2) * (1 + u) := by nlinarith
  have hinv : (1 + u)⁻¹ ≤ 1 - u / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  exact hinv.trans h1

/-- Unrolling `e (t + 1) ≤ (1 / (1 + η * α)) * e t + 4 * η^2 * σ^2 / (1 + η * α)` over `m`
steps starting at `t₀` gives `e (t₀ + m) ≤ (1 + η * α)⁻¹ ^ m * e t₀ + 4 * η * σ^2 / α`. -/
private lemma unroll_contraction_le {e : ℕ → ℝ} {η α σ : ℝ} (hη : 0 < η) (hα : 0 < α)
    (t₀ m : ℕ)
    (hstep : ∀ t : ℕ, t < m →
      e (t₀ + t + 1) ≤ (1 / (1 + η * α)) * e (t₀ + t) + 4 * η ^ 2 * σ ^ 2 / (1 + η * α)) :
    e (t₀ + m) ≤ (1 + η * α)⁻¹ ^ m * e t₀ + 4 * η * σ ^ 2 / α := by
  set q := (1 + η * α)⁻¹
  set b := 4 * η * σ ^ 2 / α
  have hq₀ : 0 < q := inv_pos.mpr (by positivity)
  have hb₀ : 0 ≤ b := by positivity
  have hkey : ∀ t : ℕ, t ≤ m → e (t₀ + t) ≤ q ^ t * e t₀ + (1 - q ^ t) * b := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := ih (Nat.le_of_succ_le ht)
      have hs := hstep t (Nat.lt_of_succ_le ht)
      have hq_eq : 1 / (1 + η * α) = q := one_div (1 + η * α)
      have hnoise : 4 * η ^ 2 * σ ^ 2 / (1 + η * α) = (1 - q) * b := by
        dsimp [q, b]
        have hne : 1 + η * α ≠ 0 := by positivity
        field_simp [hne, hα.ne']; ring
      rw [hq_eq, hnoise] at hs
      rw [show t₀ + (t + 1) = t₀ + t + 1 by omega]
      have hmul := mul_le_mul_of_nonneg_left h1 hq₀.le
      calc e (t₀ + t + 1) ≤ q * (q ^ t * e t₀ + (1 - q ^ t) * b) + (1 - q) * b := by linarith
        _ = q ^ (t + 1) * e t₀ + (1 - q ^ (t + 1)) * b := by rw [pow_succ']; ring
  have hfinal := hkey m le_rfl
  have h1m : 1 - q ^ m ≤ 1 := sub_le_self 1 (pow_nonneg hq₀.le m)
  exact hfinal.trans (add_le_add le_rfl (mul_le_of_le_one_left hb₀ h1m))

section SuperEpochConvergence

private lemma pow_mul_le_of_log_div_log_le {lam C B : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hC : 0 ≤ C) (hB : 0 < B) {m : ℕ}
    (hm : Real.log (C / B) / Real.log (1 / lam) ≤ (m : ℝ)) :
    lam ^ m * C ≤ B := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · rw [mul_zero]; exact hB.le
  · have hlog_pos : 0 < Real.log (1 / lam) := Real.log_pos (one_lt_one_div hlam₀ hlam₁)
    have hmul := (div_le_iff₀ hlog_pos).mp hm
    rw [← Real.log_pow] at hmul
    have hle := (Real.log_le_log_iff (div_pos hC_pos hB)
      (pow_pos (one_div_pos.mpr hlam₀) m)).mp hmul
    rw [one_div_pow] at hle
    have hpow_pos : 0 < lam ^ m := pow_pos hlam₀ m
    have h1 : C ≤ (1 / lam ^ m) * B := by
      have := mul_le_mul_of_nonneg_right hle hB.le
      rwa [div_mul_cancel₀ _ hB.ne'] at this
    exact (mul_le_mul_of_nonneg_left h1 hpow_pos.le).trans_eq (by field_simp [hpow_pos.ne'])


variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- **Repaired Corollary 2 (`cor:main_fo`): super-epoch step-decay convergence & complexity**:
under the assumptions of Theorem 2 (`StandingAssumptions`, `IsMixtureDominant`,
`IsSmoothPerformativeRisk`, `IsLocationScaleFamily`, `HasFiniteGradVariance`) on a nontrivial
finite-dimensional Hilbert space `E`, run Algorithm 2 over `K` super-epochs (`k = 1, ..., K`)
with decreasing step sizes `ηSup k = (α / (2 * G^2)) * 2^(-k)` (`α = ξ - 2 * γ * β`),
repaired super-epoch lengths `TSup 1 = max 1 ⌈(2 / (α η₁)) log(2 R₀ / ε)⌉` and
`TSup k = max 1 ⌈2 log 4 / (α η_k)⌉` (`k ≥ 2`), repaired super-epoch count
`K = max 1 ⌈1 + log₂(16 η₁ σ² / (α ε))⌉`, and repaired inner epoch lengths `n s ≥ 1` on each
super-epoch block. Then the final iterate at epoch `T_tot = ∑_{k=1}^K TSup k` satisfies
`E‖x_{T_tot+1} - x*‖^2 ≤ ε`, and
`T_tot ≤ 8 (G / α)^2 max 0 (log(2 R₀ / ε)) + 256 (log 4) σ^2 / (α^2 ε) + 1`. -/
theorem fo_superEpoch_convergence_repaired [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ G H σ lam ε R₀ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hMix : IsMixtureDominant X ℓ D)
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hLS : IsLocationScaleFamily D P A)
    (hα : 0 < ξ - 2 * γ * β) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) {x₁ : E} (hx₁ : x₁ ∈ X)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (hε : 0 < ε) (hR₀ : ‖x₁ - performativeOpt X ℓ D‖ ^ 2 < R₀)
    {ηSup : ℕ → ℝ} (hηSup : ∀ k : ℕ, ηSup k = ((ξ - 2 * γ * β) / (2 * G ^ 2)) * (1 / 2 : ℝ) ^ k)
    {TSup : ℕ → ℕ}
    (hT₁ : TSup 1 = max 1 (Nat.ceil (2 / ((ξ - 2 * γ * β) * ηSup 1) * Real.log (2 * R₀ / ε))))
    (hT_ge2 : ∀ k : ℕ, 2 ≤ k →
      TSup k = max 1 (Nat.ceil (2 * Real.log 4 / ((ξ - 2 * γ * β) * ηSup k))))
    {K : ℕ}
    (hK : K = max 1 (Nat.ceil (1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / ((ξ - 2 * γ * β) * ε)))))
    {η : ℕ → ℝ} {n : ℕ → ℕ}
    (hVar : HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ σ)
    (hsched : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ s : ℕ,
      superEpochStart TSup (k - 1) < s → s ≤ superEpochStart TSup k →
        η s = ηSup k ∧ 1 ≤ n s ∧
        Real.log ((β * Real.sqrt (1 + ‖A‖ ^ 2) *
          (maxWasserstein1 X D p₀ + γ * ηSup 1 * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L) /
          (Real.sqrt ((ξ - 2 * γ * β) * ηSup k) * σ)) / Real.log (1 / lam) ≤ (n s : ℝ)) :
    (∫ ω, ‖foIter X lam D A ℓ η n x₁ p₀ (superEpochStart TSup K) ω -
          performativeOpt X ℓ D‖ ^ 2
        ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
          (measurable_D_of_isLocationScaleFamily hLS) lam (le_of_lt hlam₀) hlam₁.le A η n x₁ p₀
          (superEpochStart TSup K)) ≤ ε ∧
    (superEpochStart TSup K : ℝ) ≤
      8 * (G / (ξ - 2 * γ * β)) ^ 2 * max 0 (Real.log (2 * R₀ / ε)) +
        256 * Real.log 4 * σ ^ 2 / ((ξ - 2 * γ * β) ^ 2 * ε) + 1 := by
  have hDmeas := measurable_D_of_isLocationScaleFamily hLS
  set α := ξ - 2 * γ * β
  have hα_le_G : α ≤ G := alpha_le_lip_of_strongConvexOn_isDecisionSet hX
    (strongConvexOn_performativeRisk hX.convex hStand hMix) hSmooth.differentiable
    hSmooth.lip_gradient
  have hG_pos : 0 < G := hα.trans_le hα_le_G
  have hηSup_pos : ∀ k : ℕ, 0 < ηSup k := fun k ↦ by rw [hηSup k]; positivity
  have hηSup_le : ∀ k : ℕ, 1 ≤ k → ηSup k ≤ ηSup 1 := fun k hk ↦ by
    rw [hηSup k, hηSup 1]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)
  have hη₁_eq : ηSup 1 = α / (4 * G ^ 2) := by rw [hηSup 1]; ring
  have hηSup_le_bound : ∀ k : ℕ, 1 ≤ k → ηSup k ≤ α / (4 * G ^ 2) := fun k hk ↦
    (hηSup_le k hk).trans_eq hη₁_eq
  have hηSup_alpha_le : ∀ k : ℕ, 1 ≤ k → ηSup k * α ≤ 1 := fun k hk ↦ by
    have h1 := mul_le_mul_of_nonneg_right (hηSup_le_bound k hk) hα.le
    have h2 : α / (4 * G ^ 2) * α = (α / G) ^ 2 / 4 := by ring
    have h3 : α / G ≤ 1 := (div_le_one hG_pos).mpr hα_le_G
    have h4 : (α / G) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (div_nonneg hα.le hG_pos.le) h3 2
    linarith
  have hW_nn := maxWasserstein1_nonneg X D p₀
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam₁
  set C_bias := β * Real.sqrt (1 + ‖A‖ ^ 2) *
    (maxWasserstein1 X D p₀ + γ * ηSup 1 * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L
  have hC_nn : 0 ≤ C_bias := by
    have := hStand.beta_nonneg; have := hStand.gamma_pos; have := hStand.L_nonneg
    have := hηSup_pos 1; positivity
  let ηMax : ℝ := ηSup 1
  have hη_abs_le : ∀ s : ℕ, 1 ≤ s → s ≤ superEpochStart TSup K → |η s| ≤ ηMax := by
    intro s hs1 hsK
    have hex_k := exists_superEpoch_index TSup K s hs1 hsK
    obtain ⟨k, hk1, hkK, hgt, hle⟩ := hex_k
    have hηs := (hsched k hk1 hkK s hgt hle).1
    rw [hηs, abs_of_pos (hηSup_pos k)]
    exact hηSup_le k hk1
  -- Define a truncated schedule `η'`, `n'` agreeing with `η`, `n` on `[1, superEpochStart TSup K]`
  -- so `wasserstein1_foDist_curr_le` applies with uniform `ηMax = ηSup 1` and `1 ≤ n' s`:
  let η' : ℕ → ℝ := fun s ↦ if s ≤ superEpochStart TSup K then η s else ηSup 1
  let n' : ℕ → ℕ := fun s ↦ if s ≤ superEpochStart TSup K then n s else 1
  have hη'_bound : ∀ s : ℕ, 1 ≤ s → |η' s| ≤ ηSup 1 := fun s hs1 ↦ by
    dsimp [η']
    split_ifs with hsK
    · exact hη_abs_le s hs1 hsK
    · rw [abs_of_pos (hηSup_pos 1)]
  have hn'_pos : ∀ s : ℕ, 1 ≤ s → 1 ≤ n' s := fun s hs1 ↦ by
    dsimp [n']
    split_ifs with hsK
    · have hex_k := exists_superEpoch_index TSup K s hs1 hsK
      obtain ⟨k, hk1, hkK, hgt, hle⟩ := hex_k
      exact (hsched k hk1 hkK s hgt hle).2.1
    · exact le_rfl
  have hagree : ∀ t : ℕ, t ≤ superEpochStart TSup K →
      (∀ ω : foHistSpace Z t,
        foIter X lam D A ℓ η n x₁ p₀ t ω = foIter X lam D A ℓ η' n' x₁ p₀ t ω ∧
        foDist X lam D A ℓ η n x₁ p₀ t ω = foDist X lam D A ℓ η' n' x₁ p₀ t ω) ∧
      foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
        lam (le_of_lt hlam₀) hlam₁.le A η n x₁ p₀ t =
      foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
        lam (le_of_lt hlam₀) hlam₁.le A η' n' x₁ p₀ t := by
    intro t ht
    induction t with
    | zero => exact ⟨fun _ ↦ ⟨rfl, rfl⟩, rfl⟩
    | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      have hη_eq : η (t + 1) = η' (t + 1) := by simp [η', ht]
      have hn_eq : n (t + 1) = n' (t + 1) := by simp [n', ht]
      have hstate : ∀ ω : foHistSpace Z (t + 1),
          foIter X lam D A ℓ η n x₁ p₀ (t + 1) ω =
            foIter X lam D A ℓ η' n' x₁ p₀ (t + 1) ω ∧
          foDist X lam D A ℓ η n x₁ p₀ (t + 1) ω =
            foDist X lam D A ℓ η' n' x₁ p₀ (t + 1) ω := by
        rintro ⟨ω₀, z⟩
        obtain ⟨hx0, hp0⟩ := hprev.1 ω₀
        refine ⟨?_, ?_⟩
        · simp only [foIter_succ, hη_eq, hn_eq, hx0]
        · simp only [foDist_succ, hn_eq, hx0, hp0]
      refine ⟨hstate, ?_⟩
      have hker : foStepKernel X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
            lam (le_of_lt hlam₀) hlam₁.le A η n x₁ p₀ t =
          foStepKernel X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
            lam (le_of_lt hlam₀) hlam₁.le A η' n' x₁ p₀ t := by
        ext ω₀ s
        obtain ⟨hx0, hp0⟩ := hprev.1 ω₀
        simp only [foStepKernel_apply, foNextDist_def, hn_eq, hx0, hp0]
      rw [foPathLaw_succ, foPathLaw_succ, hprev.2, hker]
  have hagreeK := hagree (superEpochStart TSup K) le_rfl
  set e : ℕ → ℝ := fun t ↦
    ∫ ω, ‖foIter X lam D A ℓ η' n' x₁ p₀ t ω - performativeOpt X ℓ D‖ ^ 2
      ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
        lam (le_of_lt hlam₀) hlam₁.le A η' n' x₁ p₀ t
  have hInt_eq : (∫ ω, ‖foIter X lam D A ℓ η n x₁ p₀ (superEpochStart TSup K) ω -
        performativeOpt X ℓ D‖ ^ 2
      ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
        lam (le_of_lt hlam₀) hlam₁.le A η n x₁ p₀ (superEpochStart TSup K)) =
      e (superEpochStart TSup K) := by
    dsimp [e]
    rw [hagreeK.2]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [(hagreeK.1 ω).1])
  have hstep_block (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (t : ℕ) (ht : t < TSup k) :
      e (superEpochStart TSup (k - 1) + t + 1) ≤
        (1 / (1 + ηSup k * α)) * e (superEpochStart TSup (k - 1) + t) +
          4 * ηSup k ^ 2 * σ ^ 2 / (1 + ηSup k * α) := by
    set idx := superEpochStart TSup (k - 1) + t
    have hidx_gt : superEpochStart TSup (k - 1) < idx + 1 := by omega
    have hidx_le : idx + 1 ≤ superEpochStart TSup k := by
      have heq : superEpochStart TSup k = superEpochStart TSup (k - 1) + TSup k := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hj, Nat.succ_sub_one, superEpochStart_succ]
      omega
    have hidx_leK : idx + 1 ≤ superEpochStart TSup K := by
      have hmono : ∀ a b, a ≤ b → superEpochStart TSup a ≤ superEpochStart TSup b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (Nat.le_add_right _ _)
      exact hidx_le.trans (hmono k K hkK)
    obtain ⟨hη_val, _, hn_log⟩ := hsched k hk1 hkK (idx + 1) hidx_gt hidx_le
    have hη'_val : η' (idx + 1) = ηSup k := by simp [η', hidx_leK, hη_val]
    have hn'_val : n' (idx + 1) = n (idx + 1) := by simp [n', hidx_leK]
    have hB : 0 < Real.sqrt (α * ηSup k) * σ :=
      mul_pos (Real.sqrt_pos.mpr (mul_pos hα (hηSup_pos k))) hVar.sigma_pos
    have hpow := pow_mul_le_of_log_div_log_le hlam₀ hlam₁ hC_nn hB hn_log
    rw [← hn'_val] at hpow
    have hprev_eq := hagree idx (Nat.le_of_succ_le hidx_leK)
    have h1step := fo_oneStep_sq_dist_le_of_bias_step hX hStand hMix hSmooth hLS
      (performativeOpt_isPerformativelyOptimal hX hStand hMix hα) hα (le_of_lt hlam₀)
      hlam₁.le (η := η') (n := n') (σ := σ) hx₁ hp₀ idx (hη'_val ▸ hηSup_pos k)
      (hη'_val ▸ hηSup_le_bound k hk1)
      (fun ω₀ ↦ by
        have hmem := foIter_mem hX.nonempty hX.isClosed hX.convex lam D A ℓ η' n' hx₁ p₀ idx ω₀
        have hv := hVar.variance_le idx ω₀ ((hprev_eq.1 ω₀).1 ▸ hmem)
        have hnext_eq : foNextDist X lam D A ℓ η' n' x₁ p₀ idx ω₀ =
            foNextDist X lam D A ℓ η n x₁ p₀ idx ω₀ := by
          simp only [foNextDist_def, hn'_val, (hprev_eq.1 ω₀).1, (hprev_eq.1 ω₀).2]
        simpa only [hn'_val, (hprev_eq.1 ω₀).1, hnext_eq] using hv)
      (fun ω₀ ↦ by
        have hbias := norm_foExpectedGrad_sub_gradient_performativeRisk_le hX hStand hLS
          (le_of_lt hlam₀) hlam₁ (η := η') (ηMax := ηSup 1) hη'_bound hn'_pos hx₁ hp₀
          idx ω₀ (A := A)
        have hsq : ‖foExpectedGrad lam (n' (idx + 1)) A ℓ
            (foNextDist X lam D A ℓ η' n' x₁ p₀ idx ω₀)
            (foIter X lam D A ℓ η' n' x₁ p₀ idx ω₀) -
            gradient (performativeRisk ℓ D)
              (foIter X lam D A ℓ η' n' x₁ p₀ idx ω₀)‖ ^ 2 ≤
            (Real.sqrt (α * ηSup k) * σ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbias.trans hpow) 2
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hα.le (hηSup_pos k).le), ← hη'_val] at hsq
        exact hsq)
    simpa only [e, hη'_val, idx] using h1step
  have hsuper_step (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
      e (superEpochStart TSup k) ≤
        (1 + ηSup k * α)⁻¹ ^ TSup k * e (superEpochStart TSup (k - 1)) +
          4 * ηSup k * σ ^ 2 / α := by
    have heq : superEpochStart TSup k = superEpochStart TSup (k - 1) + TSup k := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hj, Nat.succ_sub_one, superEpochStart_succ]
    rw [heq]
    exact unroll_contraction_le (hηSup_pos k) hα (superEpochStart TSup (k - 1)) (TSup k)
      (hstep_block k hk1 hkK)
  have he0 : e 0 = ‖x₁ - performativeOpt X ℓ D‖ ^ 2 := by
    dsimp [e]
    change ∫ ω : PUnit, ‖x₁ - performativeOpt X ℓ D‖ ^ 2 ∂Measure.dirac PUnit.unit = _
    rw [integral_dirac]
  have hK_ge1 : 1 ≤ K := by rw [hK]; exact le_max_left 1 _
  have he1 : e (superEpochStart TSup 1) ≤ ε / 2 + 4 * ηSup 1 * σ ^ 2 / α := by
    have hs1 := hsuper_step 1 le_rfl hK_ge1
    rw [Nat.sub_self, superEpochStart_zero, he0] at hs1
    have hq_term : (1 + ηSup 1 * α)⁻¹ ^ TSup 1 * ‖x₁ - performativeOpt X ℓ D‖ ^ 2 ≤ ε / 2 := by
      have hq_nn : 0 ≤ (1 + ηSup 1 * α)⁻¹ := inv_nonneg.mpr (by have := hηSup_pos 1; positivity)
      have h1 : (1 + ηSup 1 * α)⁻¹ ^ TSup 1 * ‖x₁ - performativeOpt X ℓ D‖ ^ 2 ≤
          (1 + ηSup 1 * α)⁻¹ ^ TSup 1 * R₀ :=
        mul_le_mul_of_nonneg_left hR₀.le (pow_nonneg hq_nn _)
      have hR₀_pos : 0 < R₀ := (sq_nonneg _).trans_lt hR₀
      by_cases hratio : 2 * R₀ / ε ≤ 1
      · have hq_le1 : (1 + ηSup 1 * α)⁻¹ ^ TSup 1 ≤ 1 :=
          pow_le_one₀ hq_nn (inv_le_one_of_one_le₀ (by linarith [mul_pos (hηSup_pos 1) hα]))
        have hR_le : R₀ ≤ ε / 2 := by linarith [(div_le_one hε).mp hratio]
        exact h1.trans ((mul_le_of_le_one_left hR₀_pos.le hq_le1).trans hR_le)
      · push Not at hratio
        have hT1_ge : 2 / (α * ηSup 1) * Real.log (2 * R₀ / ε) ≤ (TSup 1 : ℝ) := by
          rw [hT₁]
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        have hexp_base := inv_one_add_le_exp_neg_half (mul_pos (hηSup_pos 1) hα).le
          (hηSup_alpha_le 1 le_rfl)
        have hpow_exp : (1 + ηSup 1 * α)⁻¹ ^ TSup 1 ≤
            Real.exp (-(TSup 1 : ℝ) * (ηSup 1 * α) / 2) := by
          refine (pow_le_pow_left₀ hq_nn hexp_base _).trans_eq ?_
          rw [← Real.exp_nat_mul]; congr 1; ring
        have harg : -(TSup 1 : ℝ) * (ηSup 1 * α) / 2 ≤ -Real.log (2 * R₀ / ε) := by
          have hmul := mul_le_mul_of_nonneg_right hT1_ge
            (mul_pos (hηSup_pos 1) hα).le
          have hcancel : 2 / (α * ηSup 1) * Real.log (2 * R₀ / ε) * (ηSup 1 * α) =
              2 * Real.log (2 * R₀ / ε) := by
            field_simp [hα.ne', (hηSup_pos 1).ne']
          linarith
        have hexp_le : (1 + ηSup 1 * α)⁻¹ ^ TSup 1 ≤ ε / (2 * R₀) := by
          calc (1 + ηSup 1 * α)⁻¹ ^ TSup 1
              ≤ Real.exp (-(TSup 1 : ℝ) * (ηSup 1 * α) / 2) := hpow_exp
            _ ≤ Real.exp (-Real.log (2 * R₀ / ε)) := Real.exp_le_exp.mpr harg
            _ = ε / (2 * R₀) := by
                have hpos_r : 0 < 2 * R₀ / ε := by positivity
                rw [Real.exp_neg, Real.exp_log hpos_r, inv_div]
        calc (1 + ηSup 1 * α)⁻¹ ^ TSup 1 * ‖x₁ - performativeOpt X ℓ D‖ ^ 2
            ≤ (1 + ηSup 1 * α)⁻¹ ^ TSup 1 * R₀ := h1
          _ ≤ (ε / (2 * R₀)) * R₀ := mul_le_mul_of_nonneg_right hexp_le hR₀_pos.le
          _ = ε / 2 := by field_simp [hR₀_pos.ne']
    linarith
  have hq_quarter (k : ℕ) (hk2 : 2 ≤ k) : (1 + ηSup k * α)⁻¹ ^ TSup k ≤ (1 / 4 : ℝ) := by
    have hk1 : 1 ≤ k := by omega
    have hTk_ge : 2 * Real.log 4 / (α * ηSup k) ≤ (TSup k : ℝ) := by
      rw [hT_ge2 k hk2]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hexp_base := inv_one_add_le_exp_neg_half (mul_pos (hηSup_pos k) hα).le
      (hηSup_alpha_le k hk1)
    have hpow_exp : (1 + ηSup k * α)⁻¹ ^ TSup k ≤
        Real.exp (-(TSup k : ℝ) * (ηSup k * α) / 2) := by
      have hqk_nn : 0 ≤ (1 + ηSup k * α)⁻¹ := inv_nonneg.mpr (by have := hηSup_pos k; positivity)
      refine (pow_le_pow_left₀ hqk_nn hexp_base _).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    have harg : -(TSup k : ℝ) * (ηSup k * α) / 2 ≤ -Real.log 4 := by
      have hmul := mul_le_mul_of_nonneg_right hTk_ge (mul_pos (hηSup_pos k) hα).le
      have hcancel : 2 * Real.log 4 / (α * ηSup k) * (ηSup k * α) = 2 * Real.log 4 := by
        field_simp [hα.ne', (hηSup_pos k).ne']
      linarith
    calc (1 + ηSup k * α)⁻¹ ^ TSup k
        ≤ Real.exp (-(TSup k : ℝ) * (ηSup k * α) / 2) := hpow_exp
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr harg
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hsuper_closed (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
      e (superEpochStart TSup k) ≤
        (1 / 4 : ℝ) ^ (k - 1) * (ε / 2) +
          (2 * (1 / 2 : ℝ) ^ (k - 1) - (1 / 4 : ℝ) ^ (k - 1)) * (4 * ηSup 1 * σ ^ 2 / α) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have he1' : e (TSup 1) ≤ ε / 2 + 4 * ηSup 1 * σ ^ 2 / α := by
          simpa [superEpochStart_succ, superEpochStart_zero, zero_add] using he1
        simpa [Nat.sub_self, pow_zero] using (by norm_num; exact he1')
      · have ih' := ih hk_pos (Nat.le_of_succ_le hkK)
        have hstep_k := hsuper_step (k + 1) hk1 hkK
        have hk2 : 2 ≤ k + 1 := by omega
        have hq := hq_quarter (k + 1) hk2
        have he_nn : 0 ≤ e (superEpochStart TSup k) := integral_nonneg fun _ ↦ sq_nonneg _
        have hη_rel : ηSup (k + 1) = (1 / 2 : ℝ) ^ k * ηSup 1 := by
          rw [hηSup (k + 1), hηSup 1, pow_succ']; ring
        have hnoise_rel : 4 * ηSup (k + 1) * σ ^ 2 / α =
            (1 / 2 : ℝ) ^ k * (4 * ηSup 1 * σ ^ 2 / α) := by
          rw [hη_rel]; ring
        have hk_sub : k + 1 - 1 = k := by omega
        rw [hk_sub] at hstep_k ⊢
        calc e (superEpochStart TSup (k + 1))
            ≤ (1 + ηSup (k + 1) * α)⁻¹ ^ TSup (k + 1) * e (superEpochStart TSup k) +
                4 * ηSup (k + 1) * σ ^ 2 / α := hstep_k
          _ ≤ (1 / 4 : ℝ) * e (superEpochStart TSup k) +
                (1 / 2 : ℝ) ^ k * (4 * ηSup 1 * σ ^ 2 / α) := by
              rw [hnoise_rel]
              exact add_le_add (mul_le_mul_of_nonneg_right hq he_nn) le_rfl
          _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (k - 1) * (ε / 2) +
                (2 * (1 / 2 : ℝ) ^ (k - 1) - (1 / 4 : ℝ) ^ (k - 1)) *
                  (4 * ηSup 1 * σ ^ 2 / α)) +
                (1 / 2 : ℝ) ^ k * (4 * ηSup 1 * σ ^ 2 / α) :=
              add_le_add (mul_le_mul_of_nonneg_left ih' (by norm_num)) le_rfl
          _ = (1 / 4 : ℝ) ^ k * (ε / 2) +
                (2 * (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * (4 * ηSup 1 * σ ^ 2 / α) := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
              simp only [Nat.succ_sub_one, pow_succ]
              ring
  have hfinal_mse : e (superEpochStart TSup K) ≤ ε := by
    have hK_bnd := hsuper_closed K hK_ge1 le_rfl
    have hterm1 : (1 / 4 : ℝ) ^ (K - 1) * (ε / 2) ≤ ε / 2 := by
      have hp : (1 / 4 : ℝ) ^ (K - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hterm2 : (2 * (1 / 2 : ℝ) ^ (K - 1) - (1 / 4 : ℝ) ^ (K - 1)) *
        (4 * ηSup 1 * σ ^ 2 / α) ≤ ε / 2 := by
      have hcoef : 2 * (1 / 2 : ℝ) ^ (K - 1) - (1 / 4 : ℝ) ^ (K - 1) ≤
          2 * (1 / 2 : ℝ) ^ (K - 1) := sub_le_self _ (pow_nonneg (by norm_num) _)
      have h2K : (2 : ℝ) * (1 / 2 : ℝ) ^ (K - 1) = 4 / (2 : ℝ) ^ K := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        simp only [Nat.succ_sub_one, one_div, inv_pow, pow_succ']
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2m]; norm_num
      have hK_exp : 1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε)) ≤ (K : ℝ) := by
        rw [hK]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hpow2 : (32 : ℝ) * ηSup 1 * σ ^ 2 / (α * ε) ≤ (2 : ℝ) ^ K := by
        have hpos_arg : 0 < 16 * ηSup 1 * σ ^ 2 / (α * ε) := by
          have := hηSup_pos 1; have := hVar.sigma_pos; positivity
        have hpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hK_exp
        rw [Real.rpow_natCast] at hpow_le
        rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_logb two_pos (by norm_num) hpos_arg]
          at hpow_le
        have h216 : (2 : ℝ) * (16 * ηSup 1 * σ ^ 2 / (α * ε)) = 32 * ηSup 1 * σ ^ 2 / (α * ε) := by
          ring
        linarith
      have h4_le : 4 / (2 : ℝ) ^ K * (4 * ηSup 1 * σ ^ 2 / α) ≤ ε / 2 := by
        have h2K_ne : (2 : ℝ) ^ K ≠ 0 := by positivity
        have hdiv : 4 / (2 : ℝ) ^ K * (4 * ηSup 1 * σ ^ 2 / α) =
            16 * ηSup 1 * σ ^ 2 / (α * (2 : ℝ) ^ K) := by
          field_simp [h2K_ne, hα.ne']; ring
        rw [hdiv, div_le_div_iff₀ (by positivity) zero_lt_two]
        have hmul := mul_le_mul_of_nonneg_left hpow2 (mul_pos hα hε).le
        have hrhs : α * ε * (32 * ηSup 1 * σ ^ 2 / (α * ε)) = 32 * ηSup 1 * σ ^ 2 := by
          field_simp [hα.ne', hε.ne']
        rw [hrhs] at hmul
        linarith
      calc (2 * (1 / 2 : ℝ) ^ (K - 1) - (1 / 4 : ℝ) ^ (K - 1)) * (4 * ηSup 1 * σ ^ 2 / α)
          ≤ (2 * (1 / 2 : ℝ) ^ (K - 1)) * (4 * ηSup 1 * σ ^ 2 / α) :=
            mul_le_mul_of_nonneg_right hcoef (by have := hηSup_pos 1; positivity)
        _ = 4 / (2 : ℝ) ^ K * (4 * ηSup 1 * σ ^ 2 / α) := by rw [h2K]
        _ ≤ ε / 2 := h4_le
    linarith
  refine ⟨hInt_eq.trans_le hfinal_mse, ?_⟩
  -- Epoch complexity bound:
  have hT1_ub : (TSup 1 : ℝ) ≤ 8 * (G / α) ^ 2 * max 0 (Real.log (2 * R₀ / ε)) + 1 := by
    rw [hT₁]
    have hc : 2 / (α * ηSup 1) = 8 * (G / α) ^ 2 := by
      rw [hη₁_eq]; field_simp [hα.ne', hG_pos.ne']; ring
    rw [hc]
    set v := 8 * (G / α) ^ 2 * Real.log (2 * R₀ / ε)
    by_cases hv : v ≤ 0
    · have hceil : Nat.ceil v = 0 := Nat.ceil_eq_zero.mpr hv
      rw [hceil, max_eq_left (Nat.zero_le 1), Nat.cast_one]
      have hlog_nn : 0 ≤ 8 * (G / α) ^ 2 * max 0 (Real.log (2 * R₀ / ε)) := by positivity
      linarith
    · push Not at hv
      have hceil_lt : (Nat.ceil v : ℝ) < v + 1 := Nat.ceil_lt_add_one hv.le
      have hmax : max 1 (Nat.ceil v) = Nat.ceil v :=
        max_eq_right (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hv))
      have hv_le : v ≤ 8 * (G / α) ^ 2 * max 0 (Real.log (2 * R₀ / ε)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      rw [hmax]
      linarith
  rw [superEpochStart_eq_sum]
  push_cast
  rcases Nat.eq_or_lt_of_le hK_ge1 with hK1 | hK2
  · rw [← hK1, Finset.sum_range_one]
    have h2 : 0 ≤ 256 * Real.log 4 * σ ^ 2 / (α ^ 2 * ε) := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    linarith
  · have hsum_split : ∑ i ∈ Finset.range K, (TSup (i + 1) : ℝ) =
        (TSup 1 : ℝ) + ∑ i ∈ Finset.range (K - 1), (TSup (i + 2) : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      rw [Finset.sum_range_succ', Nat.succ_sub_one, add_comm]
    rw [hsum_split]
    have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
        linarith
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg,
          inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        linarith
      calc Real.exp (1 : ℝ) = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by ring_nf
        _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
        _ ≤ 2 * 2 := mul_le_mul hexp_half hexp_half (Real.exp_pos _).le zero_le_two
        _ = 4 := by norm_num
    have hTk_ub (i : ℕ) : (TSup (i + 2) : ℝ) ≤
        (4 * Real.log 4 / (α * ηSup 1)) * (2 : ℝ) ^ (i + 1) := by
      rw [hT_ge2 (i + 2) (by omega)]
      set y := 2 * Real.log 4 / (α * ηSup (i + 2))
      have hη_rel : ηSup (i + 2) = ηSup 1 * (1 / 2 : ℝ) ^ (i + 1) := by
        rw [hηSup (i + 2), hηSup 1, pow_succ']; ring
      have hy_ge1 : 1 ≤ y := by
        have hαη : α * ηSup (i + 2) ≤ 1 := by
          rw [mul_comm]; exact hηSup_alpha_le (i + 2) (by omega)
        dsimp [y]
        rw [le_div_iff₀ (mul_pos hα (hηSup_pos (i + 2)))]
        linarith
      have hceil_le : (Nat.ceil y : ℝ) ≤ 2 * y := by
        have hlt := Nat.ceil_lt_add_one (zero_le_one.trans hy_ge1)
        linarith
      have hmax : max 1 (Nat.ceil y) = Nat.ceil y :=
        max_eq_right (Nat.ceil_pos.mpr (zero_lt_one.trans_le hy_ge1))
      rw [hmax]
      refine hceil_le.trans_eq ?_
      dsimp [y]
      rw [hη_rel]
      have hpow2ne : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
      have hdiv2 : (1 / 2 : ℝ) ^ (i + 1) = ((2 : ℝ) ^ (i + 1))⁻¹ := by rw [one_div, inv_pow]
      rw [hdiv2]
      field_simp [hα.ne', (hηSup_pos 1).ne', hpow2ne]
      ring
    have hK_ceil : K = Nat.ceil (1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε))) := by
      have hceil_ge1 : 1 ≤ Nat.ceil (1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε))) := by
        omega
      rw [hK]; exact max_eq_right hceil_ge1
    have hK_arg_gt : 1 < 1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε)) := by
      by_contra hle
      push Not at hle
      have hceil_le1 : Nat.ceil (1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε))) ≤ 1 :=
        Nat.ceil_le.mpr (by exact_mod_cast hle)
      omega
    have hK_lt : (K : ℝ) < 2 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε)) := by
      rw [hK_ceil]
      linarith [Nat.ceil_lt_add_one (by linarith :
        0 ≤ 1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε)))]
    have h2K_le : (2 : ℝ) ^ K ≤ 64 * ηSup 1 * σ ^ 2 / (α * ε) := by
      have hpos_arg : 0 < 16 * ηSup 1 * σ ^ 2 / (α * ε) := by
        have := hηSup_pos 1; have := hVar.sigma_pos; positivity
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hK_lt.le
      rw [Real.rpow_natCast] at hpow
      rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hpos_arg] at hpow
      have h416 : (4 : ℝ) * (16 * ηSup 1 * σ ^ 2 / (α * ε)) = 64 * ηSup 1 * σ ^ 2 / (α * ε) := by
        ring
      linarith [h416]
    have hgeom_2 : ∑ i ∈ Finset.range (K - 1), (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ K := by
      have h1 : ∑ i ∈ Finset.range (K - 1), (2 : ℝ) ^ (i + 1) =
          2 * ∑ i ∈ Finset.range (K - 1), (2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      have h2 : ∑ i ∈ Finset.range (K - 1), (2 : ℝ) ^ i = (2 : ℝ) ^ (K - 1) - 1 := by
        have hg := geom_sum_mul (2 : ℝ) (K - 1)
        norm_num at hg
        exact hg
      rw [h1, h2]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      simp only [Nat.succ_sub_one, pow_succ']
      linarith
    have hsum_ge2 : ∑ i ∈ Finset.range (K - 1), (TSup (i + 2) : ℝ) ≤
        256 * Real.log 4 * σ ^ 2 / (α ^ 2 * ε) := by
      calc ∑ i ∈ Finset.range (K - 1), (TSup (i + 2) : ℝ)
          ≤ ∑ i ∈ Finset.range (K - 1), (4 * Real.log 4 / (α * ηSup 1)) * (2 : ℝ) ^ (i + 1) :=
            Finset.sum_le_sum fun i _ ↦ hTk_ub i
        _ = (4 * Real.log 4 / (α * ηSup 1)) * ∑ i ∈ Finset.range (K - 1), (2 : ℝ) ^ (i + 1) := by
            rw [Finset.mul_sum]
        _ ≤ (4 * Real.log 4 / (α * ηSup 1)) * (2 : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left hgeom_2 (by have := hηSup_pos 1; positivity)
        _ ≤ (4 * Real.log 4 / (α * ηSup 1)) * (64 * ηSup 1 * σ ^ 2 / (α * ε)) :=
            mul_le_mul_of_nonneg_left h2K_le (by have := hηSup_pos 1; positivity)
        _ = 256 * Real.log 4 * σ ^ 2 / (α ^ 2 * ε) := by
            field_simp [hα.ne', (hηSup_pos 1).ne', hε.ne']; ring
    linarith

/-- **Constructive super-epoch schedule realization of Corollary 2**:
instantiates `fo_superEpoch_convergence_repaired` with explicit piecewise-constant schedules
`superEpochMap ηSup TSup K` and `superEpochMap nSup TSup K`. -/
theorem fo_superEpoch_convergence_concrete [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ G H σ lam ε R₀ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hMix : IsMixtureDominant X ℓ D)
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hLS : IsLocationScaleFamily D P A)
    (hα : 0 < ξ - 2 * γ * β) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) {x₁ : E} (hx₁ : x₁ ∈ X)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (hε : 0 < ε) (hR₀ : ‖x₁ - performativeOpt X ℓ D‖ ^ 2 < R₀)
    (hVar :
      let α := ξ - 2 * γ * β
      let ηSup : ℕ → ℝ := fun k ↦ (α / (2 * G ^ 2)) * (1 / 2 : ℝ) ^ k
      let TSup : ℕ → ℕ := fun k ↦
        if k ≤ 1 then max 1 (Nat.ceil (2 / (α * ηSup 1) * Real.log (2 * R₀ / ε)))
        else max 1 (Nat.ceil (2 * Real.log 4 / (α * ηSup k)))
      let K := max 1 (Nat.ceil (1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε))))
      let nSup : ℕ → ℕ := fun k ↦
        max 1 (Nat.ceil (Real.log ((β * Real.sqrt (1 + ‖A‖ ^ 2) *
          (maxWasserstein1 X D p₀ + γ * ηSup 1 * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L) /
          (Real.sqrt (α * ηSup k) * σ)) / Real.log (1 / lam)))
      let η := superEpochMap ηSup TSup K
      let n := superEpochMap nSup TSup K
      HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ σ) :
    let α := ξ - 2 * γ * β
    let ηSup : ℕ → ℝ := fun k ↦ (α / (2 * G ^ 2)) * (1 / 2 : ℝ) ^ k
    let TSup : ℕ → ℕ := fun k ↦
      if k ≤ 1 then max 1 (Nat.ceil (2 / (α * ηSup 1) * Real.log (2 * R₀ / ε)))
      else max 1 (Nat.ceil (2 * Real.log 4 / (α * ηSup k)))
    let K := max 1 (Nat.ceil (1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε))))
    let nSup : ℕ → ℕ := fun k ↦
      max 1 (Nat.ceil (Real.log ((β * Real.sqrt (1 + ‖A‖ ^ 2) *
        (maxWasserstein1 X D p₀ + γ * ηSup 1 * L * (1 + ‖A‖) / (1 - lam) ^ 2) + ‖A‖ * L) /
        (Real.sqrt (α * ηSup k) * σ)) / Real.log (1 / lam)))
    let η := superEpochMap ηSup TSup K
    let n := superEpochMap nSup TSup K
    (∫ ω, ‖foIter X lam D A ℓ η n x₁ p₀ (superEpochStart TSup K) ω -
          performativeOpt X ℓ D‖ ^ 2
        ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
          (measurable_D_of_isLocationScaleFamily hLS) lam (le_of_lt hlam₀) hlam₁.le A η n x₁ p₀
          (superEpochStart TSup K)) ≤ ε ∧
    (superEpochStart TSup K : ℝ) ≤
      8 * (G / α) ^ 2 * max 0 (Real.log (2 * R₀ / ε)) +
        256 * Real.log 4 * σ ^ 2 / (α ^ 2 * ε) + 1 := by
  intro α ηSup TSup K nSup η n
  refine fo_superEpoch_convergence_repaired hX hStand hMix hSmooth hLS hα hlam₀ hlam₁ hx₁
    hp₀ hε hR₀ (fun _ ↦ rfl) (by simp [TSup, α, ηSup])
    (fun k hk ↦ by simp [TSup, α, ηSup, show ¬ k ≤ 1 by omega])
    rfl hVar (fun k hk1 hkK s hgt hle ↦ ?_)
  have hη_eq : η s = ηSup k := superEpochMap_eq ηSup TSup hk1 hkK hgt hle
  have hn_eq : n s = nSup k := superEpochMap_eq nSup TSup hk1 hkK hgt hle
  refine ⟨hη_eq, ?_, ?_⟩
  · rw [hn_eq]
    exact le_max_left 1 _
  · rw [hn_eq]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))

end SuperEpochConvergence

end SuperEpoch


end Papers.arxiv_2204_08281
