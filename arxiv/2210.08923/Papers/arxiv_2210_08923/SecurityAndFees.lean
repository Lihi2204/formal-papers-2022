module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Kamali, Shayan Shabihi, Mohammad Taha
   Fakharian, Alireza Arbabi, Pouriya Tajmehrabi, Mohammad Saadati, Behnam Bahrak, "RPoA:
   Redefined Proof of Activity", arXiv:2210.08923 (v3), https://arxiv.org/abs/2210.08923.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2210_08923.ActivitySystem

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation

/-!
# RPoA Security and Upload Fees

Formalization of the security model and fee mechanisms of Redefined Proof of Activity (RPoA)
from Sections IV and V of Kamali, Shabihi, Fakharian, Arbabi, Tajmehrabi, Saadati, and Bahrak,
*RPoA: Redefined Proof of Activity*, `arXiv:2210.08923v3`.

## Main declarations

* `Papers.arxiv_2210_08923.userPowerRaw` and `Papers.arxiv_2210_08923.userPower`: raw and
  activity-normalized user power over a finite set of network users, together with
  `userPower_nonneg`, `userPower_le_one`, `sum_userPower_eq_one`, `coalition_majority_power_iff`
  characterizing $> 50\%$ coalition power, `userPower_eq_pow_of_const_activity`, and
  `userPowerRaw_sum_ne_one_counterexample` showing that unnormalized denominator weights can fail
  to sum to `1`.
* `Papers.arxiv_2210_08923.entranceFee`: Sybil-resistant entrance fee `γ * Real.sqrt H`, with
  positivity, strict monotonicity in block height `H`, and the multi-identity Sybil cost penalty
  `entranceFee_sybil_penalty`.
* `Papers.arxiv_2210_08923.baseServiceFee`: base service transaction fee `α * (w / Ω)`, with
  bounds and strict monotonicity in transaction worth `w`.
* `Papers.arxiv_2210_08923.uploadFee`: net payable upload fee `γ * baseServiceFee α Ω w * ψ`,
  with strict monotonicity in both user activity `ψ` and transaction worth `w`, and an upper bound
  `uploadFee_le_of_userActivity` under `userActivity`.

## Source correspondence

Formalizes Definitions 8–11, Equations (7)–(10), the $> 50\%$ coalition threshold, Sybil
entrance fee growth, and dynamic upload fee monotonicity from Sections IV and V of
`arXiv:2210.08923v3`.

## Formalization Notes

In Equation (7) of `arXiv:2210.08923v3`, the denominator of user power writes `g(u') \cdot w(u')`
instead of `g(u') \cdot \psi(u')`; `userPowerRaw` formalizes the literal formula while
`userPower` formalizes the normalized power with `w = \psi`, and
`userPowerRaw_sum_ne_one_counterexample` witnesses a positive configuration whose raw powers do
not sum to `1`.
-/

@[expose] public section

namespace Papers.arxiv_2210_08923

/-- Raw user power `(g u * ψ u) / ∑ u' ∈ S, g u' * w u'` over a finite user set `S` with
hashing power `g`, user activity `ψ`, and denominator weight function `w`. -/
noncomputable def userPowerRaw {U : Type*} (S : Finset U) (g ψ w : U → ℝ) (u : U) : ℝ :=
  (g u * ψ u) / ∑ u' ∈ S, g u' * w u'

/-- Normalized user power `(g u * ψ u) / ∑ u' ∈ S, g u' * ψ u'` over a finite user set `S`
with hashing power `g` and user activity `ψ`. -/
noncomputable def userPower {U : Type*} (S : Finset U) (g ψ : U → ℝ) (u : U) : ℝ :=
  (g u * ψ u) / ∑ u' ∈ S, g u' * ψ u'

/-- Definitional unfolding of `userPowerRaw`. -/
theorem userPowerRaw_def {U : Type*} (S : Finset U) (g ψ w : U → ℝ) (u : U) :
    userPowerRaw S g ψ w u = (g u * ψ u) / ∑ u' ∈ S, g u' * w u' := rfl

/-- Definitional unfolding of `userPower`. -/
theorem userPower_def {U : Type*} (S : Finset U) (g ψ : U → ℝ) (u : U) :
    userPower S g ψ u = (g u * ψ u) / ∑ u' ∈ S, g u' * ψ u' := rfl

/-- When the denominator weight function coincides with user activity `ψ`, `userPowerRaw` reduces
to `userPower`. -/
@[simp]
theorem userPowerRaw_self_eq {U : Type*} (S : Finset U) (g ψ : U → ℝ) (u : U) :
    userPowerRaw S g ψ ψ u = userPower S g ψ u := rfl

/-- For nonnegative hashing power `g` and nonnegative activity `ψ` on `S` and at `u`,
`userPower S g ψ u` is nonnegative. -/
theorem userPower_nonneg {U : Type*} {S : Finset U} {g ψ : U → ℝ} {u : U}
    (hg : ∀ u' ∈ S, 0 ≤ g u') (hψ : ∀ u' ∈ S, 0 ≤ ψ u')
    (hgu : 0 ≤ g u) (hψu : 0 ≤ ψ u) :
    0 ≤ userPower S g ψ u := by
  rw [userPower]
  exact div_nonneg (mul_nonneg hgu hψu)
    (Finset.sum_nonneg fun u' hu' ↦ mul_nonneg (hg u' hu') (hψ u' hu'))

/-- For `u ∈ S`, nonnegative `g` and `ψ` on `S`, and strictly positive total weighted activity
`∑ u' ∈ S, g u' * ψ u'`, `userPower S g ψ u` is at most `1`. -/
theorem userPower_le_one {U : Type*} {S : Finset U} {g ψ : U → ℝ} {u : U}
    (hu : u ∈ S) (hg : ∀ u' ∈ S, 0 ≤ g u') (hψ : ∀ u' ∈ S, 0 ≤ ψ u')
    (htot : 0 < ∑ u' ∈ S, g u' * ψ u') :
    userPower S g ψ u ≤ 1 := by
  rw [userPower, div_le_one htot]
  exact Finset.single_le_sum (fun u' hu' ↦ mul_nonneg (hg u' hu') (hψ u' hu')) hu

/-- Whenever the total weighted activity `∑ u' ∈ S, g u' * ψ u'` is nonzero, the normalized user
powers `userPower S g ψ u` sum to `1` over `S`. -/
theorem sum_userPower_eq_one {U : Type*} (S : Finset U) (g ψ : U → ℝ)
    (htot : ∑ u' ∈ S, g u' * ψ u' ≠ 0) :
    ∑ u ∈ S, userPower S g ψ u = 1 := by
  simp only [userPower]
  rw [← Finset.sum_div, div_self htot]

/-- For a coalition `A ⊆ S` and strictly positive total weighted activity
`∑ u' ∈ S, g u' * ψ u'`, the coalition holds strictly more than half of the network power if and
only if its weighted activity exceeds that of the complement `S \ A`. -/
theorem coalition_majority_power_iff {U : Type*} [DecidableEq U] {S A : Finset U}
    {g ψ : U → ℝ} (hA : A ⊆ S) (htot : 0 < ∑ u' ∈ S, g u' * ψ u') :
    1 / 2 < ∑ u ∈ A, userPower S g ψ u ↔
      ∑ u ∈ S \ A, g u * ψ u < ∑ u ∈ A, g u * ψ u := by
  simp only [userPower, ← Finset.sum_div]
  rw [lt_div_iff₀ htot, ← Finset.sum_sdiff hA]
  constructor <;> intro h <;> linarith

/-- When all users in `S` have the same nonzero activity `ψ₀`, the normalized power of `u ∈ S`
reduces to its share `g u / ∑ u' ∈ S, g u'` of total hashing power. -/
theorem userPower_eq_pow_of_const_activity {U : Type*} {S : Finset U} {g ψ : U → ℝ} {ψ₀ : ℝ}
    (hψ : ∀ u' ∈ S, ψ u' = ψ₀) (hψ₀ : ψ₀ ≠ 0) (u : U) (hu : u ∈ S) :
    userPower S g ψ u = g u / ∑ u' ∈ S, g u' := by
  rw [userPower, hψ u hu]
  have hden : ∑ u' ∈ S, g u' * ψ u' = (∑ u' ∈ S, g u') * ψ₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u' hu' ↦ by rw [hψ u' hu']
  rw [hden, mul_div_mul_right (g u) (∑ u' ∈ S, g u') hψ₀]

/-- Counterexample showing that if the denominator weight `w` differs from user activity `ψ`,
the raw powers `userPowerRaw S g ψ w u` need not sum to `1` even when all hashing powers,
activities, and weights are strictly positive. -/
theorem userPowerRaw_sum_ne_one_counterexample :
    let S : Finset (Fin 2) := Finset.univ
    let g : Fin 2 → ℝ := ![1, 1]
    let ψ : Fin 2 → ℝ := fun i ↦
      userActivity 1 1 1 1 1 ({0} : Finset ℕ) (fun _ ↦ 0) (fun _ ↦ if i = 0 then 1 else 1)
    let w : Fin 2 → ℝ := ![1, 1]
    (∀ u ∈ S, 0 < g u ∧ 1 ≤ ψ u ∧ 0 < w u) ∧ ∑ u ∈ S, userPowerRaw S g ψ w u ≠ 1 := by
  intro S g ψ w
  have hψ : ∀ i : Fin 2, ψ i = 3 / 2 := by
    intro i
    change userActivity 1 1 1 1 1 ({0} : Finset ℕ) (fun _ ↦ 0)
      (fun _ ↦ if i = 0 then 1 else 1) = 3 / 2
    simp only [ite_self]
    rw [userActivity_def, Finset.sum_singleton, txActivity_elapsed_zero one_ne_zero,
      worthFactor_def]
    norm_num
  have hden : ∑ u' ∈ S, g u' * w u' = 2 := by
    rw [Fin.sum_univ_two]
    norm_num [g, w]
  refine ⟨fun u _hu ↦ ?_, ?_⟩
  · rw [hψ u]
    fin_cases u <;> norm_num [g, w]
  · rw [Fin.sum_univ_two]
    simp only [userPowerRaw_def, hden, hψ]
    norm_num [g]

/-- Sybil-resistant entrance fee `γ * Real.sqrt H` charged upon a user's first service
transaction at block height `H`, with base entrance fee `γ`. -/
noncomputable def entranceFee (γ H : ℝ) : ℝ :=
  γ * Real.sqrt H

/-- Definitional unfolding of `entranceFee`. -/
theorem entranceFee_def (γ H : ℝ) : entranceFee γ H = γ * Real.sqrt H := rfl

/-- At block height `0`, the entrance fee `entranceFee γ 0` equals `0`. -/
@[simp]
theorem entranceFee_zero (γ : ℝ) : entranceFee γ 0 = 0 := by
  simp [entranceFee]

/-- For nonnegative base entrance fee `0 ≤ γ`, `entranceFee γ H` is nonnegative. -/
theorem entranceFee_nonneg {γ : ℝ} (H : ℝ) (hγ : 0 ≤ γ) : 0 ≤ entranceFee γ H :=
  mul_nonneg hγ (Real.sqrt_nonneg H)

/-- For strictly positive base entrance fee `0 < γ` and block height `0 < H`,
`entranceFee γ H` is strictly positive. -/
theorem entranceFee_pos {γ H : ℝ} (hγ : 0 < γ) (hH : 0 < H) : 0 < entranceFee γ H :=
  mul_pos hγ (Real.sqrt_pos.mpr hH)

/-- For `0 < γ`, `entranceFee γ` is strictly monotone in block height on `[0, +∞)`. -/
theorem entranceFee_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (entranceFee γ) (Set.Ici 0) := by
  intro H₁ hH₁ H₂ _hH₂ hH
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hH₁ hH) hγ

/-- Operating `k ≥ 2` Sybil identities at positive block height `0 < H` with base fee `0 < γ`
strictly increases the total entrance fee compared to a single identity. -/
theorem entranceFee_sybil_penalty {γ H : ℝ} {k : ℕ} (hγ : 0 < γ) (hH : 0 < H) (hk : 2 ≤ k) :
    entranceFee γ H < (k : ℝ) * entranceFee γ H :=
  lt_mul_of_one_lt_left (entranceFee_pos hγ hH) (by exact_mod_cast (by omega : 1 < k))

/-- Base service transaction fee `α * (w / Ω)` for a transaction of worth `w`, where `α` is
the base fee and `Ω` is the maximum service transaction worth allowed per block. -/
noncomputable def baseServiceFee (α Ω w : ℝ) : ℝ :=
  α * (w / Ω)

/-- Definitional unfolding of `baseServiceFee`. -/
theorem baseServiceFee_def (α Ω w : ℝ) : baseServiceFee α Ω w = α * (w / Ω) := rfl

/-- A service transaction of worth `0` has base service fee `0`. -/
@[simp]
theorem baseServiceFee_zero (α Ω : ℝ) : baseServiceFee α Ω 0 = 0 := by
  simp [baseServiceFee]

/-- For nonnegative `α`, `Ω`, and `w`, `baseServiceFee α Ω w` is nonnegative. -/
theorem baseServiceFee_nonneg {α Ω w : ℝ} (hα : 0 ≤ α) (hΩ : 0 ≤ Ω) (hw : 0 ≤ w) :
    0 ≤ baseServiceFee α Ω w :=
  mul_nonneg hα (div_nonneg hw hΩ)

/-- For strictly positive `α`, `Ω`, and `w`, `baseServiceFee α Ω w` is strictly positive. -/
theorem baseServiceFee_pos {α Ω w : ℝ} (hα : 0 < α) (hΩ : 0 < Ω) (hw : 0 < w) :
    0 < baseServiceFee α Ω w :=
  mul_pos hα (div_pos hw hΩ)

/-- When transaction worth `w` does not exceed the per-block maximum `Ω` (with `0 ≤ α` and
`0 < Ω`), `baseServiceFee α Ω w` is at most `α`. -/
theorem baseServiceFee_le_alpha {α Ω w : ℝ} (hα : 0 ≤ α) (hΩ : 0 < Ω) (hw : w ≤ Ω) :
    baseServiceFee α Ω w ≤ α := by
  rw [baseServiceFee]
  exact mul_le_of_le_one_right hα (div_le_one_of_le₀ hw hΩ.le)

/-- For `0 < α` and `0 < Ω`, `baseServiceFee α Ω` is strictly monotone in transaction worth
`w`. -/
theorem baseServiceFee_strictMono {α Ω : ℝ} (hα : 0 < α) (hΩ : 0 < Ω) :
    StrictMono (baseServiceFee α Ω) :=
  fun _ _ hw ↦ mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hw hΩ) hα

/-- Net payable upload fee `γ * baseServiceFee α Ω w * ψ` for a user with activity `ψ`
submitting a service transaction of worth `w`, with base fee constants `γ`, `α` and per-block
maximum worth `Ω`. -/
noncomputable def uploadFee (γ α Ω w ψ : ℝ) : ℝ :=
  γ * baseServiceFee α Ω w * ψ

/-- Definitional unfolding of `uploadFee`. -/
theorem uploadFee_def (γ α Ω w ψ : ℝ) :
    uploadFee γ α Ω w ψ = γ * baseServiceFee α Ω w * ψ := rfl

/-- Expanded rational form `γ * α * (w / Ω) * ψ` of `uploadFee γ α Ω w ψ`. -/
theorem uploadFee_eq (γ α Ω w ψ : ℝ) :
    uploadFee γ α Ω w ψ = γ * α * (w / Ω) * ψ := by
  rw [uploadFee, baseServiceFee]
  ring

/-- A service transaction of worth `0` has net payable upload fee `0`. -/
@[simp]
theorem uploadFee_worth_zero (γ α Ω ψ : ℝ) : uploadFee γ α Ω 0 ψ = 0 := by
  simp [uploadFee]

/-- For nonnegative parameters `γ`, `α`, `Ω`, `w`, and `ψ`, `uploadFee γ α Ω w ψ` is
nonnegative. -/
theorem uploadFee_nonneg {γ α Ω w ψ : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hΩ : 0 ≤ Ω)
    (hw : 0 ≤ w) (hψ : 0 ≤ ψ) : 0 ≤ uploadFee γ α Ω w ψ :=
  mul_nonneg (mul_nonneg hγ (baseServiceFee_nonneg hα hΩ hw)) hψ

/-- For strictly positive parameters `γ`, `α`, `Ω`, `w`, and `ψ`, `uploadFee γ α Ω w ψ` is
strictly positive. -/
theorem uploadFee_pos {γ α Ω w ψ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hΩ : 0 < Ω)
    (hw : 0 < w) (hψ : 0 < ψ) : 0 < uploadFee γ α Ω w ψ :=
  mul_pos (mul_pos hγ (baseServiceFee_pos hα hΩ hw)) hψ

/-- For strictly positive `γ`, `α`, `Ω`, and `w`, `uploadFee γ α Ω w` is strictly monotone in
user activity `ψ`. -/
theorem uploadFee_strictMono_activity {γ α Ω w : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hΩ : 0 < Ω) (hw : 0 < w) : StrictMono (uploadFee γ α Ω w) :=
  fun _ _ hψ ↦ mul_lt_mul_of_pos_left hψ (mul_pos hγ (baseServiceFee_pos hα hΩ hw))

/-- For strictly positive `γ`, `α`, `Ω`, and `ψ`, `fun w ↦ uploadFee γ α Ω w ψ` is strictly
monotone in transaction worth `w`. -/
theorem uploadFee_strictMono_worth {γ α Ω ψ : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hΩ : 0 < Ω) (hψ : 0 < ψ) : StrictMono (fun w ↦ uploadFee γ α Ω w ψ) :=
  fun _ _ hw ↦ mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (baseServiceFee_strictMono hα hΩ hw) hγ) hψ

/-- For a user whose activity is computed via `userActivity` over a finite transaction set `S`,
the net payable upload fee is bounded above by the upload fee evaluated at the activity cap
`1 + S.card * (α * χ)`. -/
theorem uploadFee_le_of_userActivity {ι : Type*} {γ α_fee Ω w α T r χ L : ℝ}
    {S : Finset ι} {p txw : ι → ℝ} (hγ : 0 ≤ γ) (hαf : 0 ≤ α_fee) (hΩ : 0 < Ω)
    (hw : 0 ≤ w) (hα : 0 ≤ α) (hT : 0 < T) (hr : 0 ≤ r) (hχ : 0 < χ) (hL : 0 < L)
    (hp : ∀ i ∈ S, 0 ≤ p i) (htxw : ∀ i ∈ S, 0 ≤ txw i) :
    uploadFee γ α_fee Ω w (userActivity α T r χ L S p txw) ≤
      uploadFee γ α_fee Ω w (1 + (S.card : ℝ) * (α * χ)) := by
  rw [uploadFee, uploadFee]
  gcongr
  · exact mul_nonneg hγ (baseServiceFee_nonneg hαf hΩ.le hw)
  · exact userActivity_le_bound hα hT hr hχ hL hp htxw

end Papers.arxiv_2210_08923
