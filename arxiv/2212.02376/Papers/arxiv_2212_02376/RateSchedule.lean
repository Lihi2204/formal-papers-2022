module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v4), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.FiniteHorizonRate
public import Papers.arxiv_2212_02376.KPolynomialBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizon-Dependent `K`, Step-Size Shift `ω`, and Rate Schedule (`arXiv:2212.02376v4`)

Choice of horizon-dependent Neumann truncation depth `K = Θ(log T)` and step-size shift
`ω = max {2, K^9 / α_{max,1}^3}`, verification of the Theorem 1 step-size ceiling conditions
`α_0 ≤ α_max(m, K, λ)` and `β_0 ≤ 1 / (μ_g + L_g)`, and asymptotic `T^{-2/3}` bounds on
`1 / (α_T T)` and `1 / (α_{-1} α_T T)` for `arXiv:2212.02376v4`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_02376.theoremK`, `Papers.arxiv_2212_02376.BilevelParams.kLogFactor`,
  `Papers.arxiv_2212_02376.theoremK_ge_log`, `Papers.arxiv_2212_02376.theoremK_le`:
  horizon-dependent Neumann truncation depth `K` and its logarithmic bounds.
* `Papers.arxiv_2212_02376.omegaShift`, `Papers.arxiv_2212_02376.omegaShift_ge_two`,
  `Papers.arxiv_2212_02376.omegaShift_rpow_one_third_le`,
  `Papers.arxiv_2212_02376.omegaShift_rpow_two_thirds_le`: step-size shift `ω` and bounds.
* `Papers.arxiv_2212_02376.alphaSeq_omegaShift_zero_le_alphaMax`,
  `Papers.arxiv_2212_02376.beta_omegaShift_zero_le`: Theorem 1 step-size ceiling verification.
* `Papers.arxiv_2212_02376.one_div_alphaSeq_T_mul_T_le`,
  `Papers.arxiv_2212_02376.one_div_alphaSeq_neg_one_alphaSeq_T_mul_T_le`: explicit `T^{-2/3}`
  rate bounds for the telescoped denominators.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec5_ConvergenceAnalysis.tex:139-163,312-321` (Theorem 1): `theoremK`,
  `omegaShift`, `alphaSeq_omegaShift_zero_le_alphaMax`, `beta_omegaShift_zero_le`,
  `one_div_alphaSeq_T_mul_T_le`, `one_div_alphaSeq_neg_one_alphaSeq_T_mul_T_le`.

## Formalization Notes

* `Sec5_ConvergenceAnalysis.tex:140,316`: line 316 prints `μ_g / L_g` in place
  of `L_g / μ_g`; `theoremK` uses the true `L_g / μ_g` ratio from line 140.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

section ScheduleChoice

/-- Horizon-dependent Neumann truncation depth
`K = max 1 ⌈(L_g / μ_g) log(C_{g_{xy}} C_{f_y} T / μ_g)⌉`. -/
noncomputable def theoremK (pm : BilevelParams) (T : ℕ) : ℕ :=
  max 1 (Nat.ceil ((pm.L_g / pm.μ_g) * Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g)))

theorem theoremK_def (pm : BilevelParams) (T : ℕ) :
    theoremK pm T =
      max 1 (Nat.ceil ((pm.L_g / pm.μ_g) * Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g))) :=
  by rfl

scoped instance instNeZeroTheoremK (pm : BilevelParams) (T : ℕ) : NeZero (theoremK pm T) :=
  ⟨by simp [theoremK]⟩

theorem theoremK_ge_one (pm : BilevelParams) (T : ℕ) : 1 ≤ theoremK pm T := by
  rw [theoremK_def pm T]
  exact le_max_left _ _

theorem theoremK_ge_log (pm : BilevelParams) (T : ℕ) :
    (pm.L_g / pm.μ_g) * Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g) ≤ (theoremK pm T : ℝ) := by
  have h1 : (pm.L_g / pm.μ_g) * Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g) ≤
      (Nat.ceil ((pm.L_g / pm.μ_g) *
        Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g)) : ℝ) :=
    Nat.le_ceil _
  exact h1.trans (by exact_mod_cast le_max_right 1 _)

/-- Problem-dependent constant bounding `theoremK pm T ≤ kLogFactor * (log T + 1)`. -/
noncomputable def BilevelParams.kLogFactor (pm : BilevelParams) : ℝ :=
  1 + (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) + pm.L_g / pm.μ_g

theorem BilevelParams.kLogFactor_def (pm : BilevelParams) :
    pm.kLogFactor =
      1 + (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) + pm.L_g / pm.μ_g :=
  by rfl

theorem BilevelParams.kLogFactor_ge_one (pm : BilevelParams)
    (hμ : 0 < pm.μ_g) (hL : 0 ≤ pm.L_g) : 1 ≤ pm.kLogFactor := by
  rw [BilevelParams.kLogFactor_def]
  have h1 : 0 ≤ pm.L_g / pm.μ_g := div_nonneg hL hμ.le
  have h2 : 0 ≤ (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) :=
    mul_nonneg h1 (le_max_left _ _)
  linarith

theorem BilevelParams.kLogFactor_pos (pm : BilevelParams)
    (hμ : 0 < pm.μ_g) (hL : 0 ≤ pm.L_g) : 0 < pm.kLogFactor :=
  lt_of_lt_of_le zero_lt_one (pm.kLogFactor_ge_one hμ hL)

/-- Upper bound `theoremK pm T ≤ pm.kLogFactor * (log T + 1)` for every `T ≥ 1`. -/
theorem theoremK_le (pm : BilevelParams) (hμ : 0 < pm.μ_g) (hL : 0 ≤ pm.L_g)
    (hC : 0 < pm.C_gxy) (hCf : 0 ≤ pm.C_fy) {T : ℕ} (hT : 1 ≤ T) :
    (theoremK pm T : ℝ) ≤ pm.kLogFactor * (Real.log (T : ℝ) + 1) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
  have hratio : 0 ≤ pm.L_g / pm.μ_g := div_nonneg hL hμ.le
  set x : ℝ := (pm.L_g / pm.μ_g) * Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g)
  have hK_le : (theoremK pm T : ℝ) ≤
      1 + (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) +
        (pm.L_g / pm.μ_g) * Real.log (T : ℝ) := by
    have hx_le : x ≤ (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) +
        (pm.L_g / pm.μ_g) * Real.log (T : ℝ) := by
      rcases eq_or_lt_of_le hCf with hCf0 | hCfpos
      · have hx0 : x = 0 := by simp [x, ← hCf0]
        rw [hx0]
        positivity
      · have hA : 0 < pm.C_gxy * pm.C_fy / pm.μ_g := div_pos (mul_pos hC hCfpos) hμ
        have harg : pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g =
            (pm.C_gxy * pm.C_fy / pm.μ_g) * (T : ℝ) := by ring
        have hlog : Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g) =
            Real.log (pm.C_gxy * pm.C_fy / pm.μ_g) + Real.log (T : ℝ) := by
          rw [harg, Real.log_mul hA.ne' hT0.ne']
        dsimp only [x]
        rw [hlog, mul_add]
        gcongr
        exact le_max_right _ _
    have hceil : (max 1 (Nat.ceil x) : ℝ) ≤ 1 + max 0 x := by
      rcases le_or_gt x 0 with hx0 | hxpos
      · have hc : Nat.ceil x = 0 := Nat.ceil_eq_zero.mpr hx0
        rw [max_eq_left (by simp [hc])]
        simp [max_eq_left hx0]
      · have hc1 : (Nat.ceil x : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hxpos.le).le
        have hmax : max 0 x = x := max_eq_right hxpos.le
        rw [hmax]
        exact max_le (by linarith) (by linarith)
    have h0_le : 0 ≤ (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) +
        (pm.L_g / pm.μ_g) * Real.log (T : ℝ) := by positivity
    rw [theoremK_def]
    push_cast
    calc max (1 : ℝ) (Nat.ceil x : ℝ) ≤ 1 + max 0 x := hceil
      _ ≤ 1 + ((pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) +
            (pm.L_g / pm.μ_g) * Real.log (T : ℝ)) := by
          gcongr
          exact max_le h0_le hx_le
      _ = 1 + (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) +
            (pm.L_g / pm.μ_g) * Real.log (T : ℝ) := by ring
  have h1 : 1 + (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) ≤
      (1 + (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g))) *
        (Real.log (T : ℝ) + 1) := by
    have hnn : 0 ≤ 1 + (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g)) := by
      positivity
    exact le_mul_of_one_le_right hnn (by linarith)
  have h2 : (pm.L_g / pm.μ_g) * Real.log (T : ℝ) ≤
      (pm.L_g / pm.μ_g) * (Real.log (T : ℝ) + 1) := by
    gcongr
    linarith
  have h3 : (1 + (pm.L_g / pm.μ_g) * max 0 (Real.log (pm.C_gxy * pm.C_fy / pm.μ_g))) *
        (Real.log (T : ℝ) + 1) + (pm.L_g / pm.μ_g) * (Real.log (T : ℝ) + 1) =
      pm.kLogFactor * (Real.log (T : ℝ) + 1) := by
    rw [BilevelParams.kLogFactor_def]
    ring
  linarith

/-- Step-size shift `ω = max 2 (K^9 / α_{max,1}^3)` ensuring `2 ≤ ω` and
`α_0 ≤ α_max(m, K, λ)`. -/
noncomputable def omegaShift (α_max1 : ℝ) (K : ℕ) : ℝ :=
  max 2 ((K : ℝ) ^ 9 / α_max1 ^ 3)

theorem omegaShift_def (α_max1 : ℝ) (K : ℕ) :
    omegaShift α_max1 K = max 2 ((K : ℝ) ^ 9 / α_max1 ^ 3) := by rfl

theorem omegaShift_ge_two (α_max1 : ℝ) (K : ℕ) : 2 ≤ omegaShift α_max1 K :=
  le_max_left _ _

/-- Upper bound `ω^{1/3} ≤ max 2 (1 / α_{max,1}) * K^3` when `0 < α_{max,1}` and `K ≥ 1`. -/
theorem omegaShift_rpow_one_third_le {α_max1 : ℝ} (hα : 0 < α_max1)
    {K : ℕ} (hK : 1 ≤ K) :
    omegaShift α_max1 K ^ (1 / 3 : ℝ) ≤ max 2 (1 / α_max1) * (K : ℝ) ^ 3 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hM2 : (2 : ℝ) ≤ max 2 (1 / α_max1) := le_max_left _ _
  have hMinv : 1 / α_max1 ≤ max 2 (1 / α_max1) := le_max_right _ _
  have hM_nn : 0 ≤ max 2 (1 / α_max1) * (K : ℝ) ^ 3 := by positivity
  have hcube : omegaShift α_max1 K ≤ (max 2 (1 / α_max1) * (K : ℝ) ^ 3) ^ 3 := by
    rw [omegaShift_def]
    refine max_le ?_ ?_
    · have h2 : (2 : ℝ) ≤ 2 ^ 3 := by norm_num
      have hpow : (2 : ℝ) ^ 3 ≤ max 2 (1 / α_max1) ^ 3 := pow_le_pow_left₀ (by positivity) hM2 3
      have hk : (1 : ℝ) ≤ ((K : ℝ) ^ 3) ^ 3 := one_le_pow₀ (one_le_pow₀ hK1)
      calc (2 : ℝ) ≤ max 2 (1 / α_max1) ^ 3 := h2.trans hpow
        _ ≤ max 2 (1 / α_max1) ^ 3 * ((K : ℝ) ^ 3) ^ 3 := le_mul_of_one_le_right (by positivity) hk
        _ = (max 2 (1 / α_max1) * (K : ℝ) ^ 3) ^ 3 := by ring
    · have hrew : (K : ℝ) ^ 9 / α_max1 ^ 3 = (1 / α_max1) ^ 3 * ((K : ℝ) ^ 3) ^ 3 := by ring
      rw [hrew]
      have hpow : (1 / α_max1) ^ 3 ≤ max 2 (1 / α_max1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hMinv 3
      calc (1 / α_max1) ^ 3 * ((K : ℝ) ^ 3) ^ 3
          ≤ max 2 (1 / α_max1) ^ 3 * ((K : ℝ) ^ 3) ^ 3 := by gcongr
        _ = (max 2 (1 / α_max1) * (K : ℝ) ^ 3) ^ 3 := by ring
  have hr := Real.rpow_le_rpow (by linarith [omegaShift_ge_two α_max1 K]) hcube
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [rpow_three_cancel hM_nn] at hr

/-- Upper bound `ω^{2/3} ≤ (max 2 (1 / α_{max,1}))^2 * K^6`. -/
theorem omegaShift_rpow_two_thirds_le {α_max1 : ℝ} (hα : 0 < α_max1)
    {K : ℕ} (hK : 1 ≤ K) :
    omegaShift α_max1 K ^ (2 / 3 : ℝ) ≤ (max 2 (1 / α_max1)) ^ 2 * (K : ℝ) ^ 6 := by
  have hω0 : 0 ≤ omegaShift α_max1 K := by linarith [omegaShift_ge_two α_max1 K]
  have hsplit : omegaShift α_max1 K ^ (2 / 3 : ℝ) = (omegaShift α_max1 K ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hω0]
    norm_num
  have h1 := omegaShift_rpow_one_third_le hα hK
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hω0 _) h1 2
  calc omegaShift α_max1 K ^ (2 / 3 : ℝ) = (omegaShift α_max1 K ^ (1 / 3 : ℝ)) ^ 2 := hsplit
    _ ≤ (max 2 (1 / α_max1) * (K : ℝ) ^ 3) ^ 2 := hsq
    _ = (max 2 (1 / α_max1)) ^ 2 * (K : ℝ) ^ 6 := by ring

/-- Choosing `ω = omegaShift (pm.alphaMax m 1 lam) K` satisfies `α_0 ≤ α_max(m, K, λ)`. -/
theorem alphaSeq_omegaShift_zero_le_alphaMax {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] {lam : ℝ} (hlam : lam < 1) :
    alphaSeq (omegaShift (pm.alphaMax m 1 lam) K) 0 ≤ pm.alphaMax m K lam := by
  set α1 := pm.alphaMax m 1 lam
  have hα1 : 0 < α1 := pm.alphaMax_pos hup hlo hμL hLf hm 1 hlam
  have hLK1 : 0 < pm.L_K_sq 1 := pm.L_K_sq_pos hup hlo hμL hLf 1
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast NeZero.pos K
  have hω : 2 ≤ omegaShift α1 K := omegaShift_ge_two α1 K
  have hω_ge : (K : ℝ) ^ 9 / α1 ^ 3 ≤ omegaShift α1 K := le_max_right _ _
  have hpow_ge : ((K : ℝ) ^ 3 / α1) ^ 3 ≤ omegaShift α1 K := by
    calc ((K : ℝ) ^ 3 / α1) ^ 3 = (K : ℝ) ^ 9 / α1 ^ 3 := by ring
      _ ≤ omegaShift α1 K := hω_ge
  have hr := Real.rpow_le_rpow (by positivity) hpow_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [rpow_three_cancel (by positivity)] at hr
  have hinv_eq : 1 / alphaSeq (omegaShift α1 K) 0 = omegaShift α1 K ^ (1 / 3 : ℝ) := by
    rw [one_div_alphaSeq_eq hω (by omega)]
    simp
  have hα0_pos : 0 < alphaSeq (omegaShift α1 K) 0 := alphaSeq_pos hω (by omega)
  have hdiv : alphaSeq (omegaShift α1 K) 0 ≤ α1 / (K : ℝ) ^ 3 := by
    have h1 : 1 / ((K : ℝ) ^ 3 / α1) = α1 / (K : ℝ) ^ 3 := by
      field_simp [hα1.ne', hK_pos.ne']
    rw [← h1]
    have h2 : alphaSeq (omegaShift α1 K) 0 = 1 / (1 / alphaSeq (omegaShift α1 K) 0) := by
      field_simp [hα0_pos.ne']
    rw [h2, hinv_eq]
    exact one_div_le_one_div_of_le (by positivity) hr
  exact hdiv.trans (pm.alphaMax_one_div_cube_le hlo.μ_g_pos hμL hlo.C_gxy_pos hLf hLK1 hm K hlam)

/-- Choosing `ω = omegaShift (pm.alphaMax m 1 lam) K` satisfies `β_0 ≤ 1 / (μ_g + L_g)`. -/
theorem beta_omegaShift_zero_le {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] {lam : ℝ} (hlam : lam < 1) :
    let ω_shift := omegaShift (pm.alphaMax m 1 lam) K
    (pm.theoremSchedule m K ω_shift).β 0 ≤ 1 / (pm.μ_g + pm.L_g) := by
  dsimp only
  have hcB_pos : 0 < pm.cBeta m := pm.cBeta_pos hlo hμL hLf hm
  have hL : 0 < pm.L_g := lt_trans hlo.μ_g_pos hμL
  have hμL_sum : 0 < pm.μ_g + pm.L_g := add_pos hlo.μ_g_pos hL
  have hα0 := alphaSeq_omegaShift_zero_le_alphaMax hup hlo hμL hLf hm K hlam
  have h14 := alphaMax_le_b14 pm m K lam
  rw [BilevelParams.theoremSchedule_β]
  calc pm.cBeta m * alphaSeq (omegaShift (pm.alphaMax m 1 lam) K) 0
      ≤ pm.cBeta m * pm.alphaMax m K lam := mul_le_mul_of_nonneg_left hα0 hcB_pos.le
    _ ≤ pm.cBeta m * (1 / (pm.cBeta m * (pm.μ_g + pm.L_g))) :=
        mul_le_mul_of_nonneg_left h14 hcB_pos.le
    _ = 1 / (pm.μ_g + pm.L_g) := by field_simp [hcB_pos.ne', hμL_sum.ne']

/-- Subadditivity of `x ↦ x^(1/3)` on nonnegative reals: `(a + b)^{1/3} ≤ a^{1/3} + b^{1/3}`. -/
theorem rpow_one_third_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ) := by
  have ha13 : 0 ≤ a ^ (1 / 3 : ℝ) := Real.rpow_nonneg ha _
  have hb13 : 0 ≤ b ^ (1 / 3 : ℝ) := Real.rpow_nonneg hb _
  have hcube : a + b ≤ (a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ)) ^ 3 := by
    have hexp : (a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ)) ^ 3 =
        (a ^ (1 / 3 : ℝ)) ^ 3 + 3 * (a ^ (1 / 3 : ℝ)) ^ 2 * b ^ (1 / 3 : ℝ) +
          3 * a ^ (1 / 3 : ℝ) * (b ^ (1 / 3 : ℝ)) ^ 2 + (b ^ (1 / 3 : ℝ)) ^ 3 := by ring
    rw [hexp, rpow_one_third_cube ha, rpow_one_third_cube hb]
    have hrem : 0 ≤ 3 * (a ^ (1 / 3 : ℝ)) ^ 2 * b ^ (1 / 3 : ℝ) +
        3 * a ^ (1 / 3 : ℝ) * (b ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    linarith
  have hr := Real.rpow_le_rpow (add_nonneg ha hb) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [rpow_three_cancel (add_nonneg ha13 hb13)] at hr

/-- Power-3 logarithmic absorption bound `(log x + 1)^3 ≤ 729 * x^(1/3)` for `1 ≤ x`. -/
theorem log_add_one_pow_three_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x + 1) ^ 3 ≤ 729 * x ^ (1 / 3 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog0 : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
  have h1 := log_add_one_le_inv_mul_rpow hx0 (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num)
  have h9 : (1 / 9 : ℝ)⁻¹ = 9 := by norm_num
  rw [h9] at h1
  have hpow := pow_le_pow_left₀ hlog0 h1 3
  have hxr : (x ^ (1 / 9 : ℝ)) ^ 3 = x ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  calc (Real.log x + 1) ^ 3 ≤ (9 * x ^ (1 / 9 : ℝ)) ^ 3 := hpow
    _ = 729 * (x ^ (1 / 9 : ℝ)) ^ 3 := by ring
    _ = 729 * x ^ (1 / 3 : ℝ) := by rw [hxr]

/-- Explicit `T^{-2/3}` rate bound for `1 / (α_T * T)` under `K = theoremK pm T` and
`ω = omegaShift α_max1 K`. -/
theorem one_div_alphaSeq_T_mul_T_le (pm : BilevelParams) {α_max1 : ℝ} (hα : 0 < α_max1)
    (hμ : 0 < pm.μ_g) (hL : 0 ≤ pm.L_g) (hC : 0 < pm.C_gxy) (hCf : 0 ≤ pm.C_fy)
    {T : ℕ} (hT : 1 ≤ T) :
    let K := theoremK pm T
    let ω_shift := omegaShift α_max1 K
    1 / (alphaSeq ω_shift T * (T : ℝ)) ≤
      (729 * max 2 (1 / α_max1) * pm.kLogFactor ^ 3 + 1) / (T : ℝ) ^ (2 / 3 : ℝ) := by
  dsimp only
  set K := theoremK pm T
  set ω_shift := omegaShift α_max1 K
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hω : 2 ≤ ω_shift := omegaShift_ge_two α_max1 K
  have hαT : 0 < alphaSeq ω_shift T := alphaSeq_pos hω (by omega)
  have hM0 : 0 ≤ max 2 (1 / α_max1) := by positivity
  have hcK0 : 0 ≤ pm.kLogFactor := (pm.kLogFactor_pos hμ hL).le
  have hK_le : (K : ℝ) ≤ pm.kLogFactor * (Real.log (T : ℝ) + 1) :=
    theoremK_le pm hμ hL hC hCf hT
  have hlog0 : 0 ≤ Real.log (T : ℝ) + 1 := by linarith [Real.log_nonneg hT1]
  have hω13 : ω_shift ^ (1 / 3 : ℝ) ≤
      729 * max 2 (1 / α_max1) * pm.kLogFactor ^ 3 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    calc ω_shift ^ (1 / 3 : ℝ) ≤ max 2 (1 / α_max1) * (K : ℝ) ^ 3 :=
          omegaShift_rpow_one_third_le hα (theoremK_ge_one pm T)
      _ ≤ max 2 (1 / α_max1) * (pm.kLogFactor * (Real.log (T : ℝ) + 1)) ^ 3 := by
          gcongr
      _ = max 2 (1 / α_max1) * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3 := by ring
      _ ≤ max 2 (1 / α_max1) * pm.kLogFactor ^ 3 * (729 * (T : ℝ) ^ (1 / 3 : ℝ)) := by
          gcongr
          exact log_add_one_pow_three_le hT1
      _ = 729 * max 2 (1 / α_max1) * pm.kLogFactor ^ 3 * (T : ℝ) ^ (1 / 3 : ℝ) := by ring
  have hinv_eq : 1 / alphaSeq ω_shift T = (ω_shift + (T : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [one_div_alphaSeq_eq hω (by omega), Int.cast_natCast]
  have hsplit : 1 / (alphaSeq ω_shift T * (T : ℝ)) = (1 / alphaSeq ω_shift T) / (T : ℝ) := by
    field_simp [hαT.ne', hT0.ne']
  have hT_fac : (T : ℝ) ^ (1 / 3 : ℝ) / (T : ℝ) = 1 / (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hmul : (T : ℝ) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ) = (T : ℝ) := by
      rw [← Real.rpow_add hT0]
      norm_num
    have hT23 : 0 < (T : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hT0 _
    field_simp [hT0.ne', hT23.ne']
    linarith
  calc 1 / (alphaSeq ω_shift T * (T : ℝ))
      = (ω_shift + (T : ℝ)) ^ (1 / 3 : ℝ) / (T : ℝ) := by rw [hsplit, hinv_eq]
    _ ≤ (ω_shift ^ (1 / 3 : ℝ) + (T : ℝ) ^ (1 / 3 : ℝ)) / (T : ℝ) := by
        gcongr
        exact rpow_one_third_add_le (by linarith) hT0.le
    _ ≤ ((729 * max 2 (1 / α_max1) * pm.kLogFactor ^ 3 + 1) * (T : ℝ) ^ (1 / 3 : ℝ)) /
          (T : ℝ) := by
        gcongr
        linarith
    _ = (729 * max 2 (1 / α_max1) * pm.kLogFactor ^ 3 + 1) *
          ((T : ℝ) ^ (1 / 3 : ℝ) / (T : ℝ)) := by ring
    _ = (729 * max 2 (1 / α_max1) * pm.kLogFactor ^ 3 + 1) / (T : ℝ) ^ (2 / 3 : ℝ) := by
        rw [hT_fac]
        ring

/-- Explicit `(log T + 1)^3 / T^{2/3}` rate bound for `1 / (α_{-1} α_T T)`. -/
theorem one_div_alphaSeq_neg_one_alphaSeq_T_mul_T_le (pm : BilevelParams)
    {α_max1 : ℝ} (hα : 0 < α_max1) (hμ : 0 < pm.μ_g) (hL : 0 ≤ pm.L_g)
    (hC : 0 < pm.C_gxy) (hCf : 0 ≤ pm.C_fy) {T : ℕ} (hT : 1 ≤ T) :
    let K := theoremK pm T
    let ω_shift := omegaShift α_max1 K
    1 / (alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)) ≤
      max 2 (1 / α_max1) * pm.kLogFactor ^ 3 *
        (729 * max 2 (1 / α_max1) * pm.kLogFactor ^ 3 + 1) *
        (Real.log (T : ℝ) + 1) ^ 3 / (T : ℝ) ^ (2 / 3 : ℝ) := by
  dsimp only
  set K := theoremK pm T
  set ω_shift := omegaShift α_max1 K
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hω : 2 ≤ ω_shift := omegaShift_ge_two α_max1 K
  have hαp : 0 < alphaSeq ω_shift (-1) := alphaSeq_pos hω (by omega)
  have hαT : 0 < alphaSeq ω_shift T := alphaSeq_pos hω (by omega)
  have hcK0 : 0 ≤ pm.kLogFactor := (pm.kLogFactor_pos hμ hL).le
  have hlog0 : 0 ≤ Real.log (T : ℝ) + 1 := by linarith [Real.log_nonneg hT1]
  have hK_le : (K : ℝ) ≤ pm.kLogFactor * (Real.log (T : ℝ) + 1) :=
    theoremK_le pm hμ hL hC hCf hT
  have hprev_le : 1 / alphaSeq ω_shift (-1) ≤
      max 2 (1 / α_max1) * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3 := by
    rw [one_div_alphaSeq_eq hω (by omega)]
    have hle1 : (ω_shift + ((-1 : ℤ) : ℝ)) ^ (1 / 3 : ℝ) ≤ ω_shift ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    calc (ω_shift + ((-1 : ℤ) : ℝ)) ^ (1 / 3 : ℝ)
        ≤ ω_shift ^ (1 / 3 : ℝ) := hle1
      _ ≤ max 2 (1 / α_max1) * (K : ℝ) ^ 3 :=
          omegaShift_rpow_one_third_le hα (theoremK_ge_one pm T)
      _ ≤ max 2 (1 / α_max1) * (pm.kLogFactor * (Real.log (T : ℝ) + 1)) ^ 3 := by gcongr
      _ = max 2 (1 / α_max1) * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3 := by ring
  have hT_le := one_div_alphaSeq_T_mul_T_le pm hα hμ hL hC hCf hT
  dsimp only at hT_le
  have hprod : 1 / (alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)) =
      (1 / alphaSeq ω_shift (-1)) * (1 / (alphaSeq ω_shift T * (T : ℝ))) := by
    field_simp [hαp.ne', hαT.ne', hT0.ne']
  rw [hprod]
  calc (1 / alphaSeq ω_shift (-1)) * (1 / (alphaSeq ω_shift T * (T : ℝ)))
      ≤ (max 2 (1 / α_max1) * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3) *
          ((729 * max 2 (1 / α_max1) * pm.kLogFactor ^ 3 + 1) / (T : ℝ) ^ (2 / 3 : ℝ)) := by
        exact mul_le_mul hprev_le hT_le (by positivity) (by positivity)
    _ = _ := by ring

end ScheduleChoice

end Papers.arxiv_2212_02376
