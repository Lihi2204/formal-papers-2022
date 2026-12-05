module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.BernoulliWeakDependence
public import Papers.arxiv_2210_00088.LearningRiskBounds
public import Papers.arxiv_2210_00088.TwoPointClipRamp

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Refutations of Irreparably False Claims in Section 3.2 (Proposition 2)

Public, `sorry`-free disproofs under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of both parts of Proposition 2 (`\label{prop2}`, `L519--552`) of Diop and Kengne,
"Statistical learning for $\psi$-weakly dependent processes" (`arXiv:2210.00088`, CC BY 4.0),
retaining all Section 1--3.2 standing assumptions (`(A1)`--`(A4)`), the covering-number bound
(`\label{eq_cov_nb}`, `L1062`), and the sample-size condition (`\label{prop_cond_n}`, `L525`):

- `prop2_part_i_false`: Proposition 2(i) (`\label{bound_R_hat_R}`, `L531--539`) fails for every
  empirical risk minimizer $\widehat{h}_n$ on `dyadicWindowProcessEuc n (1 / 8) 1` with `n = 2^99`.
- `prop2_part_ii_false`: Proposition 2(ii) (`\label{bound_R_R}`, `L543--550`) fails for every
  empirical risk minimizer $\widehat{h}_n$ and target hypothesis $h_{\mathcal{H}}$ on the same
  model.

## Source correspondence

Corresponds to `Stat_learn_weak_dep_v28_bis.tex`:
- Section 3.2 (`\label{prop2}` `L519--552`, `\label{eq_cov_nb}` `L1062`,
  `\label{eq2_proof_prop2}` `L1089`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace Papers.arxiv_2210_00088

section Prop2Helpers

private def prop2H (n : ℕ) (δ : ℝ) : Set (↥unitIntervalEuc →ᵇ ℝ) :=
  {clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n), constEucBCF (1 / 2)}

private lemma prop2_mem_Icc (n : ℕ) {δ : ℝ} :
    ∀ h ∈ prop2H n δ, ∀ x : ↥unitIntervalEuc, h x ∈ Set.Icc (0 : ℝ) 1 := by
  rintro h (rfl | hh) x
  · rw [clipRampEucBCF_apply]
    exact clipRamp_mem_Icc _ (x.1 0)
  · rw [Set.mem_singleton_iff] at hh; subst hh
    rw [constEucBCF_apply]
    norm_num

private lemma prop2_H_nontrivial (n : ℕ) (δ : ℝ) : (prop2H n δ).Nontrivial := by
  let h₁ := clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n)
  let h₂ := constEucBCF (1 / 2)
  refine ⟨h₁, Or.inl rfl, h₂, Or.inr rfl, fun heq ↦ ?_⟩
  let x₀ : ↥unitIntervalEuc := ⟨0, mem_unitIntervalEuc_iff.mpr ⟨le_rfl, zero_le_one⟩⟩
  have h0 := congrArg (fun f : ↥unitIntervalEuc →ᵇ ℝ ↦ f x₀) heq
  simp only [h₁, h₂, x₀, clipRampEucBCF_apply, constEucBCF_apply, PiLp.zero_apply,
    clipRamp_zero] at h0
  norm_num at h0

private lemma prop2_cov_bound (n : ℕ) (δ : ℝ) :
    ∀ ε > 0, ((Metric.coveringNumber (ε / (4 * 1)).toNNReal (prop2H n δ)).toNat : ℝ) ≤
      Real.exp (1 * (ε / (4 * 1)) ^ (-(2 * (1 : ℝ) / (1 / 2)))) := by
  intro ε hε
  let h₁ := clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n)
  let h₂ := constEucBCF (1 / 2)
  have hHY := prop2_mem_Icc n (δ := δ)
  have hexp_eq : (-(2 * (1 : ℝ) / (1 / 2))) = (-4 : ℝ) := by norm_num
  rw [hexp_eq, one_mul]
  by_cases h4 : 4 ≤ ε
  · have hr1 : (1 : ℝ≥0) ≤ (ε / (4 * 1)).toNNReal := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
      linarith
    have hcov1 : Metric.coveringNumber (ε / (4 * 1)).toNNReal (prop2H n δ) = 1 :=
      coveringNumber_twoPoint_eq_one h₁ h₂ hHY hr1
    rw [hcov1]
    simp only [ENat.toNat_one, Nat.cast_one]
    exact Real.one_le_exp (Real.rpow_nonneg (by positivity) _)
  · have hlt : ε / (4 * 1) < 1 := by linarith
    have hpos : 0 < ε / (4 * 1) := by positivity
    have hpow4 : (ε / (4 * 1)) ^ (4 : ℕ) ≤ 1 := pow_le_one₀ hpos.le hlt.le
    have hpow4_pos : 0 < (ε / (4 * 1)) ^ (4 : ℕ) := pow_pos hpos 4
    have hinv : (1 : ℝ) ≤ (ε / (4 * 1)) ^ (-4 : ℝ) := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
        Real.rpow_natCast]
      exact one_le_inv₀ hpow4_pos |>.mpr hpow4
    have hcov_le : ((Metric.coveringNumber (ε / (4 * 1)).toNNReal (prop2H n δ)).toNat : ℝ) ≤ 2 :=
      by exact_mod_cast ENat.toNat_le_of_le_natCast (coveringNumber_twoPoint_le_two _ h₁ h₂)
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact hcov_le.trans (hexp2.trans (Real.exp_le_exp.mpr hinv))

private lemma unique_pos_root_deg6 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃! ε : ℝ, 0 < ε ∧ ε ^ (6 : ℝ) - a * ε ^ (4 : ℝ) - b = 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ^ (6 : ℝ) - a * ε ^ (4 : ℝ) - b = 0 →
        ε ≤ max ((2 * a) ^ (1 / 2 : ℝ)) ((2 * b) ^ (1 / 6 : ℝ)) := by
  let P : ℝ → ℝ := fun t ↦ t ^ 6 - a * t ^ 4 - b
  have hP_cont : Continuous P :=
    ((continuous_pow 6).sub (continuous_const.mul (continuous_pow 4))).sub continuous_const
  let T : ℝ := a + b + 1
  have hT_ge1 : 1 ≤ T := by dsimp [T]; linarith
  have hT0 : 0 ≤ T := by linarith
  have hP0 : P 0 < 0 := by dsimp [P]; linarith
  have hPT : 0 < P T := by
    have hT2 : a + b < T ^ 2 := by
      dsimp [T]
      nlinarith [sq_nonneg (a + b)]
    have hT4 : 1 ≤ T ^ 4 := one_le_pow₀ hT_ge1
    dsimp [P]
    calc 0 < 1 * (T ^ 2 - a) - b := by linarith
      _ ≤ T ^ 4 * (T ^ 2 - a) - b := by
          gcongr
          linarith
      _ = T ^ 6 - a * T ^ 4 - b := by ring
  obtain ⟨ε₀, hε₀_mem, hε₀_eq⟩ := intermediate_value_Icc hT0 hP_cont.continuousOn
    ⟨hP0.le, hPT.le⟩
  have hε₀_pos : 0 < ε₀ := by
    refine lt_of_le_of_ne hε₀_mem.1 fun heq ↦ ?_
    rw [← heq] at hε₀_eq
    linarith [hP0]
  have heq_nat : ∀ {t : ℝ}, 0 < t →
      (t ^ (6 : ℝ) - a * t ^ (4 : ℝ) - b = 0 ↔ P t = 0) := fun ht ↦ by
    dsimp [P]
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have huniq : ∀ x y : ℝ, 0 < x → 0 < y → P x = 0 → P y = 0 → x = y := by
    intro x y hx hy hPx hPy
    by_contra hne
    wlog hxy : x < y generalizing x y
    · exact this y x hy hx hPy hPx (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hxy) (Ne.symm hne))
    have hx4 : 0 < x ^ 4 := pow_pos hx 4
    have hx_gt : a < x ^ 2 := by
      have h6 : x ^ 4 * (x ^ 2 - a) = b := by dsimp [P] at hPx; linarith
      have hpos : 0 < x ^ 2 - a := pos_of_mul_pos_right (h6.symm ▸ hb) hx4.le
      linarith
    have hx4y4 : x ^ 4 < y ^ 4 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
    have hxy2 : x ^ 2 - a < y ^ 2 - a := by nlinarith
    have hmul : x ^ 4 * (x ^ 2 - a) < y ^ 4 * (y ^ 2 - a) :=
      mul_lt_mul' hx4y4.le hxy2 (by linarith) (pow_pos hy 4) |> lt_of_le_of_lt' (by
        have : x ^ 4 * (x ^ 2 - a) < y ^ 4 * (x ^ 2 - a) :=
          mul_lt_mul_of_pos_right hx4y4 (by linarith)
        have : y ^ 4 * (x ^ 2 - a) ≤ y ^ 4 * (y ^ 2 - a) :=
          mul_le_mul_of_nonneg_left hxy2.le (pow_pos hy 4).le
        linarith)
    dsimp [P] at hPx hPy
    linarith
  refine ⟨⟨ε₀, ⟨hε₀_pos, (heq_nat hε₀_pos).mpr hε₀_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦
    huniq y ε₀ hy_pos hε₀_pos ((heq_nat hy_pos).mp hy_eq) hε₀_eq⟩, ?_⟩
  intro ε hε_pos hε_eq
  have hPε : P ε = 0 := (heq_nat hε_pos).mp hε_eq
  by_contra hgt
  push Not at hgt
  have hU : (2 * a) ^ (1 / 2 : ℝ) < ε := (max_lt_iff.mp hgt).1
  have hV : (2 * b) ^ (1 / 6 : ℝ) < ε := (max_lt_iff.mp hgt).2
  have hU2 : 2 * a < ε ^ 2 := by
    have h1 : ((2 * a) ^ (1 / 2 : ℝ)) ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ hU (Real.rpow_nonneg (by linarith) _) (by norm_num : 2 ≠ 0)
    rwa [← Real.rpow_natCast ((2 * a) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
  have hV6 : 2 * b < ε ^ 6 := by
    have h1 : ((2 * b) ^ (1 / 6 : ℝ)) ^ 6 < ε ^ 6 :=
      pow_lt_pow_left₀ hV (Real.rpow_nonneg (by linarith) _) (by norm_num : 6 ≠ 0)
    rwa [← Real.rpow_natCast ((2 * b) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul (by linarith),
      show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
  have hterm1 : 2 * (a * ε ^ 4) < ε ^ 6 := by
    calc 2 * (a * ε ^ 4) = (2 * a) * ε ^ 4 := by ring
      _ < ε ^ 2 * ε ^ 4 := mul_lt_mul_of_pos_right hU2 (pow_pos hε_pos 4)
      _ = ε ^ 6 := by ring
  have hsum : 2 * (a * ε ^ 4 + b) < 2 * ε ^ 6 := by
    calc 2 * (a * ε ^ 4 + b) = 2 * (a * ε ^ 4) + 2 * b := by ring
      _ < ε ^ 6 + ε ^ 6 := add_lt_add hterm1 hV6
      _ = 2 * ε ^ 6 := by ring
  dsimp [P] at hPε
  have heq6 : a * ε ^ 4 + b = ε ^ 6 := by
    calc a * ε ^ 4 + b = ε ^ 6 - (ε ^ 6 - a * ε ^ 4 - b) := by ring
      _ = ε ^ 6 - 0 := by rw [hPε]
      _ = ε ^ 6 := sub_zero _
  rw [heq6] at hsum
  exact lt_irrefl _ hsum

end Prop2Helpers

section Prop2Refutations

/-- Refutation of Proposition 2(i) (`\label{prop2}`, `L519--539`):
under `(A1)`--`(A4)`, the covering bound `\label{eq_cov_nb}`, and the sample-size condition
`\label{prop_cond_n}`, the high-probability empirical-deviation bound fails for every empirical
risk minimizer $\widehat{h}_n$ on `dyadicWindowProcessEuc (2^99) (1/8) 1`. -/
theorem prop2_part_i_false :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (KH Kl M L₁ L₂ μ C₀ s η : ℝ) (n : ℕ)
      (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H KH ∧ AssumptionA2 𝒳 𝒴 H ℓ Kl M ∧
      AssumptionA3 Z P PsiChoice.kappa εwd L₁ L₂ μ ∧ AssumptionA4 1 𝒳 H s ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧ (∀ m, IsEmpiricalTarget Z ℓ m H hX (hHat m)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧ lossSupBound 𝒳 𝒴 H ℓ = M ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) ∧
      0 < C₀ ∧
      (∀ ε > 0, ((Metric.coveringNumber (ε / (4 * lossSupLip 𝒳 𝒴 H ℓ)).toNNReal H).toNat : ℝ) ≤
        Real.exp (C₀ * (ε / (4 * lossSupLip 𝒳 𝒴 H ℓ)) ^ (-(2 * (1 : ℝ) / s)))) ∧
      η ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ n ∧
      let L := lossSupLip 𝒳 𝒴 H ℓ
      let C₁ : ℝ := 4 * M ^ 2 * PsiChoice.kappa.Psi 1 1 * L₁
      let C₂ : ℝ := 2 * M * L₂ * max (2 ^ (3 + μ) / PsiChoice.kappa.Psi 1 1) 1
      let C₄ : ℝ := 4 * C₁ + 8 * C₂ ^ (1 / (μ + 2)) * M ^ ((2 * μ + 3) / (μ + 2))
      let Cn1 : ℝ := (n : ℝ) ^ 2 /
        (4 * C₁ * (n : ℝ) + 8 * C₂ ^ (1 / (μ + 2)) * ((n : ℝ) * M) ^ ((2 * μ + 3) / (μ + 2)))
      max (((2 * C₄ / √(2 * M)) * Real.log (1 / η)) ^ (μ + 2))
          ((2 * C₀ * C₄) ^ (μ + 2) * (4 * L) ^ (2 * (μ + 2) * (1 : ℝ) / s) /
            (2 * M) ^ ((μ + 2) * (2 * s + 2 * (1 : ℝ)) / s)) ≤ (n : ℝ) ∧
      (∃! ε₁ : ℝ, 0 < ε₁ ∧
        ε₁ ^ (2 + 2 * (1 : ℝ) / s) - (Real.log (1 / η) / Cn1) * ε₁ ^ (2 * (1 : ℝ) / s) -
          C₀ * (4 * L) ^ (2 * (1 : ℝ) / s) / Cn1 = 0) ∧
      ∀ ε₁ : ℝ, 0 < ε₁ →
        ε₁ ^ (2 + 2 * (1 : ℝ) / s) - (Real.log (1 / η) / Cn1) * ε₁ ^ (2 * (1 : ℝ) / s) -
          C₀ * (4 * L) ^ (2 * (1 : ℝ) / s) / Cn1 = 0 →
        ε₁ ≤ max ((2 * Real.log (1 / η) / Cn1) ^ (1 / 2 : ℝ))
              ((2 * C₀ * (4 * L) ^ (2 * (1 : ℝ) / s) / Cn1) ^ (s / (2 * s + 2 * (1 : ℝ)))) ∧
        ∀ hHat' : (ℤ → Bool) → ↥𝒳 →ᵇ ℝ, IsEmpiricalTarget Z ℓ n H hX hHat' →
          P.real {ω | populationRisk Z P ℓ (hHat' ω) hX -
            empiricalRisk Z ℓ n (hHat' ω) hX ω ≤ ε₁} < 1 - η := by
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = 2 ^ 99 := ⟨2 ^ 99, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hn_real : (n : ℝ) = (2 : ℝ) ^ (99 : ℕ) := by rw [hn_eq]; norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℝ≥0 := ⟨(10 * (n : ℝ))⁻¹, by positivity⟩
  have hp : p ≤ 1 := by
    change (10 * (n : ℝ))⁻¹ ≤ 1
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact inv_le_one_of_one_le₀ (by linarith)
  let P := twoSidedBernoulliMeasure p hp
  let δ : ℝ := 1 / 8
  have hδ : 0 < δ := by norm_num [δ]
  let Z := dyadicWindowProcessEuc n δ 1
  have hX : ∀ t ω, (Z t ω).1 ∈ unitIntervalEuc := fun t ω ↦ by
    rw [mem_unitIntervalEuc_iff, dyadicWindowProcessEuc_apply_fst_zero]
    exact ⟨dyadicWindowSum_nonneg n hδ.le ω t,
      (dyadicWindowSum_le n hδ.le ω t).trans (by norm_num [δ])⟩
  let h₁ := clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n)
  let h₂ := constEucBCF (1 / 2)
  let H := prop2H n δ
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
  have hHY := prop2_mem_Icc n (δ := δ)
  have hτ : 0 < δ * (2 : ℝ)⁻¹ ^ n := by positivity
  have hτ1 : δ * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
    have hm1 : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn1
    nlinarith
  have hA1 : AssumptionA1 unitIntervalEuc (Set.Icc 0 1) H (1 / (δ * (2 : ℝ)⁻¹ ^ n)) :=
    assumptionA1_twoPointEuc hτ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have hA2 : AssumptionA2 unitIntervalEuc (Set.Icc 0 1) H ℓ 1 1 :=
    assumptionA2_abs_twoPoint H hHY
  have hA3 : AssumptionA3 Z P PsiChoice.kappa
      (fun r ↦ if r < n then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0) (4 * δ ^ 2) 2 1 :=
    assumptionA3_dyadicWindowProcessEuc p hp n hδ.le 1
  have hA4 : AssumptionA4 1 unitIntervalEuc H (1 / 2) := assumptionA4_twoPointEuc hτ (1 / 2)
  let x₀ : ↥unitIntervalEuc := ⟨0, mem_unitIntervalEuc_iff.mpr ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : ↥unitIntervalEuc := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
    mem_unitIntervalEuc_iff.mpr ⟨zero_le_one, le_rfl⟩⟩
  have hx₀ : h₁ x₀ = 0 := by simp [h₁, x₀, clipRampEucBCF_apply]
  have hx₁ : h₁ x₁ = 1 := by
    rw [show h₁ = clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n) from rfl, clipRampEucBCF_apply]
    simp only [x₁]
    exact clipRamp_eq_one_of_le hτ hτ1
  have h₂_eq : h₂ = BoundedContinuousFunction.const ↥unitIntervalEuc (1 / 2) := by
    ext x; rw [show h₂ = constEucBCF (1 / 2) from rfl, constEucBCF_apply,
      BoundedContinuousFunction.const_apply]
  have hL : lossSupLip unitIntervalEuc (Set.Icc 0 1) H ℓ = 1 := by
    rw [show H = {h₁, BoundedContinuousFunction.const ↥unitIntervalEuc (1 / 2)} by
      dsimp only [H, prop2H]
      exact congrArg (fun f ↦ ({h₁, f} : Set (↥unitIntervalEuc →ᵇ ℝ))) h₂_eq]
    exact lossSupLip_twoPoint_generic h₁ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      (fun x ↦ by rw [show h₁ = clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n) from rfl,
        clipRampEucBCF_apply]; exact clipRamp_mem_Icc _ (x.1 0))
      ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩
  have hM : lossSupBound unitIntervalEuc (Set.Icc 0 1) H ℓ = 1 :=
    lossSupBound_twoPoint h₁ h₂ hHY ⟨x₀, hx₀⟩
  have hCovFin : ∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤ := fun r _ ↦
    ne_top_of_le_ne_top (by norm_num) (coveringNumber_twoPoint_le_two r h₁ h₂)
  let hH : ↥unitIntervalEuc →ᵇ ℝ :=
    if populationRisk Z P ℓ h₁ hX ≤ populationRisk Z P ℓ h₂ hX then h₁ else h₂
  have hTarget : IsTargetHypothesis Z P ℓ H hX hH := by
    rw [isTargetHypothesis_iff]
    refine ⟨by dsimp [hH]; split_ifs <;> simp [H, prop2H, h₁, h₂], ?_⟩
    rintro h (rfl | hh)
    · dsimp [hH]; split_ifs with hle <;> [exact le_rfl; exact le_of_not_ge hle]
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp [hH]; split_ifs with hle <;> [exact hle; exact le_rfl]
  let hHat : ℕ → (ℤ → Bool) → ↥unitIntervalEuc →ᵇ ℝ := fun k ω ↦
    if empiricalRisk Z ℓ k h₁ hX ω ≤ empiricalRisk Z ℓ k h₂ hX ω then h₁ else h₂
  have hEmp : ∀ k, IsEmpiricalTarget Z ℓ k H hX (hHat k) := fun k ↦ by
    rw [isEmpiricalTarget_iff]
    intro ω
    refine ⟨by dsimp [hHat]; split_ifs <;> simp [H, prop2H, h₁, h₂], ?_⟩
    rintro h (rfl | hh)
    · dsimp [hHat]; split_ifs with hle <;> [exact le_rfl; exact le_of_not_ge hle]
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp [hHat]; split_ifs with hle <;> [exact hle; exact le_rfl]
  let η : ℝ := (100 * (n : ℝ))⁻¹
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp [η]
    exact inv_lt_one_of_one_lt₀ (by rw [hn_real]; norm_num)
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη_mem.1).mpr hη_mem.2)
  have hlog_le : Real.log (1 / η) ≤ 106 := by
    have hinv_eq : 1 / η = 100 * (n : ℝ) := by dsimp [η]; rw [one_div, inv_inv]
    have hle_pow : 100 * (n : ℝ) ≤ (2 : ℝ) ^ (106 : ℕ) := by rw [hn_real]; norm_num
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    calc Real.log (1 / η) = Real.log (100 * (n : ℝ)) := by rw [hinv_eq]
      _ ≤ Real.log ((2 : ℝ) ^ (106 : ℕ)) := Real.log_le_log (by positivity) hle_pow
      _ = (106 : ℝ) * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 106 := by linarith
  let C₁ : ℝ := 4 * 1 ^ 2 * PsiChoice.kappa.Psi 1 1 * (4 * δ ^ 2)
  let C₂ : ℝ := 2 * 1 * 2 * max ((2 : ℝ) ^ ((3 : ℝ) + 1) / PsiChoice.kappa.Psi 1 1) 1
  let C₄ : ℝ := 4 * C₁ + 8 * C₂ ^ (1 / ((1 : ℝ) + 2)) * 1 ^ ((2 * (1 : ℝ) + 3) / (1 + 2))
  let Cn1 : ℝ := (n : ℝ) ^ 2 /
    (4 * C₁ * (n : ℝ) +
      8 * C₂ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * 1) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)))
  have hC₁_eq : C₁ = 1 / 4 := by simp [C₁, PsiChoice.Psi_kappa, δ]; norm_num
  have hC₂_eq : C₂ = 64 := by
    dsimp [C₂]; simp only [PsiChoice.Psi_kappa, Nat.cast_one, mul_one, div_one]
    rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hC₂_pow : C₂ ^ (1 / ((1 : ℝ) + 2)) = 4 := by
    rw [hC₂_eq, show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 3,
      ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / (1 + 2)) = 1 by norm_num,
      Real.rpow_one]
  have hC₄_eq : C₄ = 33 := by
    dsimp [C₄]; rw [hC₁_eq, hC₂_pow, Real.one_rpow]; norm_num
  have hcond : max (((2 * C₄ / √(2 * 1)) * Real.log (1 / η)) ^ ((1 : ℝ) + 2))
      ((2 * 1 * C₄) ^ ((1 : ℝ) + 2) * (4 * 1) ^ (2 * ((1 : ℝ) + 2) * 1 / (1 / 2)) /
        (2 * 1) ^ (((1 : ℝ) + 2) * (2 * (1 / 2) + 2 * 1) / (1 / 2))) ≤ (n : ℝ) := by
    refine max_le ?_ ?_
    · have hsqrt2 : (1 : ℝ) ≤ √(2 * 1) := by
        rw [Real.le_sqrt' (by norm_num)]; norm_num
      have hbase_le : (2 * C₄ / √(2 * 1)) * Real.log (1 / η) ≤ 2 ^ 13 := by
        have hquot : 2 * C₄ / √(2 * 1) ≤ 66 := by
          rw [hC₄_eq]
          exact (div_le_self (by norm_num) hsqrt2).trans (by norm_num)
        nlinarith [mul_le_mul hquot hlog_le hlog_pos.le (by norm_num)]
      have hbase_nn : 0 ≤ (2 * C₄ / √(2 * 1)) * Real.log (1 / η) := by
        rw [hC₄_eq]
        exact mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlog_pos.le
      rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc ((2 * C₄ / √(2 * 1)) * Real.log (1 / η)) ^ 3
          ≤ ((2 : ℝ) ^ 13) ^ 3 := pow_le_pow_left₀ hbase_nn hbase_le 3
        _ ≤ (n : ℝ) := by rw [hn_real]; norm_num
    · rw [hC₄_eq, show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show 2 * ((3 : ℕ) : ℝ) * 1 / (1 / 2) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show ((3 : ℕ) : ℝ) * (2 * (1 / 2) + 2 * 1) / (1 / 2) = ((18 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, hn_real]
      norm_num
  have hn_pow53 : ((n : ℝ) * 1) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)) = (2 : ℝ) ^ (165 : ℕ) := by
    rw [mul_one, show (n : ℝ) = ((2 : ℝ) ^ (33 : ℕ)) ^ (3 : ℕ) by rw [hn_real]; norm_num,
      ← Real.rpow_natCast ((2 : ℝ) ^ (33 : ℕ)) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * ((2 * (1 : ℝ) + 3) / (1 + 2)) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hCn1_ge : (2 : ℝ) ^ (27 : ℕ) ≤ Cn1 := by
    dsimp [Cn1]
    rw [hC₁_eq, hC₂_pow, hn_pow53]
    have hden_pos : 0 < 4 * (1 / 4 : ℝ) * (n : ℝ) + 8 * 4 * (2 : ℝ) ^ (165 : ℕ) := by positivity
    have hden_le : 4 * (1 / 4 : ℝ) * (n : ℝ) + 8 * 4 * (2 : ℝ) ^ (165 : ℕ) ≤
        (2 : ℝ) ^ (171 : ℕ) := by rw [hn_real]; norm_num
    calc (2 : ℝ) ^ (27 : ℕ) = (n : ℝ) ^ 2 / (2 : ℝ) ^ (171 : ℕ) := by rw [hn_real]; norm_num
      _ ≤ (n : ℝ) ^ 2 / (4 * (1 / 4 : ℝ) * (n : ℝ) + 8 * 4 * (2 : ℝ) ^ (165 : ℕ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hCn1_pos : 0 < Cn1 := lt_of_lt_of_le (by positivity) hCn1_ge
  let a : ℝ := Real.log (1 / η) / Cn1
  let b : ℝ := 1 * (4 * 1) ^ (2 * (1 : ℝ) / (1 / 2)) / Cn1
  have ha_pos : 0 < a := div_pos hlog_pos hCn1_pos
  have hb_pos : 0 < b := div_pos (by positivity) hCn1_pos
  obtain ⟨huniq_raw, hbd_raw⟩ := unique_pos_root_deg6 ha_pos hb_pos
  have hexp6 : (2 : ℝ) + 2 * (1 : ℝ) / (1 / 2) = 6 := by norm_num
  have hexp4 : 2 * (1 : ℝ) / (1 / 2) = 4 := by norm_num
  have hexp16 : (1 / 2 : ℝ) / (2 * (1 / 2) + 2 * (1 : ℝ)) = 1 / 6 := by norm_num
  have h_a_lt : 2 * a < (1 / 4 : ℝ) ^ 2 := by
    have ha_le : a ≤ 106 / (2 : ℝ) ^ (27 : ℕ) :=
      div_le_div₀ (by norm_num) hlog_le (by positivity) hCn1_ge
    linarith [show (2 : ℝ) * (106 / (2 : ℝ) ^ (27 : ℕ)) < (1 / 4 : ℝ) ^ 2 by norm_num]
  have h_b_lt : 2 * b < (1 / 4 : ℝ) ^ 6 := by
    have hb_eq : b = 256 / Cn1 := by
      dsimp [b]; rw [hexp4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hb_le : b ≤ 256 / (2 : ℝ) ^ (27 : ℕ) := by
      rw [hb_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hCn1_ge
    linarith [show (2 : ℝ) * (256 / (2 : ℝ) ^ (27 : ℕ)) < (1 / 4 : ℝ) ^ 6 by norm_num]
  refine ⟨P, unitIntervalEuc, Set.Icc 0 1, H, ℓ, Z, _, 1 / (δ * (2 : ℝ)⁻¹ ^ n), 1, 1,
    4 * δ ^ 2, 2, 1, 1, 1 / 2, η, n, hX, hH, hHat, inferInstance,
    isCompact_unitIntervalEuc, nontrivial_unitIntervalEuc, prop2_H_nontrivial n δ,
    fun _ _ ↦ by rw [dyadicWindowProcessEuc_apply_snd]; norm_num,
    hA1, hA2, hA3, hA4, hTarget, hEmp, hL, hM, hCovFin, one_pos, ?_, hη_mem, hn1, ?_⟩
  · intro ε hε
    rw [hL]
    exact prop2_cov_bound n δ ε hε
  · dsimp only
    rw [hL]
    refine ⟨hcond, ?_, ?_⟩
    · rw [hexp6, hexp4]
      have huniq' := huniq_raw
      dsimp only [a, b, Cn1, C₁, C₂] at huniq'
      rw [hexp4] at huniq'
      exact huniq'
    · intro ε₁ hε₁_pos hε₁_eq
      rw [hexp6, hexp4] at hε₁_eq
      have hε₁_eq' : ε₁ ^ (6 : ℝ) - a * ε₁ ^ (4 : ℝ) - b = 0 := by
        dsimp only [a, b, Cn1, C₁, C₂]
        rw [hexp4]
        exact hε₁_eq
      have hε₁_max := hbd_raw ε₁ hε₁_pos hε₁_eq'
      have hU_lt : (2 * a) ^ (1 / 2 : ℝ) < 1 / 4 := by
        calc (2 * a) ^ (1 / 2 : ℝ) < ((1 / 4 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_lt_rpow (by positivity) h_a_lt (by norm_num)
          _ = 1 / 4 := by
              rw [← Real.rpow_natCast (1 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hV_lt : (2 * b) ^ (1 / 6 : ℝ) < 1 / 4 := by
        calc (2 * b) ^ (1 / 6 : ℝ) < ((1 / 4 : ℝ) ^ 6) ^ (1 / 6 : ℝ) :=
              Real.rpow_lt_rpow (by positivity) h_b_lt (by norm_num)
          _ = 1 / 4 := by
              rw [← Real.rpow_natCast (1 / 4 : ℝ) 6, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hε₁_lt : ε₁ < 1 / 4 := hε₁_max.trans_lt (max_lt hU_lt hV_lt)
      refine ⟨?_, fun hHat' hEmp' ↦ ?_⟩
      · rw [hexp4, hexp16]
        have hmax' := hε₁_max
        dsimp only [a, b, Cn1, C₁, C₂] at hmax'
        rw [hexp4] at hmax'
        simpa only [← mul_div_assoc, ← mul_assoc] using hmax'
      let E₁ : Set (ℤ → Bool) := {ω | ∀ j ∈ ({1} : Finset ℤ), ω j = true}
      have hE₁_meas : MeasurableSet E₁ := by
        rw [show E₁ = (fun ω : ℤ → Bool ↦ ω 1) ⁻¹' {true} by ext ω; simp [E₁]]
        exact (measurable_pi_apply 1) (measurableSet_singleton true)
      have hP_E : P.real E₁ = (p : ℝ) := by
        rw [show P = twoSidedBernoulliMeasure p hp from rfl,
          twoSidedBernoulliMeasure_real_forall_true, Finset.card_singleton, pow_one]
      have hP_Ec : P.real E₁ᶜ = 1 - (p : ℝ) := by
        rw [measureReal_compl hE₁_meas, probReal_univ, hP_E]
      have hpop1 : (9 / 10 : ℝ) ≤ populationRisk Z P ℓ h₁ hX := by
        have h := populationRisk_dyadicWindowProcessEuc_clipRamp p hp hn1 hδ hX
        change populationRisk Z P ℓ h₁ hX = (1 - (p : ℝ)) ^ n at h
        rw [h]
        have h1np := one_sub_mul_le_one_sub_pow p.coe_nonneg (NNReal.coe_le_one.mpr hp) n
        have hnp : (n : ℝ) * (p : ℝ) = 1 / 10 := by
          change (n : ℝ) * (10 * (n : ℝ))⁻¹ = 1 / 10
          field_simp
        linarith
      have hsub_compl : {ω | populationRisk Z P ℓ (hHat' ω) hX -
          empiricalRisk Z ℓ n (hHat' ω) hX ω ≤ ε₁} ⊆ E₁ᶜ := by
        intro ω hω_le hω_E
        have hω1 : ω 1 = true := hω_E 1 (Finset.mem_singleton_self 1)
        have hemp1 : empiricalRisk Z ℓ n h₁ hX ω = 0 := by
          rw [empiricalRisk_apply]
          have h0 : ∀ i : Fin n, ℓ (h₁ ⟨(Z (i.val + 1 : ℤ) ω).1, hX _ ω⟩)
              (Z (i.val + 1 : ℤ) ω).2 = 0 := fun i ↦ by
            simp only [ℓ, h₁, clipRampEucBCF_apply, Z, dyadicWindowProcessEuc_apply_fst_zero,
              dyadicWindowProcessEuc_apply_snd]
            rw [clipRamp_dyadicWindowSum_eq_one_of_one hδ hω1 i.isLt]
            norm_num
          simp [h0]
        have hemp2 : empiricalRisk Z ℓ n h₂ hX ω = 1 / 2 := by
          rw [empiricalRisk_apply]
          have hhalf : ∀ i : Fin n, ℓ (h₂ ⟨(Z (i.val + 1 : ℤ) ω).1, hX _ ω⟩)
              (Z (i.val + 1 : ℤ) ω).2 = 1 / 2 := fun i ↦ by
            simp only [ℓ, h₂, constEucBCF_apply, Z, dyadicWindowProcessEuc_apply_snd]
            norm_num
          simp [hhalf, Finset.sum_const, nsmul_eq_mul]
          field_simp
        have hHat_mem := (isEmpiricalTarget_iff.mp hEmp' ω).1
        have hHat_min := (isEmpiricalTarget_iff.mp hEmp' ω).2 h₁ (Or.inl rfl)
        have hHat_eq : hHat' ω = h₁ := by
          rcases hHat_mem with hh₁ | hh₂
          · exact hh₁
          · rw [Set.mem_singleton_iff] at hh₂
            rw [hh₂, hemp2, hemp1] at hHat_min
            linarith
        have hω' : populationRisk Z P ℓ (hHat' ω) hX -
            empiricalRisk Z ℓ n (hHat' ω) hX ω ≤ ε₁ := hω_le
        rw [hHat_eq, hemp1, sub_zero] at hω'
        linarith
      have hp_gt : η < (p : ℝ) := by
        dsimp [η, p]
        exact inv_strictAnti₀ (by positivity) (by linarith)
      calc P.real {ω | populationRisk Z P ℓ (hHat' ω) hX -
              empiricalRisk Z ℓ n (hHat' ω) hX ω ≤ ε₁}
          ≤ P.real E₁ᶜ := measureReal_mono hsub_compl (measure_ne_top P _)
        _ = 1 - (p : ℝ) := hP_Ec
        _ < 1 - η := by linarith

/-- Refutation of Proposition 2(ii) (`\label{prop2}`, `L543--550`):
under `(A1)`--`(A4)`, the covering bound `\label{eq_cov_nb}`, and the sample-size condition
`\label{prop_cond_n}`, the high-probability excess-risk bound fails for every empirical risk
minimizer $\widehat{h}_n$ and target hypothesis $h_{\mathcal{H}}$ on
`dyadicWindowProcessEuc (2^99) (1/8) 1`. -/
theorem prop2_part_ii_false :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (KH Kl M L₁ L₂ μ C₀ s η : ℝ) (n : ℕ)
      (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H KH ∧ AssumptionA2 𝒳 𝒴 H ℓ Kl M ∧
      AssumptionA3 Z P PsiChoice.kappa εwd L₁ L₂ μ ∧ AssumptionA4 1 𝒳 H s ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧ (∀ m, IsEmpiricalTarget Z ℓ m H hX (hHat m)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧ lossSupBound 𝒳 𝒴 H ℓ = M ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) ∧
      0 < C₀ ∧
      (∀ ε > 0, ((Metric.coveringNumber (ε / (4 * lossSupLip 𝒳 𝒴 H ℓ)).toNNReal H).toNat : ℝ) ≤
        Real.exp (C₀ * (ε / (4 * lossSupLip 𝒳 𝒴 H ℓ)) ^ (-(2 * (1 : ℝ) / s)))) ∧
      η ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ n ∧
      let L := lossSupLip 𝒳 𝒴 H ℓ
      let C₁ : ℝ := 4 * M ^ 2 * PsiChoice.kappa.Psi 1 1 * L₁
      let C₂ : ℝ := 2 * M * L₂ * max (2 ^ (3 + μ) / PsiChoice.kappa.Psi 1 1) 1
      let C₄ : ℝ := 4 * C₁ + 8 * C₂ ^ (1 / (μ + 2)) * M ^ ((2 * μ + 3) / (μ + 2))
      let Cn1 : ℝ := (n : ℝ) ^ 2 /
        (4 * C₁ * (n : ℝ) + 8 * C₂ ^ (1 / (μ + 2)) * ((n : ℝ) * M) ^ ((2 * μ + 3) / (μ + 2)))
      max (((2 * C₄ / √(2 * M)) * Real.log (1 / η)) ^ (μ + 2))
          ((2 * C₀ * C₄) ^ (μ + 2) * (4 * L) ^ (2 * (μ + 2) * (1 : ℝ) / s) /
            (2 * M) ^ ((μ + 2) * (2 * s + 2 * (1 : ℝ)) / s)) ≤ (n : ℝ) ∧
      (∃! ε₁ : ℝ, 0 < ε₁ ∧
        ε₁ ^ (2 + 2 * (1 : ℝ) / s) - (Real.log (1 / η) / Cn1) * ε₁ ^ (2 * (1 : ℝ) / s) -
          C₀ * (4 * L) ^ (2 * (1 : ℝ) / s) / Cn1 = 0) ∧
      ∀ ε₁ : ℝ, 0 < ε₁ →
        ε₁ ^ (2 + 2 * (1 : ℝ) / s) - (Real.log (1 / η) / Cn1) * ε₁ ^ (2 * (1 : ℝ) / s) -
          C₀ * (4 * L) ^ (2 * (1 : ℝ) / s) / Cn1 = 0 →
        ε₁ ≤ max ((2 * Real.log (1 / η) / Cn1) ^ (1 / 2 : ℝ))
              ((2 * C₀ * (4 * L) ^ (2 * (1 : ℝ) / s) / Cn1) ^ (s / (2 * s + 2 * (1 : ℝ)))) ∧
        let ε'₁ : ℝ := (Real.log (1 / η) / Cn1) ^ (μ + 2)
        ∀ (hH' : ↥𝒳 →ᵇ ℝ) (hHat' : (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
          IsTargetHypothesis Z P ℓ H hX hH' → IsEmpiricalTarget Z ℓ n H hX hHat' →
          P.real {ω | populationRisk Z P ℓ (hHat' ω) hX -
            populationRisk Z P ℓ hH' hX ≤ ε₁ + ε'₁} < 1 - 2 * η := by
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = 2 ^ 99 := ⟨2 ^ 99, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hn_real : (n : ℝ) = (2 : ℝ) ^ (99 : ℕ) := by rw [hn_eq]; norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℝ≥0 := ⟨(10 * (n : ℝ))⁻¹, by positivity⟩
  have hp : p ≤ 1 := by
    change (10 * (n : ℝ))⁻¹ ≤ 1
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact inv_le_one_of_one_le₀ (by linarith)
  let P := twoSidedBernoulliMeasure p hp
  let δ : ℝ := 1 / 8
  have hδ : 0 < δ := by norm_num [δ]
  let Z := dyadicWindowProcessEuc n δ 1
  have hX : ∀ t ω, (Z t ω).1 ∈ unitIntervalEuc := fun t ω ↦ by
    rw [mem_unitIntervalEuc_iff, dyadicWindowProcessEuc_apply_fst_zero]
    exact ⟨dyadicWindowSum_nonneg n hδ.le ω t,
      (dyadicWindowSum_le n hδ.le ω t).trans (by norm_num [δ])⟩
  let h₁ := clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n)
  let h₂ := constEucBCF (1 / 2)
  let H := prop2H n δ
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
  have hHY := prop2_mem_Icc n (δ := δ)
  have hτ : 0 < δ * (2 : ℝ)⁻¹ ^ n := by positivity
  have hτ1 : δ * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
    have hm1 : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn1
    nlinarith
  have hA1 : AssumptionA1 unitIntervalEuc (Set.Icc 0 1) H (1 / (δ * (2 : ℝ)⁻¹ ^ n)) :=
    assumptionA1_twoPointEuc hτ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have hA2 : AssumptionA2 unitIntervalEuc (Set.Icc 0 1) H ℓ 1 1 :=
    assumptionA2_abs_twoPoint H hHY
  have hA3 : AssumptionA3 Z P PsiChoice.kappa
      (fun r ↦ if r < n then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0) (4 * δ ^ 2) 2 1 :=
    assumptionA3_dyadicWindowProcessEuc p hp n hδ.le 1
  have hA4 : AssumptionA4 1 unitIntervalEuc H (1 / 2) := assumptionA4_twoPointEuc hτ (1 / 2)
  let x₀ : ↥unitIntervalEuc := ⟨0, mem_unitIntervalEuc_iff.mpr ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : ↥unitIntervalEuc := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
    mem_unitIntervalEuc_iff.mpr ⟨zero_le_one, le_rfl⟩⟩
  have hx₀ : h₁ x₀ = 0 := by simp [h₁, x₀, clipRampEucBCF_apply]
  have hx₁ : h₁ x₁ = 1 := by
    rw [show h₁ = clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n) from rfl, clipRampEucBCF_apply]
    simp only [x₁]
    exact clipRamp_eq_one_of_le hτ hτ1
  have h₂_eq : h₂ = BoundedContinuousFunction.const ↥unitIntervalEuc (1 / 2) := by
    ext x; rw [show h₂ = constEucBCF (1 / 2) from rfl, constEucBCF_apply,
      BoundedContinuousFunction.const_apply]
  have hL : lossSupLip unitIntervalEuc (Set.Icc 0 1) H ℓ = 1 := by
    rw [show H = {h₁, BoundedContinuousFunction.const ↥unitIntervalEuc (1 / 2)} by
      dsimp only [H, prop2H]
      exact congrArg (fun f ↦ ({h₁, f} : Set (↥unitIntervalEuc →ᵇ ℝ))) h₂_eq]
    exact lossSupLip_twoPoint_generic h₁ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      (fun x ↦ by rw [show h₁ = clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n) from rfl,
        clipRampEucBCF_apply]; exact clipRamp_mem_Icc _ (x.1 0))
      ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩
  have hM : lossSupBound unitIntervalEuc (Set.Icc 0 1) H ℓ = 1 :=
    lossSupBound_twoPoint h₁ h₂ hHY ⟨x₀, hx₀⟩
  have hCovFin : ∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤ := fun r _ ↦
    ne_top_of_le_ne_top (by norm_num) (coveringNumber_twoPoint_le_two r h₁ h₂)
  let hH : ↥unitIntervalEuc →ᵇ ℝ :=
    if populationRisk Z P ℓ h₁ hX ≤ populationRisk Z P ℓ h₂ hX then h₁ else h₂
  have hTarget : IsTargetHypothesis Z P ℓ H hX hH := by
    rw [isTargetHypothesis_iff]
    refine ⟨by dsimp [hH]; split_ifs <;> simp [H, prop2H, h₁, h₂], ?_⟩
    rintro h (rfl | hh)
    · dsimp [hH]; split_ifs with hle <;> [exact le_rfl; exact le_of_not_ge hle]
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp [hH]; split_ifs with hle <;> [exact hle; exact le_rfl]
  let hHat : ℕ → (ℤ → Bool) → ↥unitIntervalEuc →ᵇ ℝ := fun k ω ↦
    if empiricalRisk Z ℓ k h₁ hX ω ≤ empiricalRisk Z ℓ k h₂ hX ω then h₁ else h₂
  have hEmp : ∀ k, IsEmpiricalTarget Z ℓ k H hX (hHat k) := fun k ↦ by
    rw [isEmpiricalTarget_iff]
    intro ω
    refine ⟨by dsimp [hHat]; split_ifs <;> simp [H, prop2H, h₁, h₂], ?_⟩
    rintro h (rfl | hh)
    · dsimp [hHat]; split_ifs with hle <;> [exact le_rfl; exact le_of_not_ge hle]
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp [hHat]; split_ifs with hle <;> [exact hle; exact le_rfl]
  let η : ℝ := (100 * (n : ℝ))⁻¹
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp [η]
    exact inv_lt_one_of_one_lt₀ (by rw [hn_real]; norm_num)
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη_mem.1).mpr hη_mem.2)
  have hlog_le : Real.log (1 / η) ≤ 106 := by
    have hinv_eq : 1 / η = 100 * (n : ℝ) := by dsimp [η]; rw [one_div, inv_inv]
    have hle_pow : 100 * (n : ℝ) ≤ (2 : ℝ) ^ (106 : ℕ) := by rw [hn_real]; norm_num
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    calc Real.log (1 / η) = Real.log (100 * (n : ℝ)) := by rw [hinv_eq]
      _ ≤ Real.log ((2 : ℝ) ^ (106 : ℕ)) := Real.log_le_log (by positivity) hle_pow
      _ = (106 : ℝ) * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 106 := by linarith
  let C₁ : ℝ := 4 * 1 ^ 2 * PsiChoice.kappa.Psi 1 1 * (4 * δ ^ 2)
  let C₂ : ℝ := 2 * 1 * 2 * max ((2 : ℝ) ^ ((3 : ℝ) + 1) / PsiChoice.kappa.Psi 1 1) 1
  let C₄ : ℝ := 4 * C₁ + 8 * C₂ ^ (1 / ((1 : ℝ) + 2)) * 1 ^ ((2 * (1 : ℝ) + 3) / (1 + 2))
  let Cn1 : ℝ := (n : ℝ) ^ 2 /
    (4 * C₁ * (n : ℝ) +
      8 * C₂ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * 1) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)))
  have hC₁_eq : C₁ = 1 / 4 := by simp [C₁, PsiChoice.Psi_kappa, δ]; norm_num
  have hC₂_eq : C₂ = 64 := by
    dsimp [C₂]; simp only [PsiChoice.Psi_kappa, Nat.cast_one, mul_one, div_one]
    rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hC₂_pow : C₂ ^ (1 / ((1 : ℝ) + 2)) = 4 := by
    rw [hC₂_eq, show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 3,
      ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / (1 + 2)) = 1 by norm_num,
      Real.rpow_one]
  have hC₄_eq : C₄ = 33 := by
    dsimp [C₄]; rw [hC₁_eq, hC₂_pow, Real.one_rpow]; norm_num
  have hcond : max (((2 * C₄ / √(2 * 1)) * Real.log (1 / η)) ^ ((1 : ℝ) + 2))
      ((2 * 1 * C₄) ^ ((1 : ℝ) + 2) * (4 * 1) ^ (2 * ((1 : ℝ) + 2) * 1 / (1 / 2)) /
        (2 * 1) ^ (((1 : ℝ) + 2) * (2 * (1 / 2) + 2 * 1) / (1 / 2))) ≤ (n : ℝ) := by
    refine max_le ?_ ?_
    · have hsqrt2 : (1 : ℝ) ≤ √(2 * 1) := by
        rw [Real.le_sqrt' (by norm_num)]; norm_num
      have hbase_le : (2 * C₄ / √(2 * 1)) * Real.log (1 / η) ≤ 2 ^ 13 := by
        have hquot : 2 * C₄ / √(2 * 1) ≤ 66 := by
          rw [hC₄_eq]
          exact (div_le_self (by norm_num) hsqrt2).trans (by norm_num)
        nlinarith [mul_le_mul hquot hlog_le hlog_pos.le (by norm_num)]
      have hbase_nn : 0 ≤ (2 * C₄ / √(2 * 1)) * Real.log (1 / η) := by
        rw [hC₄_eq]
        exact mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlog_pos.le
      rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc ((2 * C₄ / √(2 * 1)) * Real.log (1 / η)) ^ 3
          ≤ ((2 : ℝ) ^ 13) ^ 3 := pow_le_pow_left₀ hbase_nn hbase_le 3
        _ ≤ (n : ℝ) := by rw [hn_real]; norm_num
    · rw [hC₄_eq, show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show 2 * ((3 : ℕ) : ℝ) * 1 / (1 / 2) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show ((3 : ℕ) : ℝ) * (2 * (1 / 2) + 2 * 1) / (1 / 2) = ((18 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, hn_real]
      norm_num
  have hn_pow53 : ((n : ℝ) * 1) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)) = (2 : ℝ) ^ (165 : ℕ) := by
    rw [mul_one, show (n : ℝ) = ((2 : ℝ) ^ (33 : ℕ)) ^ (3 : ℕ) by rw [hn_real]; norm_num,
      ← Real.rpow_natCast ((2 : ℝ) ^ (33 : ℕ)) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * ((2 * (1 : ℝ) + 3) / (1 + 2)) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hCn1_ge : (2 : ℝ) ^ (27 : ℕ) ≤ Cn1 := by
    dsimp [Cn1]
    rw [hC₁_eq, hC₂_pow, hn_pow53]
    have hden_pos : 0 < 4 * (1 / 4 : ℝ) * (n : ℝ) + 8 * 4 * (2 : ℝ) ^ (165 : ℕ) := by positivity
    have hden_le : 4 * (1 / 4 : ℝ) * (n : ℝ) + 8 * 4 * (2 : ℝ) ^ (165 : ℕ) ≤
        (2 : ℝ) ^ (171 : ℕ) := by rw [hn_real]; norm_num
    calc (2 : ℝ) ^ (27 : ℕ) = (n : ℝ) ^ 2 / (2 : ℝ) ^ (171 : ℕ) := by rw [hn_real]; norm_num
      _ ≤ (n : ℝ) ^ 2 / (4 * (1 / 4 : ℝ) * (n : ℝ) + 8 * 4 * (2 : ℝ) ^ (165 : ℕ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hCn1_pos : 0 < Cn1 := lt_of_lt_of_le (by positivity) hCn1_ge
  let a : ℝ := Real.log (1 / η) / Cn1
  let b : ℝ := 1 * (4 * 1) ^ (2 * (1 : ℝ) / (1 / 2)) / Cn1
  have ha_pos : 0 < a := div_pos hlog_pos hCn1_pos
  have hb_pos : 0 < b := div_pos (by positivity) hCn1_pos
  obtain ⟨huniq_raw, hbd_raw⟩ := unique_pos_root_deg6 ha_pos hb_pos
  have hexp6 : (2 : ℝ) + 2 * (1 : ℝ) / (1 / 2) = 6 := by norm_num
  have hexp4 : 2 * (1 : ℝ) / (1 / 2) = 4 := by norm_num
  have hexp16 : (1 / 2 : ℝ) / (2 * (1 / 2) + 2 * (1 : ℝ)) = 1 / 6 := by norm_num
  have ha_le : a ≤ 106 / (2 : ℝ) ^ (27 : ℕ) :=
    div_le_div₀ (by norm_num) hlog_le (by positivity) hCn1_ge
  have h_a_lt : 2 * a < (1 / 4 : ℝ) ^ 2 := by
    linarith [show (2 : ℝ) * (106 / (2 : ℝ) ^ (27 : ℕ)) < (1 / 4 : ℝ) ^ 2 by norm_num]
  have h_b_lt : 2 * b < (1 / 4 : ℝ) ^ 6 := by
    have hb_eq : b = 256 / Cn1 := by
      dsimp [b]; rw [hexp4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hb_le : b ≤ 256 / (2 : ℝ) ^ (27 : ℕ) := by
      rw [hb_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hCn1_ge
    linarith [show (2 : ℝ) * (256 / (2 : ℝ) ^ (27 : ℕ)) < (1 / 4 : ℝ) ^ 6 by norm_num]
  refine ⟨P, unitIntervalEuc, Set.Icc 0 1, H, ℓ, Z, _, 1 / (δ * (2 : ℝ)⁻¹ ^ n), 1, 1,
    4 * δ ^ 2, 2, 1, 1, 1 / 2, η, n, hX, hH, hHat, inferInstance,
    isCompact_unitIntervalEuc, nontrivial_unitIntervalEuc, prop2_H_nontrivial n δ,
    fun _ _ ↦ by rw [dyadicWindowProcessEuc_apply_snd]; norm_num,
    hA1, hA2, hA3, hA4, hTarget, hEmp, hL, hM, hCovFin, one_pos, ?_, hη_mem, hn1, ?_⟩
  · intro ε hε
    rw [hL]
    exact prop2_cov_bound n δ ε hε
  · dsimp only
    rw [hL]
    refine ⟨hcond, ?_, ?_⟩
    · rw [hexp6, hexp4]
      have huniq' := huniq_raw
      dsimp only [a, b, Cn1, C₁, C₂] at huniq'
      rw [hexp4] at huniq'
      exact huniq'
    · intro ε₁ hε₁_pos hε₁_eq
      rw [hexp6, hexp4] at hε₁_eq
      have hε₁_eq' : ε₁ ^ (6 : ℝ) - a * ε₁ ^ (4 : ℝ) - b = 0 := by
        dsimp only [a, b, Cn1, C₁, C₂]
        rw [hexp4]
        exact hε₁_eq
      have hε₁_max := hbd_raw ε₁ hε₁_pos hε₁_eq'
      have hU_lt : (2 * a) ^ (1 / 2 : ℝ) < 1 / 4 := by
        calc (2 * a) ^ (1 / 2 : ℝ) < ((1 / 4 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_lt_rpow (by positivity) h_a_lt (by norm_num)
          _ = 1 / 4 := by
              rw [← Real.rpow_natCast (1 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hV_lt : (2 * b) ^ (1 / 6 : ℝ) < 1 / 4 := by
        calc (2 * b) ^ (1 / 6 : ℝ) < ((1 / 4 : ℝ) ^ 6) ^ (1 / 6 : ℝ) :=
              Real.rpow_lt_rpow (by positivity) h_b_lt (by norm_num)
          _ = 1 / 4 := by
              rw [← Real.rpow_natCast (1 / 4 : ℝ) 6, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hε₁_lt : ε₁ < 1 / 4 := hε₁_max.trans_lt (max_lt hU_lt hV_lt)
      refine ⟨?_, ?_⟩
      · rw [hexp4, hexp16]
        have hmax' := hε₁_max
        dsimp only [a, b, Cn1, C₁, C₂] at hmax'
        rw [hexp4] at hmax'
        simpa only [← mul_div_assoc, ← mul_assoc] using hmax'
      intro hH' hHat' hT' hE'
      let ε'₁ : ℝ := (Real.log (1 / η) / Cn1) ^ ((1 : ℝ) + 2)
      have hε'₁_lt : ε'₁ < 1 / 100 := by
        dsimp [ε'₁]
        rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have ha3 : a ^ 3 ≤ (106 / (2 : ℝ) ^ (27 : ℕ)) ^ 3 :=
          pow_le_pow_left₀ ha_pos.le ha_le 3
        change a ^ 3 < 1 / 100
        linarith [show (106 / (2 : ℝ) ^ (27 : ℕ)) ^ 3 < (1 / 100 : ℝ) by norm_num]
      let E₁ : Set (ℤ → Bool) := {ω | ∀ j ∈ ({1} : Finset ℤ), ω j = true}
      have hE₁_meas : MeasurableSet E₁ := by
        rw [show E₁ = (fun ω : ℤ → Bool ↦ ω 1) ⁻¹' {true} by ext ω; simp [E₁]]
        exact (measurable_pi_apply 1) (measurableSet_singleton true)
      have hP_E : P.real E₁ = (p : ℝ) := by
        rw [show P = twoSidedBernoulliMeasure p hp from rfl,
          twoSidedBernoulliMeasure_real_forall_true, Finset.card_singleton, pow_one]
      have hP_Ec : P.real E₁ᶜ = 1 - (p : ℝ) := by
        rw [measureReal_compl hE₁_meas, probReal_univ, hP_E]
      have hpop1 : (9 / 10 : ℝ) ≤ populationRisk Z P ℓ h₁ hX := by
        have h := populationRisk_dyadicWindowProcessEuc_clipRamp p hp hn1 hδ hX
        change populationRisk Z P ℓ h₁ hX = (1 - (p : ℝ)) ^ n at h
        rw [h]
        have h1np := one_sub_mul_le_one_sub_pow p.coe_nonneg (NNReal.coe_le_one.mpr hp) n
        have hnp : (n : ℝ) * (p : ℝ) = 1 / 10 := by
          change (n : ℝ) * (10 * (n : ℝ))⁻¹ = 1 / 10
          field_simp
        linarith
      have hpop2 : populationRisk Z P ℓ h₂ hX = 1 / 2 := by
        rw [populationRisk_def]
        simp only [ℓ, h₂, constEucBCF_apply, Z, dyadicWindowProcessEuc_apply_snd]
        norm_num
      have hH'_eq : hH' = h₂ := by
        have hH'_mem := (isTargetHypothesis_iff.mp hT').1
        have hH'_min := (isTargetHypothesis_iff.mp hT').2 h₂ (Or.inr rfl)
        rcases hH'_mem with hh₁ | hh₂
        · rw [show hH' = h₁ from hh₁] at hH'_min
          linarith
        · rwa [Set.mem_singleton_iff] at hh₂
      have hsub_compl : {ω | populationRisk Z P ℓ (hHat' ω) hX -
          populationRisk Z P ℓ hH' hX ≤ ε₁ + ε'₁} ⊆ E₁ᶜ := by
        intro ω hω_le hω_E
        have hω1 : ω 1 = true := hω_E 1 (Finset.mem_singleton_self 1)
        have hemp1 : empiricalRisk Z ℓ n h₁ hX ω = 0 := by
          rw [empiricalRisk_apply]
          have h0 : ∀ i : Fin n, ℓ (h₁ ⟨(Z (i.val + 1 : ℤ) ω).1, hX _ ω⟩)
              (Z (i.val + 1 : ℤ) ω).2 = 0 := fun i ↦ by
            simp only [ℓ, h₁, clipRampEucBCF_apply, Z, dyadicWindowProcessEuc_apply_fst_zero,
              dyadicWindowProcessEuc_apply_snd]
            rw [clipRamp_dyadicWindowSum_eq_one_of_one hδ hω1 i.isLt]
            norm_num
          simp [h0]
        have hemp2 : empiricalRisk Z ℓ n h₂ hX ω = 1 / 2 := by
          rw [empiricalRisk_apply]
          have hhalf : ∀ i : Fin n, ℓ (h₂ ⟨(Z (i.val + 1 : ℤ) ω).1, hX _ ω⟩)
              (Z (i.val + 1 : ℤ) ω).2 = 1 / 2 := fun i ↦ by
            simp only [ℓ, h₂, constEucBCF_apply, Z, dyadicWindowProcessEuc_apply_snd]
            norm_num
          simp [hhalf, Finset.sum_const, nsmul_eq_mul]
          field_simp
        have hHat_mem := (isEmpiricalTarget_iff.mp hE' ω).1
        have hHat_min := (isEmpiricalTarget_iff.mp hE' ω).2 h₁ (Or.inl rfl)
        have hHat_eq : hHat' ω = h₁ := by
          rcases hHat_mem with hh₁ | hh₂
          · exact hh₁
          · rw [Set.mem_singleton_iff] at hh₂
            rw [hh₂, hemp2, hemp1] at hHat_min
            linarith
        have hω' : populationRisk Z P ℓ (hHat' ω) hX -
            populationRisk Z P ℓ hH' hX ≤ ε₁ + ε'₁ := hω_le
        rw [hHat_eq, hH'_eq, hpop2] at hω'
        linarith
      have h2η_lt : 2 * η < (p : ℝ) := by
        dsimp [η, p]
        calc 2 * (100 * (n : ℝ))⁻¹ = (50 * (n : ℝ))⁻¹ := by ring
          _ < (10 * (n : ℝ))⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
      change P.real {ω | populationRisk Z P ℓ (hHat' ω) hX -
          populationRisk Z P ℓ hH' hX ≤ ε₁ + ε'₁} < 1 - 2 * η
      calc P.real {ω | populationRisk Z P ℓ (hHat' ω) hX -
              populationRisk Z P ℓ hH' hX ≤ ε₁ + ε'₁}
          ≤ P.real E₁ᶜ := measureReal_mono hsub_compl (measure_ne_top P _)
        _ = 1 - (p : ℝ) := hP_Ec
        _ < 1 - 2 * η := by linarith

end Prop2Refutations

end Papers.arxiv_2210_00088
