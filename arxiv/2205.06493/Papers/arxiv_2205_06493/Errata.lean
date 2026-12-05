module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, "Regularization Theory of
   the Analytic Deep Prior Approach", arXiv:2205.06493 (v1), https://arxiv.org/abs/2205.06493,
   DOI: https://doi.org/10.1088/1361-6420/ac9011. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06493.PropertiesADPBeta

/-!
# Counterexamples for Sharp Standing Hypotheses

This module supplies compiling genuine-carrier counterexamples demonstrating the necessity of the
additional standing hypotheses documented in `README.md#formalization-notes` for
`main_v2.tex` (`arXiv:2205.06493v1`):

1. **Positivity `0 < α` in Theorem 2.3 (lines 169–175)**:
   `Papers.arxiv_2205_06493.not_unique_or_tendsto_innerMinimizer_alpha_zero` shows that at
   `α = 0` on `ℝ` with strongly convex, nonnegative, proper, weakly lower semicontinuous,
   norm-coercive `R(x) = (1 / 2) * (x - 1) ^ 2` and `yδ = 1`, the operators
   `B_n = (1 / (n + 1)) • id` converge to `0` in operator norm while their unique minimizers
   `x(B_n) = n + 1` diverge and the limit functional at `B = 0` is identically `1 / 2`, so every
   `x : ℝ` is a global minimizer.
2. **Positivity `0 < β` in Remark 3.10 and Theorem 3.11 (lines 410–436)**:
   `Papers.arxiv_2205_06493.not_exists_isParamADPBetaSolution_beta_zero` shows that on the
   nonempty bounded open square `Ω = (-1, 1) × (-1, 1) ⊂ ℝ^2` at `p = 2`, `α = 1`, `β = 0`, and
   `yδ = 0` with strongly convex quadratic penalty `R(x) = (1 / 2) * ‖x - x₁‖ ^ 2`, the outer
   objective is strictly positive for all `g ∈ W^{1,2}(Ω)` yet has infimum `0` along
   `g_n = n • f`, so no parametrized `ADP-β` solution exists.

(Counterexamples for the remaining standing hypotheses—Lemma 3.6 without `A† yδ ≠ 0`,
Equation (3.17) coercivity without `R(0) ≠ ∞`, and Lemma 3.2 without `R ≢ ∞`—are formalized in
`PropertiesADP.lean` and `Equivalence.lean`; see `README.md#formalization-notes`.)

## Main declarations

* `Papers.arxiv_2205_06493.not_unique_or_tendsto_innerMinimizer_alpha_zero`
* `Papers.arxiv_2205_06493.betaZeroDomain`, `Papers.arxiv_2205_06493.betaZeroRef`,
  `Papers.arxiv_2205_06493.betaZeroUnit`, `Papers.arxiv_2205_06493.betaZeroOp`,
  `Papers.arxiv_2205_06493.betaZeroPenalty`,
  `Papers.arxiv_2205_06493.not_exists_isParamADPBetaSolution_beta_zero`

## Source correspondence

* `main_v2.tex`:
  * Theorem 2.3 (lines 169–175):
    `Papers.arxiv_2205_06493.not_unique_or_tendsto_innerMinimizer_alpha_zero`.
  * Remark 3.10 and Theorem 3.11 (lines 410, 416, and 427–436):
    `Papers.arxiv_2205_06493.not_exists_isParamADPBetaSolution_beta_zero`.
-/

public section

open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2205_06493

section Theorem23Counterexample

/-- **Counterexample to Theorem 2.3 at `α = 0`**:
on `ℝ` with strongly convex (`m = 1`), nonnegative, proper, sequentially weakly lower
semicontinuous, norm-coercive `R(x) = (1 / 2) * (x - 1) ^ 2` and `yδ = 1`, the operators
`B_n = (1 / (n + 1)) • id` converge to `0` in operator norm, each `B_n` has unique global
minimizer `x_n = n + 1` which fails to converge in `ℝ`, and at the limit operator `B = 0` every
`x : ℝ` globally minimizes `(0).erealTikhonovFunctional 1 0 R`. -/
theorem not_unique_or_tendsto_innerMinimizer_alpha_zero :
    let R : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * (x - 1) ^ 2 : ℝ) : EReal)
    let B : ℕ → ℝ →L[ℝ] ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ
    let x : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    VariationalAnalysis.IsStronglyConvexWith 1 R ∧
      (∀ z, 0 ≤ R z) ∧ (∀ z, R z ≠ ⊥) ∧ (∃ x₁, R x₁ ≠ ⊤) ∧
      TauCeti.IsWeakSeqLowerSemicontinuous R ∧ TauCeti.IsNormCoercive R ∧
      Tendsto B atTop (𝓝 0) ∧
      (∀ n : ℕ, IsMinOn ((B n).erealTikhonovFunctional (1 : ℝ) 0 R) univ (x n) ∧
        ∀ z : ℝ, IsMinOn ((B n).erealTikhonovFunctional (1 : ℝ) 0 R) univ z → z = x n) ∧
      (∀ xHat : ℝ, ¬ Tendsto x atTop (𝓝 xHat)) ∧
      (∀ z : ℝ, IsMinOn ((0 : ℝ →L[ℝ] ℝ).erealTikhonovFunctional (1 : ℝ) 0 R) univ z) := by
  intro R B x
  have hsc : VariationalAnalysis.IsStronglyConvexWith 1 R := by
    rw [VariationalAnalysis.isStronglyConvexWith_iff_forall_comb (fun _ ↦ EReal.coe_ne_bot _)]
    intro u v _ _ a b ha hb hab
    simp only [EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have h1 : a * u + b * v - 1 = a * (u - 1) + b * (v - 1) := by
      calc a * u + b * v - 1 = a * u + b * v - (a + b) := by rw [hab]
        _ = a * (u - 1) + b * (v - 1) := by ring
    rw [h1]
    have hsq : a * (u - 1) ^ 2 + b * (v - 1) ^ 2 -
        ((a * (u - 1) + b * (v - 1)) ^ 2 + a * b * (u - v) ^ 2) = 0 := by
      have huv : u - v = (u - 1) - (v - 1) := by ring
      rw [huv]
      linear_combination (a * (u - 1) ^ 2 + b * (v - 1) ^ 2) * hab.symm
    linarith
  have hnn : ∀ z, 0 ≤ R z := fun z ↦ EReal.coe_nonneg.mpr (by positivity)
  have hbot : ∀ z, R z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hdom : ∃ x₁, R x₁ ≠ ⊤ := ⟨1, EReal.coe_ne_top _⟩
  have hconv_real : ConvexOn ℝ univ (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 1) ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hcomb := (VariationalAnalysis.isStronglyConvexWith_iff_forall_comb hbot).mp hsc
      (x := u) (y := v) (EReal.coe_ne_top _) (EReal.coe_ne_top _) ha hb hab
    simp only [R, EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff, smul_eq_mul] at hcomb ⊢
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * 1 * a * b * ‖u - v‖ ^ 2 := by positivity
    linarith
  have hcont_real : Continuous fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 1) ^ 2 := by fun_prop
  have hlsc : TauCeti.IsWeakSeqLowerSemicontinuous R :=
    TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
      hconv_real.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        (hcont_real.lowerSemicontinuous.lowerSemicontinuousOn univ)
  have hcoerc : TauCeti.IsNormCoercive R := by
    refine TauCeti.isNormCoercive_of_rpow_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 : ℝ) ≤ 2) (β := 1 / 2) fun z ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (z - 2)]
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [B, zero_smul] using h1.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hmin_n :
      ∀ n : ℕ, IsMinOn ((B n).erealTikhonovFunctional (1 : ℝ) 0 R) univ (x n) ∧
        ∀ z : ℝ, IsMinOn ((B n).erealTikhonovFunctional (1 : ℝ) 0 R) univ z → z = x n := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hval (z : ℝ) :
        (B n).erealTikhonovFunctional (1 : ℝ) 0 R z =
          (((1 / 2 : ℝ) * ((1 / ((n : ℝ) + 1)) * z - 1) ^ 2 : ℝ) : EReal) := by
      rw [ContinuousLinearMap.erealTikhonovFunctional_zero_param]
      simp [B, Real.norm_eq_abs, sq_abs]
    have hxn_zero : (1 / ((n : ℝ) + 1)) * (x n) - 1 = 0 := by
      dsimp only [x]
      field_simp [hn_pos.ne']
      ring
    refine ⟨isMinOn_iff.mpr fun z _ ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hval (x n), hval z, hxn_zero, EReal.coe_le_coe_iff]
      linarith [sq_nonneg ((1 / ((n : ℝ) + 1)) * z - 1)]
    · have hle := isMinOn_iff.mp hz (x n) (mem_univ (x n))
      rw [hval z, hval (x n), hxn_zero, EReal.coe_le_coe_iff] at hle
      have hsq : ((1 / ((n : ℝ) + 1)) * z - 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((1 / ((n : ℝ) + 1)) * z - 1)]
      have hlin : (1 / ((n : ℝ) + 1)) * z - 1 = 0 := sq_eq_zero_iff.mp hsq
      dsimp only [x]
      field_simp [hn_pos.ne'] at hlin
      linarith
  have hno_lim : ∀ xHat : ℝ, ¬ Tendsto x atTop (𝓝 xHat) := by
    intro xHat hlim
    have hlt : xHat < xHat + 1 := lt_add_one xHat
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hlt))
    obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) xHat)
    have hkN : N ≤ k := Nat.le_of_lt (Nat.cast_lt.mp ((le_max_left _ _).trans_lt hk))
    have hkx : xHat < (k : ℝ) := (le_max_right _ _).trans_lt hk
    have hmem := mem_Iio.mp (hN k hkN)
    dsimp only [x] at hmem
    linarith
  have hlim_all : ∀ z : ℝ, IsMinOn ((0 : ℝ →L[ℝ] ℝ).erealTikhonovFunctional (1 : ℝ) 0 R) univ z :=
    fun z ↦ isMinOn_iff.mpr fun w _ ↦ by
      simp [ContinuousLinearMap.erealTikhonovFunctional_zero_param]
  exact ⟨hsc, hnn, hbot, hdom, hlsc, hcoerc, hB_lim, hmin_n, hno_lim, hlim_all⟩

end Theorem23Counterexample

section Remark310Counterexample

/-- Bounded open square `(-1, 1) × (-1, 1) ⊂ ℝ^2` used for the `β = 0` counterexample. -/
def betaZeroDomain : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨TauCeti.normalCylinder 1 1, TauCeti.isOpen_normalCylinder 1 1⟩

private theorem betaZeroDomain_coe :
    (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))) = TauCeti.normalCylinder 1 1 :=
  rfl

attribute [local irreducible] betaZeroDomain

private theorem betaZeroDomain_volume_lt_top :
    volume (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))) < ⊤ := by
  rw [betaZeroDomain_coe]
  exact (TauCeti.isBounded_normalCylinder 1 1).measure_lt_top

private instance instFactBetaZeroDomainVolumeLtTop :
    Fact (volume (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))) < ⊤) :=
  ⟨betaZeroDomain_volume_lt_top⟩

/-- Constant reference parameter `f ≡ 1` in `W^{1,2}(betaZeroDomain)`. -/
noncomputable def betaZeroRef : TauCeti.W1p volume betaZeroDomain 2 :=
  TauCeti.W1p.const 1

/-- Normalized constant unit vector `x₁ ∈ L^2(betaZeroDomain)`. -/
noncomputable def betaZeroUnit :
    Lp ℝ 2 (volume.restrict (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ)))) :=
  ‖TauCeti.W1p.value betaZeroRef‖⁻¹ • TauCeti.W1p.value betaZeroRef

/-- Rank-one bounded bilinear operator `T(g)(x) = ⟪g, betaZeroUnit⟫_ℝ • x` on `L^2`. -/
noncomputable def betaZeroOp :
    Lp ℝ 2 (volume.restrict (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ)))) →L[ℝ]
        Lp ℝ 2 (volume.restrict (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))))) :=
  (innerSL ℝ betaZeroUnit).smulRight
    (ContinuousLinearMap.id ℝ
      (Lp ℝ 2 (volume.restrict (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))))))

/-- Strongly convex shifted quadratic penalty `R(x) = (1 / 2) * ‖x - betaZeroUnit‖ ^ 2`. -/
noncomputable def betaZeroPenalty
    (x : Lp ℝ 2 (volume.restrict (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))))) : EReal :=
  (((1 / 2 : ℝ) * ‖x - betaZeroUnit‖ ^ 2 : ℝ) : EReal)

private lemma isStronglyConvexWith_shiftedHalfNormSq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x₁ : H) :
    VariationalAnalysis.IsStronglyConvexWith 1
      (fun x : H ↦ (((1 / 2 : ℝ) * ‖x - x₁‖ ^ 2 : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff_forall_comb (fun _ ↦ EReal.coe_ne_bot _)]
  intro u v _ _ a b ha hb hab
  simp only [EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlin : (a • u + b • v) - x₁ = a • (u - x₁) + b • (v - x₁) := by
    calc (a • u + b • v) - x₁ = a • u + b • v - (a + b) • x₁ := by rw [hab, one_smul]
      _ = a • (u - x₁) + b • (v - x₁) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hinner_id : ⟪a • (u - x₁), b • (v - x₁)⟫_ℝ = (a * b) * ⟪u - x₁, v - x₁⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hnorm_add :
      ‖a • (u - x₁) + b • (v - x₁)‖ ^ 2 =
        a ^ 2 * ‖u - x₁‖ ^ 2 + 2 * (a * b) * ⟪u - x₁, v - x₁⟫_ℝ + b ^ 2 * ‖v - x₁‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, mul_pow, mul_pow, hinner_id]
    ring
  have hnorm_uv : ‖u - v‖ ^ 2 = ‖u - x₁‖ ^ 2 - 2 * ⟪u - x₁, v - x₁⟫_ℝ + ‖v - x₁‖ ^ 2 := by
    have huv : u - v = (u - x₁) - (v - x₁) := by abel
    rw [huv, norm_sub_sq_real]
  have ha1 : a * (1 - a) = a * b := by
    have : 1 - a = b := by linarith
    rw [this]
  have hb1 : b * (1 - b) = a * b := by
    have : 1 - b = a := by linarith
    rw [this, mul_comm]
  have hid : a * ‖u - x₁‖ ^ 2 + b * ‖v - x₁‖ ^ 2 =
      ‖a • (u - x₁) + b • (v - x₁)‖ ^ 2 + (a * b) * ‖u - v‖ ^ 2 := by
    calc a * ‖u - x₁‖ ^ 2 + b * ‖v - x₁‖ ^ 2
        = a ^ 2 * ‖u - x₁‖ ^ 2 + b ^ 2 * ‖v - x₁‖ ^ 2 +
            (a * (1 - a)) * ‖u - x₁‖ ^ 2 + (b * (1 - b)) * ‖v - x₁‖ ^ 2 := by ring
      _ = a ^ 2 * ‖u - x₁‖ ^ 2 + b ^ 2 * ‖v - x₁‖ ^ 2 +
            (a * b) * ‖u - x₁‖ ^ 2 + (a * b) * ‖v - x₁‖ ^ 2 := by rw [ha1, hb1]
      _ = (a ^ 2 * ‖u - x₁‖ ^ 2 + 2 * (a * b) * ⟪u - x₁, v - x₁⟫_ℝ + b ^ 2 * ‖v - x₁‖ ^ 2) +
            (a * b) * (‖u - x₁‖ ^ 2 - 2 * ⟪u - x₁, v - x₁⟫_ℝ + ‖v - x₁‖ ^ 2) := by ring
      _ = ‖a • (u - x₁) + b • (v - x₁)‖ ^ 2 + (a * b) * ‖u - v‖ ^ 2 := by
          rw [hnorm_add, hnorm_uv]
  rw [hlin]
  linarith

private lemma isMinOn_smulId_shiftedQuad
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x₁ : H) (hx₁ : ‖x₁‖ = 1) (c : ℝ) :
    IsMinOn ((c • ContinuousLinearMap.id ℝ H).erealTikhonovFunctional (0 : H) 1
      (fun x : H ↦ (((1 / 2 : ℝ) * ‖x - x₁‖ ^ 2 : ℝ) : EReal))) univ
      ((1 / (c ^ 2 + 1)) • x₁) := by
  have hc_pos : 0 < c ^ 2 + 1 := by positivity
  refine isMinOn_iff.mpr fun z _ ↦ ?_
  rw [ContinuousLinearMap.erealTikhonovFunctional_def,
    ContinuousLinearMap.erealTikhonovFunctional_def,
    EReal.coe_one, one_mul, one_mul, sub_zero, sub_zero, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  have hnorm1 : ‖c • ((1 / (c ^ 2 + 1)) • x₁)‖ ^ 2 = c ^ 2 / (c ^ 2 + 1) ^ 2 := by
    rw [smul_smul, norm_smul, hx₁, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, one_pow]
    ring
  have hnorm2 : ‖(1 / (c ^ 2 + 1)) • x₁ - x₁‖ ^ 2 = c ^ 4 / (c ^ 2 + 1) ^ 2 := by
    have hsub : (1 / (c ^ 2 + 1)) • x₁ - x₁ = (-c ^ 2 / (c ^ 2 + 1)) • x₁ := by
      calc (1 / (c ^ 2 + 1)) • x₁ - x₁
          = (1 / (c ^ 2 + 1)) • x₁ - (1 : ℝ) • x₁ := by rw [one_smul]
        _ = (1 / (c ^ 2 + 1) - 1) • x₁ := (sub_smul _ _ _).symm
        _ = (-c ^ 2 / (c ^ 2 + 1)) • x₁ := by congr 1; field_simp [hc_pos.ne']; ring
    rw [hsub, norm_smul, hx₁, mul_one, Real.norm_eq_abs, sq_abs, div_pow]
    ring
  have hnormz : ‖c • z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnormzx : ‖z - x₁‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, x₁⟫_ℝ + 1 := by
    rw [norm_sub_sq_real, hx₁, one_pow]
  have hdiff :
      (1 / 2 : ℝ) * (c ^ 2 * ‖z‖ ^ 2) + (1 / 2 : ℝ) * (‖z‖ ^ 2 - 2 * ⟪z, x₁⟫_ℝ + 1) -
        ((1 / 2 : ℝ) * (c ^ 2 / (c ^ 2 + 1) ^ 2) + (1 / 2 : ℝ) * (c ^ 4 / (c ^ 2 + 1) ^ 2)) =
        ((c ^ 2 + 1) / 2) * ‖z - (1 / (c ^ 2 + 1)) • x₁‖ ^ 2 := by
    have hexp :
        ‖z - (1 / (c ^ 2 + 1)) • x₁‖ ^ 2 =
          ‖z‖ ^ 2 - 2 * (1 / (c ^ 2 + 1)) * ⟪z, x₁⟫_ℝ + 1 / (c ^ 2 + 1) ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hx₁, mul_one,
        Real.norm_eq_abs, sq_abs, div_pow, one_pow]
      ring
    rw [hexp]
    field_simp [hc_pos.ne']
    ring
  rw [hnorm1, hnorm2, hnormz, hnormzx]
  have hsq_nn : 0 ≤ ((c ^ 2 + 1) / 2) * ‖z - (1 / (c ^ 2 + 1)) • x₁‖ ^ 2 := by positivity
  linarith

private lemma isWeakSeqLowerSemicontinuous_shiftedHalfNormSq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x₁ : H) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun x : H ↦ (((1 / 2 : ℝ) * ‖x - x₁‖ ^ 2 : ℝ) : EReal)) := by
  have hsc := isStronglyConvexWith_shiftedHalfNormSq x₁
  have hbot : ∀ z : H, (((1 / 2 : ℝ) * ‖z - x₁‖ ^ 2 : ℝ) : EReal) ≠ ⊥ :=
    fun _ ↦ EReal.coe_ne_bot _
  have hconv_real : ConvexOn ℝ univ (fun z : H ↦ (1 / 2 : ℝ) * ‖z - x₁‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hcomb := (VariationalAnalysis.isStronglyConvexWith_iff_forall_comb hbot).mp hsc
      (x := u) (y := v) (EReal.coe_ne_top _) (EReal.coe_ne_top _) ha hb hab
    simp only [EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff, smul_eq_mul] at hcomb ⊢
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * 1 * a * b * ‖u - v‖ ^ 2 := by positivity
    linarith
  have hcont_real : Continuous fun z : H ↦ (1 / 2 : ℝ) * ‖z - x₁‖ ^ 2 := by fun_prop
  exact TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
    hconv_real.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (hcont_real.lowerSemicontinuous.lowerSemicontinuousOn univ)

private lemma isNormCoercive_shiftedHalfNormSq
    {H : Type*} [NormedAddCommGroup H] (x₁ : H) (hx₁ : ‖x₁‖ = 1) :
    TauCeti.IsNormCoercive (fun x : H ↦ (((1 / 2 : ℝ) * ‖x - x₁‖ ^ 2 : ℝ) : EReal)) := by
  refine TauCeti.isNormCoercive_of_rpow_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 : ℝ) ≤ 2) (β := 1) fun z ↦ ?_
  rw [Real.rpow_two, EReal.coe_le_coe_iff]
  have htri : ‖z‖ ≤ ‖z - x₁‖ + ‖x₁‖ := by simpa using norm_add_le (z - x₁) x₁
  rw [hx₁] at htri
  have hsq_tri : ‖z‖ ^ 2 ≤ (‖z - x₁‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) htri 2
  nlinarith [sq_nonneg (‖z - x₁‖ - 1)]

private lemma betaZero_asymptotic_lt {a₀ : ℝ} (ha₀_pos : 0 < a₀) (c₀ : ℝ) :
    ∃ n : ℕ, (1 / 2 : ℝ) * (a₀ / (((n : ℝ) * a₀) ^ 2 + 1)) ^ 2 <
      (1 / 2 : ℝ) * (a₀ / (c₀ ^ 2 + 1)) ^ 2 := by
  have hc₀_pos : 0 < c₀ ^ 2 + 1 := by positivity
  have hobj₀_pos : 0 < (1 / 2 : ℝ) * (a₀ / (c₀ ^ 2 + 1)) ^ 2 := by positivity
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (a₀ / Real.sqrt (2 * ((1 / 2 : ℝ) * (a₀ / (c₀ ^ 2 + 1)) ^ 2)) / a₀)
  refine ⟨n, ?_⟩
  have hden_n : 0 < ((n : ℝ) * a₀) ^ 2 + 1 := by positivity
  have hna₀ : a₀ / Real.sqrt (2 * ((1 / 2 : ℝ) * (a₀ / (c₀ ^ 2 + 1)) ^ 2)) < (n : ℝ) * a₀ := by
    have hmul := mul_lt_mul_of_pos_right hn ha₀_pos
    rwa [div_mul_cancel₀ _ ha₀_pos.ne'] at hmul
  have h1 : a₀ / (((n : ℝ) * a₀) ^ 2 + 1) < a₀ / (c₀ ^ 2 + 1) := by
    rw [div_lt_div_iff₀ hden_n hc₀_pos]
    have hsq1 : (a₀ / Real.sqrt (2 * ((1 / 2 : ℝ) * (a₀ / (c₀ ^ 2 + 1)) ^ 2))) ^ 2 <
        ((n : ℝ) * a₀) ^ 2 :=
      pow_lt_pow_left₀ hna₀ (by positivity) two_ne_zero
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq1
    have hsimp : a₀ ^ 2 / (2 * ((1 / 2 : ℝ) * (a₀ / (c₀ ^ 2 + 1)) ^ 2)) = (c₀ ^ 2 + 1) ^ 2 := by
      field_simp [ha₀_pos.ne', hc₀_pos.ne']
    rw [hsimp] at hsq1
    have hc₀_le : c₀ ^ 2 + 1 ≤ (c₀ ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg c₀]
    nlinarith
  have hsq_lt : (a₀ / (((n : ℝ) * a₀) ^ 2 + 1)) ^ 2 < (a₀ / (c₀ ^ 2 + 1)) ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  linarith

private lemma betaZero_inner_min
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x₁ : H) (hx₁ : ‖x₁‖ = 1)
    (T : H →L[ℝ] (H →L[ℝ] H)) (hT : ∀ g x, T g x = ⟪x₁, g⟫_ℝ • x) (g : H) :
    IsMinOn ((T g).erealTikhonovFunctional 0 1
      (fun x : H ↦ (((1 / 2 : ℝ) * ‖x - x₁‖ ^ 2 : ℝ) : EReal))) univ
      ((1 / (⟪g, x₁⟫_ℝ ^ 2 + 1)) • x₁) := by
  have hop_eq : T g = ⟪g, x₁⟫_ℝ • ContinuousLinearMap.id ℝ H := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [hT, real_inner_comm]
    rfl
  rw [hop_eq]
  exact isMinOn_smulId_shiftedQuad x₁ hx₁ ⟪g, x₁⟫_ℝ

private lemma betaZero_hilbert_contradiction
    {W H : Type*} [NormedAddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (val : W → H) (hval_smul : ∀ (c : ℝ) (g : W), val (c • g) = c • val g)
    (f : W) (hf_ne : val f ≠ 0)
    (x₁ : H) (hx₁ : x₁ = ‖val f‖⁻¹ • val f)
    (T : H →L[ℝ] (H →L[ℝ] H)) (hT : ∀ g x, T g x = ⟪x₁, g⟫_ℝ • x)
    (R : H → EReal) (hR : ∀ x, R x = (((1 / 2 : ℝ) * ‖x - x₁‖ ^ 2 : ℝ) : EReal)) :
    VariationalAnalysis.IsStronglyConvexWith 1 R ∧
      (∀ z, 0 ≤ R z) ∧ (∀ z, R z ≠ ⊥) ∧ (∃ z₁, R z₁ ≠ ⊤) ∧
      TauCeti.IsWeakSeqLowerSemicontinuous R ∧
      TauCeti.IsNormCoercive R ∧
      ¬ ∃ (g₀ : W) (x₀ : H),
        IsMinOn ((T (val g₀)).erealTikhonovFunctional 0 1 R) univ x₀ ∧
          ∀ (g' : W) (x' : H),
            IsMinOn ((T (val g')).erealTikhonovFunctional 0 1 R) univ x' →
              (1 / 2 : ℝ) * ‖T (val f) x₀ - 0‖ ^ 2 + 0 * ‖f - g₀‖ ^ 2 ≤
                (1 / 2 : ℝ) * ‖T (val f) x' - 0‖ ^ 2 + 0 * ‖f - g'‖ ^ 2 := by
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [hx₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf_ne)]
  have hx₁_f : ⟪val f, x₁⟫_ℝ = ‖val f‖ := by
    rw [hx₁, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hf_ne]
  have hR_eq : R = fun x ↦ (((1 / 2 : ℝ) * ‖x - x₁‖ ^ 2 : ℝ) : EReal) := funext hR
  have hsc : VariationalAnalysis.IsStronglyConvexWith 1 R :=
    hR_eq ▸ isStronglyConvexWith_shiftedHalfNormSq x₁
  have hbot : ∀ z, R z ≠ ⊥ := fun z ↦ by rw [hR]; exact EReal.coe_ne_bot _
  have hdom : ∃ z₁, R z₁ ≠ ⊤ := ⟨x₁, by rw [hR]; exact EReal.coe_ne_top _⟩
  have hlsc : TauCeti.IsWeakSeqLowerSemicontinuous R :=
    hR_eq ▸ isWeakSeqLowerSemicontinuous_shiftedHalfNormSq x₁
  have hcoerc : TauCeti.IsNormCoercive R :=
    hR_eq ▸ isNormCoercive_shiftedHalfNormSq x₁ hx₁_norm
  refine ⟨hsc, fun z ↦ by rw [hR]; exact EReal.coe_nonneg.mpr (by positivity),
    hbot, hdom, hlsc, hcoerc, ?_⟩
  have hinner_min (g : W) :
      IsMinOn ((T (val g)).erealTikhonovFunctional 0 1 R)
        univ ((1 / (⟪val g, x₁⟫_ℝ ^ 2 + 1)) • x₁) := by
    rw [hR_eq]
    exact betaZero_inner_min x₁ hx₁_norm T hT (val g)
  rintro ⟨g₀, x₀, hmin_in, houter⟩
  set c₀ : ℝ := ⟪val g₀, x₁⟫_ℝ
  have hx₀_eq : x₀ = (1 / (c₀ ^ 2 + 1)) • x₁ :=
    (T (val g₀)).erealTikhonovMinimizer_eq 0 zero_lt_one zero_lt_one
      hsc hlsc hcoerc hbot hdom hmin_in |>.trans
      ((T (val g₀)).erealTikhonovMinimizer_eq 0 zero_lt_one zero_lt_one
        hsc hlsc hcoerc hbot hdom (hinner_min g₀)).symm
  set a₀ : ℝ := ‖val f‖
  have ha₀_pos : 0 < a₀ := norm_pos_iff.mpr hf_ne
  have hobj₀ :
      (1 / 2 : ℝ) * ‖T (val f) x₀ - 0‖ ^ 2 + 0 * ‖f - g₀‖ ^ 2 =
        (1 / 2 : ℝ) * (a₀ / (c₀ ^ 2 + 1)) ^ 2 := by
    rw [zero_mul, add_zero, sub_zero, hx₀_eq, hT, real_inner_comm, hx₁_f,
      smul_smul, norm_smul, hx₁_norm, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨n, hn_lt⟩ := betaZero_asymptotic_lt ha₀_pos c₀
  let gn : W := (n : ℝ) • f
  have hcn : ⟪val gn, x₁⟫_ℝ = (n : ℝ) * a₀ := by
    dsimp only [gn, a₀]
    rw [hval_smul, real_inner_smul_left, hx₁_f]
  have hle_n :=
    houter gn ((1 / (⟪val gn, x₁⟫_ℝ ^ 2 + 1)) • x₁) (hinner_min gn)
  rw [hobj₀, zero_mul, add_zero, sub_zero] at hle_n
  have hobj_n :
      (1 / 2 : ℝ) * ‖T (val f) ((1 / (⟪val gn, x₁⟫_ℝ ^ 2 + 1)) • x₁)‖ ^ 2 =
        (1 / 2 : ℝ) * (a₀ / (((n : ℝ) * a₀) ^ 2 + 1)) ^ 2 := by
    rw [hT, real_inner_comm, hx₁_f, hcn, smul_smul, norm_smul, hx₁_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [hobj_n] at hle_n
  linarith

private lemma w1p_const_one_value_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens (WithLp 2 (ℝ × E)))
    (hvol_pos : 0 < volume (Ω : Set (WithLp 2 (ℝ × E))))
    [Fact (volume (Ω : Set (WithLp 2 (ℝ × E))) < ⊤)]
    (f : TauCeti.W1p volume Ω 2) (hf : f = TauCeti.W1p.const 1) :
    TauCeti.W1p.value f ≠ 0 := by
  have hne_restrict : NeZero (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    ⟨fun h ↦ hvol_pos.ne' (by
      have h0 := congrArg (fun μ ↦ μ univ) h
      rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter, FunLike.coe_zero,
        Pi.zero_apply] at h0)⟩
  rw [hf, TauCeti.W1p.value_const (mu := volume) (Omega := Ω) 1]
  intro hzero
  have hae1 :
      (Lp.const (2 : ℝ≥0∞) (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (1 : ℝ) :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        fun _ ↦ (1 : ℝ) :=
    Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (1 : ℝ)
  have hae0 :
      (Lp.const (2 : ℝ≥0∞) (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (1 : ℝ) :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        0 := by
    rw [hzero]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨y, hy⟩ := (hae1.symm.trans hae0).exists
  exact one_ne_zero hy

private lemma not_exists_isParamADPBetaSolution_beta_zero_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens (WithLp 2 (ℝ × E)))
    (hvol_pos : 0 < volume (Ω : Set (WithLp 2 (ℝ × E))))
    [Fact (volume (Ω : Set (WithLp 2 (ℝ × E))) < ⊤)]
    (f : TauCeti.W1p volume Ω 2) (hf : f = TauCeti.W1p.const 1)
    (x₁ : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hx₁ : x₁ = ‖TauCeti.W1p.value f‖⁻¹ • TauCeti.W1p.value f)
    (T : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))))
    (hT : ∀ g x, T g x = ⟪x₁, g⟫_ℝ • x)
    (R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal)
    (hR : ∀ x, R x = (((1 / 2 : ℝ) * ‖x - x₁‖ ^ 2 : ℝ) : EReal)) :
    VariationalAnalysis.IsStronglyConvexWith 1 R ∧
      (∀ z, 0 ≤ R z) ∧ (∀ z, R z ≠ ⊥) ∧ (∃ z₁, R z₁ ≠ ⊤) ∧
      TauCeti.IsWeakSeqLowerSemicontinuous R ∧
      TauCeti.IsNormCoercive R ∧
      ¬ ∃ (g₀ : TauCeti.W1p volume Ω 2)
        (x₀ : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))),
        IsParamADPBetaSolution T f 0 1 0 R g₀ x₀ := by
  have hf_ne : TauCeti.W1p.value f ≠ 0 := w1p_const_one_value_ne_zero Ω hvol_pos f hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    betaZero_hilbert_contradiction TauCeti.W1p.value
      (fun c g ↦ by rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply])
      f hf_ne x₁ hx₁ T hT R hR
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  rintro ⟨g₀, x₀, hsol⟩
  exact h7 ⟨g₀, x₀, isParamADPBetaSolution_iff.mp hsol⟩

/-- **Counterexample to Remark 3.10 at `β = 0`**:
on the nonempty bounded open square `Ω = (-1, 1) × (-1, 1) ⊂ ℝ^2` with `p = 2`, `α = 1`, `β = 0`,
`yδ = 0`, `f = W1p.const 1`, strongly convex (`m = 1`), nonnegative, proper, sequentially weakly
lower semicontinuous, norm-coercive penalty `R(x) = (1 / 2) * ‖x - x₁‖ ^ 2`, and bounded
bilinear operator `T(g)(x) = ⟪g, x₁⟫_ℝ • x`, the outer objective is strictly positive for all
`g ∈ W^{1,2}(Ω)` yet has infimum `0` along `g_n = n • f`, so no parametrized `ADP-β` solution
exists. -/
theorem not_exists_isParamADPBetaSolution_beta_zero :
    IsBounded (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))) ∧
      (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))).Nonempty ∧
      VariationalAnalysis.IsStronglyConvexWith 1 betaZeroPenalty ∧
      (∀ z, 0 ≤ betaZeroPenalty z) ∧ (∀ z, betaZeroPenalty z ≠ ⊥) ∧
      (∃ z₁, betaZeroPenalty z₁ ≠ ⊤) ∧
      TauCeti.IsWeakSeqLowerSemicontinuous betaZeroPenalty ∧
      TauCeti.IsNormCoercive betaZeroPenalty ∧
      ¬ ∃ (g₀ : TauCeti.W1p volume betaZeroDomain 2)
        (x₀ : Lp ℝ 2 (volume.restrict (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))))),
        IsParamADPBetaSolution betaZeroOp betaZeroRef 0 1 0 betaZeroPenalty g₀ x₀ := by
  have hvol_pos : 0 < volume (betaZeroDomain : Set (WithLp 2 (ℝ × ℝ))) := by
    rw [betaZeroDomain_coe]
    exact (TauCeti.isOpen_normalCylinder 1 1).measure_pos volume
      ⟨0, TauCeti.zero_mem_normalCylinder zero_lt_one zero_lt_one⟩
  refine ⟨?_, ?_, not_exists_isParamADPBetaSolution_beta_zero_aux betaZeroDomain hvol_pos
    betaZeroRef rfl betaZeroUnit rfl betaZeroOp
    (fun _ _ ↦ rfl) betaZeroPenalty (fun _ ↦ rfl)⟩
  · rw [betaZeroDomain_coe]
    exact TauCeti.isBounded_normalCylinder 1 1
  · rw [betaZeroDomain_coe]
    exact ⟨0, TauCeti.zero_mem_normalCylinder zero_lt_one zero_lt_one⟩

end Remark310Counterexample

end Papers.arxiv_2205_06493
