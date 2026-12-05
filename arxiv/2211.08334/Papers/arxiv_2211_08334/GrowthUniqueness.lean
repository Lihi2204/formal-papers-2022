module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08334.DistributionMatrix
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Taylor
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Scalar Extension, Growth Order $o(\log_p)$, and Uniqueness of Distributions

This module formalizes scalar extension of locally analytic distributions and the $o(\log_p)$
uniqueness theorem used in Section 4 of Florian Sprung's `arXiv:2211.08334`:
- scalar extension `extendDistribution` and `matrixExtendDistribution` along an isometric normed
  field extension $L / K$, commuting with the Amice--Mahler transform and ball evaluations;
- the growth condition `IsLittleOLogP` ($\|\mu\|_h / p^h \to 0$) and its Gauss-norm
  characterization at the Amice radii $r_h$;
- divisibility by $(X + 1)^{p^n} - 1$ inside `PowerSeries.OnOpenDisc.subring K 1` and Gauss-norm
  estimates at $r_0$ and $r_{h+1}$;
- uniqueness of $o(\log_p)$ distributions from their ball evaluations $\mu(b + p^n \mathbb{Z}_p)$.

## Main declarations

- `Papers.«arxiv-2211.08334».extendDistribution` and
  `Papers.«arxiv-2211.08334».matrixExtendDistribution`: scalar extension of distributions and
  distribution matrices along a normed field extension $L / K$.
- `Papers.«arxiv-2211.08334».IsLittleOLogP` and
  `Papers.«arxiv-2211.08334».isLittleOLogP_iff_tendsto_gaussNorm`: growth order $o(\log_p)$ and
  its Gauss-norm characterization.
- `Papers.«arxiv-2211.08334».exists_mul_X_add_one_pow_sub_one_of_evalAt_eq_zero`: open-unit-disc
  divisibility by $(X + 1)^{p^n} - 1$.
- `Papers.«arxiv-2211.08334».eq_of_isLittleOLogP_of_forall_evalBall_eq`: uniqueness of
  $o(\log_p)$ distributions from ball evaluations.

## Source correspondence

- Section 4 (`arXiv:2211.08334`, p. 3): characterization of $o(\log_p)$ distributions and their
  matrices from evaluations on $b + p^n \mathbb{Z}_p$ (citing Sprung [ant, Proposition 4.20]).
-/

public section

open Filter Polynomial
open scoped Topology ZeroAtInfty

namespace Papers.arxiv_2211_08334

/-! ### Scalar extension of distributions along `[NormedAlgebra K L]` -/

section ScalarExtension

private lemma gaussNorm_map_algebraMap {R : Type*} [NontriviallyNormedField R]
    (L : Type*) [NontriviallyNormedField L] [NormedAlgebra R L]
    (F : PowerSeries R) (r : ℝ) :
    (F.map (algebraMap R L)).gaussNorm norm r = F.gaussNorm norm r := by
  simp only [PowerSeries.gaussNorm_eq, PowerSeries.coeff_map, norm_algebraMap']

/-- Mapping a power series on the open unit disc of $K$ along `algebraMap K L` preserves
convergence on the open unit disc. -/
theorem onOpenDisc_map_algebraMap {K : Type*} [NontriviallyNormedField K]
    {L : Type*} [NontriviallyNormedField L] [NormedAlgebra K L]
    {F : PowerSeries K} (hF : F.OnOpenDisc 1) :
    (F.map (algebraMap K L)).OnOpenDisc 1 :=
  hF.map (algebraMap K L) (C := 1) fun x ↦ by simp [norm_algebraMap']

/-- Scalar extension of a locally analytic distribution $\mu$ from $K$ to a normed extension $L$
via its Amice--Mahler transform. -/
noncomputable def extendDistribution {p : ℕ} [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    (L : Type*) [NontriviallyNormedField L] [Algebra ℤ_[p] L]
    [IsBoundedSMul ℤ_[p] L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    (μ : TauCeti.LocallyAnalyticDistribution p K) :
    TauCeti.LocallyAnalyticDistribution p L :=
  TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p
    (onOpenDisc_map_algebraMap (L := L)
      (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ))

/-- Entrywise scalar extension of a matrix of locally analytic distributions from $K$ to $L$. -/
noncomputable def matrixExtendDistribution {p : ℕ} [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    (L : Type*) [NontriviallyNormedField L] [Algebra ℤ_[p] L] [IsBoundedSMul ℤ_[p] L]
    [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    {ι κ : Type*} (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) :
    Matrix ι κ (TauCeti.LocallyAnalyticDistribution p L) :=
  Matrix.of fun i j ↦ extendDistribution L (μ i j)

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
  {L : Type*} [NontriviallyNormedField L] [Algebra ℤ_[p] L] [IsBoundedSMul ℤ_[p] L]
  [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]

/-- The Amice--Mahler transform of `extendDistribution L μ` is `(amiceTransform μ).map` along
`algebraMap K L`. -/
@[simp]
theorem amiceTransform_extendDistribution (μ : TauCeti.LocallyAnalyticDistribution p K) :
    TauCeti.LocallyAnalyticDistribution.amiceTransform (extendDistribution L μ) =
      (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).map (algebraMap K L) :=
  TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc p _

omit [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L] in
private theorem algebraMap_padicInt_smul (r : ℤ_[p]) (x : K) :
    algebraMap K L (r • x) = r • algebraMap K L x := by
  have hcontK : Continuous (algebraMap ℤ_[p] K) := by
    have hfun : (algebraMap ℤ_[p] K : ℤ_[p] → K) = fun z ↦ z • (1 : K) := by
      ext z; exact Algebra.algebraMap_eq_smul_one z
    rw [hfun]
    exact continuous_id.smul continuous_const
  have hcontL : Continuous (algebraMap ℤ_[p] L) := by
    have hfun : (algebraMap ℤ_[p] L : ℤ_[p] → L) = fun z ↦ z • (1 : L) := by
      ext z; exact Algebra.algebraMap_eq_smul_one z
    rw [hfun]
    exact continuous_id.smul continuous_const
  have heq : (fun z : ℤ_[p] ↦ algebraMap K L (algebraMap ℤ_[p] K z)) = algebraMap ℤ_[p] L := by
    refine PadicInt.denseRange_natCast.equalizer
      ((continuous_algebraMap K L).comp hcontK) hcontL ?_
    ext m
    simp
  rw [Algebra.smul_def, map_mul, congrFun heq r, ← Algebra.smul_def]

/-- Scalar extension commutes with ball evaluation:
$(\mu_L)(b + p^n \mathbb{Z}_p) = \mathrm{algebraMap}_{K, L}(\mu(b + p^n \mathbb{Z}_p))$. -/
theorem evalBall_extendDistribution (μ : TauCeti.LocallyAnalyticDistribution p K)
    (b : ℤ_[p]) (n : ℕ) :
    evalBall (extendDistribution L μ) b n = algebraMap K L (evalBall μ b n) := by
  let vK : C₀(ℕ, K) :=
    (TauCeti.AnalyticStage.amiceEquiv p n K (E := K)).symm (ballStageIndicator p K b n)
  have hvK_map : TauCeti.AnalyticStage.amiceMap p n K vK = ballStageIndicator p K b n := by
    rw [← TauCeti.AnalyticStage.amiceEquiv_apply]
    exact (TauCeti.AnalyticStage.amiceEquiv p n K (E := K)).apply_symm_apply _
  let vL : C₀(ℕ, L) :=
    ZeroAtInftyContinuousMap.mkOfDiscrete (fun m ↦ algebraMap K L (vK m)) <| by
      have h0 := ((continuous_algebraMap K L).tendsto 0).comp vK.tendsto_cofinite
      rwa [map_zero] at h0
  have hvL_map : TauCeti.AnalyticStage.amiceMap p n L vL = ballStageIndicator p L b n := by
    ext i
    have hK_i := TauCeti.AnalyticStage.hasSum_amiceMap_apply K vK i
    rw [hvK_map, ballStageIndicator_apply] at hK_i
    have hK_push : HasSum
        (fun m ↦ (TauCeti.amicePolynomial p n m (i.1.val : ℤ_[p])).coeff i.2 • vL m)
        (ballStageIndicator p L b n i) := by
      have hm := hK_i.map (algebraMap K L) (continuous_algebraMap K L)
      rw [ballStageIndicator_apply]
      have hite : algebraMap K L (if i = (PadicInt.toZModPow n b, 0) then (1 : K) else 0) =
          if i = (PadicInt.toZModPow n b, 0) then (1 : L) else 0 := by
        split_ifs <;> simp
      rw [← hite]
      exact hm.congr_fun fun m ↦ by
        rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
        exact (algebraMap_padicInt_smul (p := p) (L := L) _ (vK m)).symm
    exact (TauCeti.AnalyticStage.hasSum_amiceMap_apply L vL i).unique hK_push
  have hsumK : HasSum
      (fun m ↦ (Nat.factorial (m / p ^ n) : K) * vK m *
        (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff m)
      (evalBall μ b n) := by
    rw [evalBall_eq_stage, ← hvK_map]
    refine ((TauCeti.LocallyAnalyticDistribution.stage n μ).hasSum
      (TauCeti.AnalyticStage.hasSum_amiceMap K vK)).congr_fun fun m ↦ ?_
    rw [TauCeti.LocallyAnalyticDistribution.stage_amiceTerm]
  have hsumL : HasSum
      (fun m ↦ (Nat.factorial (m / p ^ n) : L) * vL m *
        (TauCeti.LocallyAnalyticDistribution.amiceTransform (extendDistribution L μ)).coeff m)
      (evalBall (extendDistribution L μ) b n) := by
    rw [evalBall_eq_stage, ← hvL_map]
    refine ((TauCeti.LocallyAnalyticDistribution.stage n (extendDistribution L μ)).hasSum
      (TauCeti.AnalyticStage.hasSum_amiceMap L vL)).congr_fun fun m ↦ ?_
    rw [TauCeti.LocallyAnalyticDistribution.stage_amiceTerm]
  have hsumK_push : HasSum
      (fun m ↦ (Nat.factorial (m / p ^ n) : L) * vL m *
        (TauCeti.LocallyAnalyticDistribution.amiceTransform (extendDistribution L μ)).coeff m)
      (algebraMap K L (evalBall μ b n)) := by
    refine (hsumK.map (algebraMap K L) (continuous_algebraMap K L)).congr_fun fun m ↦ ?_
    simp [vL, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, amiceTransform_extendDistribution]
  exact hsumL.unique hsumK_push

/-- Entrywise formula for `matrixExtendDistribution`. -/
@[simp]
theorem matrixExtendDistribution_apply {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) (i : ι) (j : κ) :
    matrixExtendDistribution L μ i j = extendDistribution L (μ i j) := by
  rfl

/-- Amice--Mahler transform of `matrixExtendDistribution` maps each series entrywise by
`algebraMap K L`. -/
@[simp]
theorem matrixAmiceTransform_matrixExtendDistribution {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) :
    matrixAmiceTransform (matrixExtendDistribution L μ) =
      (matrixAmiceTransform μ).map (PowerSeries.map (algebraMap K L)) := by
  ext i j
  simp

/-- Entrywise ball evaluation of `matrixExtendDistribution`. -/
theorem matrixEvalBall_matrixExtendDistribution {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) (b : ℤ_[p]) (n : ℕ) :
    matrixEvalBall (matrixExtendDistribution L μ) b n =
      (matrixEvalBall μ b n).map (algebraMap K L) := by
  ext i j
  rw [matrixEvalBall_apply, Matrix.map_apply, matrixExtendDistribution_apply,
    matrixEvalBall_apply, evalBall_extendDistribution (L := L)]

end ScalarExtension

/-! ### Growth order $o(\log_p)$ -/

section GrowthOrder

variable {p : ℕ} [hp : Fact p.Prime]
  {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

/-- A locally analytic distribution $\mu$ has growth order $o(\log_p)$ when its stage-$h$
seminorm satisfies $\|\mu\|_h / p^h \to 0$ as $h \to \infty$. -/
def IsLittleOLogP (μ : TauCeti.LocallyAnalyticDistribution p K) : Prop :=
  Tendsto (fun h : ℕ ↦ TauCeti.LocallyAnalyticDistribution.stageSeminorm h μ / (p : ℝ) ^ h)
    atTop (𝓝 0)

/-- Unfolding lemma for `IsLittleOLogP`. -/
@[simp]
theorem isLittleOLogP_iff {μ : TauCeti.LocallyAnalyticDistribution p K} :
    IsLittleOLogP μ ↔
      Tendsto (fun h : ℕ ↦ TauCeti.LocallyAnalyticDistribution.stageSeminorm h μ / (p : ℝ) ^ h)
        atTop (𝓝 0) := by
  rfl

/-- The zero distribution has growth order $o(\log_p)$. -/
theorem isLittleOLogP_zero :
    IsLittleOLogP (0 : TauCeti.LocallyAnalyticDistribution p K) := by
  simp [IsLittleOLogP]

/-- Growth order $o(\log_p)$ is closed under addition. -/
theorem IsLittleOLogP.add {μ ν : TauCeti.LocallyAnalyticDistribution p K}
    (hμ : IsLittleOLogP μ) (hν : IsLittleOLogP ν) :
    IsLittleOLogP (μ + ν) := by
  rw [isLittleOLogP_iff] at hμ hν ⊢
  have hsum : Tendsto (fun h : ℕ ↦
      TauCeti.LocallyAnalyticDistribution.stageSeminorm h μ / (p : ℝ) ^ h +
        TauCeti.LocallyAnalyticDistribution.stageSeminorm h ν / (p : ℝ) ^ h)
      atTop (𝓝 0) := by
    simpa using hμ.add hν
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun h ↦ div_nonneg (apply_nonneg _ _) (by positivity)) fun h ↦ ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (map_add_le_add _ _ _) (by positivity)

/-- Growth order $o(\log_p)$ is closed under negation. -/
theorem IsLittleOLogP.neg {μ : TauCeti.LocallyAnalyticDistribution p K}
    (hμ : IsLittleOLogP μ) :
    IsLittleOLogP (-μ) := by
  simpa [IsLittleOLogP, map_neg_eq_map] using hμ

/-- Growth order $o(\log_p)$ is closed under subtraction. -/
theorem IsLittleOLogP.sub {μ ν : TauCeti.LocallyAnalyticDistribution p K}
    (hμ : IsLittleOLogP μ) (hν : IsLittleOLogP ν) :
    IsLittleOLogP (μ - ν) := by
  rw [sub_eq_add_neg]
  exact hμ.add hν.neg

/-- Growth order $o(\log_p)$ is closed under scalar multiplication. -/
theorem IsLittleOLogP.smul {μ : TauCeti.LocallyAnalyticDistribution p K}
    (c : K) (hμ : IsLittleOLogP μ) :
    IsLittleOLogP (c • μ) := by
  rw [isLittleOLogP_iff] at hμ ⊢
  have hc := hμ.const_mul ‖c‖
  rw [mul_zero] at hc
  refine hc.congr fun h ↦ ?_
  rw [map_smul_eq_mul, mul_div_assoc]

/-- Every bounded measure on $\mathbb{Z}_p$ has growth order $o(\log_p)$. -/
theorem isLittleOLogP_ofMeasure (ν : AbstractMeasure ℤ_[p] K K) :
    IsLittleOLogP (TauCeti.LocallyAnalyticDistribution.ofMeasure ν) := by
  rw [isLittleOLogP_iff]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpow : Tendsto (fun h : ℕ ↦ ((p : ℝ)⁻¹) ^ h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hbound : Tendsto (fun h : ℕ ↦ ‖AbstractMeasure.toCLMEquiv ν‖ * ((p : ℝ)⁻¹) ^ h)
      atTop (𝓝 0) := by
    simpa using hpow.const_mul ‖AbstractMeasure.toCLMEquiv ν‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun h ↦ div_nonneg (apply_nonneg _ _) (by positivity)) fun h ↦ ?_
  rw [inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (TauCeti.LocallyAnalyticDistribution.stageSeminorm_ofMeasure_le ν h) (by positivity)

variable [NormedAlgebra ℚ_[p] K]

/-- Characterization of $o(\log_p)$ growth in terms of Gauss norms of the Amice--Mahler transform
at the radii $r_h = p^{-1/((p-1)p^h)}$. -/
theorem isLittleOLogP_iff_tendsto_gaussNorm (μ : TauCeti.LocallyAnalyticDistribution p K) :
    IsLittleOLogP μ ↔
      Tendsto (fun h : ℕ ↦
          (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
            (TauCeti.amiceRadius p h) / (p : ℝ) ^ h)
        atTop (𝓝 0) := by
  rw [isLittleOLogP_iff]
  constructor
  · intro hμ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hμ
      (fun h ↦ div_nonneg (PowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg) (by positivity))
      fun h ↦ div_le_div_of_nonneg_right
        (TauCeti.LocallyAnalyticDistribution.gaussNorm_amiceRadius_le_stageSeminorm μ h)
        (by positivity)
  · intro hg
    have hg_shift : Tendsto (fun h : ℕ ↦
        (p : ℝ) ^ 2 *
          ((TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
            (TauCeti.amiceRadius p (h + 1)) / (p : ℝ) ^ (h + 1)))
        atTop (𝓝 0) := by
      simpa using (hg.comp (tendsto_add_atTop_nat 1)).const_mul ((p : ℝ) ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_shift
      (fun h ↦ div_nonneg (apply_nonneg _ _) (by positivity)) fun h ↦ ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hle :=
      TauCeti.LocallyAnalyticDistribution.stageSeminorm_le_mul_gaussNorm_amiceRadius_succ μ h
    calc TauCeti.LocallyAnalyticDistribution.stageSeminorm h μ / (p : ℝ) ^ h
        ≤ ((p : ℝ) * (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
            (TauCeti.amiceRadius p (h + 1))) / (p : ℝ) ^ h :=
            div_le_div_of_nonneg_right hle (by positivity)
      _ = (p : ℝ) ^ 2 *
            ((TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
              (TauCeti.amiceRadius p (h + 1)) / (p : ℝ) ^ (h + 1)) := by
            rw [pow_succ']
            field_simp [hp0]
            ring

/-- Growth order $o(\log_p)$ is invariant under scalar extension along a normed field extension
$L / K$. -/
theorem isLittleOLogP_extendDistribution (L : Type*) [NontriviallyNormedField L]
    [Algebra ℤ_[p] L] [IsBoundedSMul ℤ_[p] L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    (μ : TauCeti.LocallyAnalyticDistribution p K) :
    IsLittleOLogP (extendDistribution L μ) ↔ IsLittleOLogP μ := by
  simp only [isLittleOLogP_iff_tendsto_gaussNorm, amiceTransform_extendDistribution,
    gaussNorm_map_algebraMap]

end GrowthOrder

/-! ### Divisibility by roots and $(X + 1)^{p^n} - 1$ in `PowerSeries.OnOpenDisc.subring K 1` -/

section OpenDiscDivisibility

variable {K : Type*} [NontriviallyNormedField K]

/-- A power series on the open unit disc with vanishing constant coefficient is divisible by $X$
inside `PowerSeries.OnOpenDisc.subring K 1`. -/
theorem exists_X_mul_of_coeff_zero_eq_zero {F : PowerSeries.OnOpenDisc.subring K 1}
    (h0 : (F : PowerSeries K).coeff 0 = 0) :
    ∃ G : PowerSeries.OnOpenDisc.subring K 1,
      F = PowerSeries.OnOpenDisc.polynomialHom Polynomial.X * G := by
  let g : PowerSeries K := PowerSeries.mk fun m ↦ (F : PowerSeries K).coeff (m + 1)
  have hg : g.OnOpenDisc 1 := by
    rw [PowerSeries.onOpenDisc_iff_forall_hasGaussNorm]
    intro r hr hr1
    obtain ⟨M, hM⟩ :=
      (PowerSeries.onOpenDisc_iff_forall_hasGaussNorm.mp
        (PowerSeries.OnOpenDisc.mem_subring.mp F.2)) r hr hr1
    refine ⟨r⁻¹ * M, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hm : ‖(F : PowerSeries K).coeff (m + 1)‖ * r ^ (m + 1) ≤ M := hM ⟨m + 1, rfl⟩
    have heq : ‖g.coeff m‖ * r ^ m =
        r⁻¹ * (‖(F : PowerSeries K).coeff (m + 1)‖ * r ^ (m + 1)) := by
      simp only [g, PowerSeries.coeff_mk, pow_succ']
      field_simp [hr.ne']
    change ‖g.coeff m‖ * r ^ m ≤ r⁻¹ * M
    rw [heq]
    exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hr.le)
  refine ⟨⟨g, PowerSeries.OnOpenDisc.mem_subring.mpr hg⟩, ?_⟩
  ext m
  simp only [Subring.coe_mul, PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X]
  cases m with
  | zero => simp [PowerSeries.coeff_zero_X_mul, h0]
  | succ m => simp [g, PowerSeries.coeff_succ_X_mul]

/-- Factor theorem in `PowerSeries.OnOpenDisc.subring K 1`: if $\|c\| < 1$ and $F(c) = 0$, then
$X - c$ divides $F$ inside `PowerSeries.OnOpenDisc.subring K 1`. -/
theorem exists_mul_X_sub_C_of_evalAt_eq_zero [IsUltrametricDist K] [CompleteSpace K]
    {F : PowerSeries.OnOpenDisc.subring K 1}
    {c : K} (hc : ‖c‖ < 1) (heval : (F : PowerSeries K).evalAt c = 0) :
    ∃ G : PowerSeries.OnOpenDisc.subring K 1,
      F = PowerSeries.OnOpenDisc.polynomialHom (Polynomial.X - Polynomial.C c) * G := by
  let e := TauCeti.PowerSeries.OnOpenDisc.taylorEquiv hc
  have h0_lt : ‖(0 : K)‖ < (1 : ℝ) := by simp
  have heF_eval : ((e F : PowerSeries.OnOpenDisc.subring K 1) : PowerSeries K).evalAt (0 : K) =
      0 := by
    rw [TauCeti.PowerSeries.OnOpenDisc.taylorEquiv_apply,
      TauCeti.PowerSeries.OnOpenDisc.evalAt_taylorHom hc h0_lt F]
    simpa using heval
  have heF_coeff : ((e F : PowerSeries.OnOpenDisc.subring K 1) : PowerSeries K).coeff 0 = 0 := by
    have hsum := (PowerSeries.OnOpenDisc.mem_subring.mp (e F).2).hasSum_evalAt h0_lt
    let term : ℕ → K := fun n ↦
      ((e F : PowerSeries.OnOpenDisc.subring K 1) : PowerSeries K).coeff n • (0 : K) ^ n
    have hsum0 : HasSum term (term 0) := hasSum_single 0 fun n hn ↦ by
      simp [term, hn]
    have hterm0 :
        term 0 = ((e F : PowerSeries.OnOpenDisc.subring K 1) : PowerSeries K).coeff 0 := by
      simp [term]
    rw [← hterm0, hsum0.unique hsum, heF_eval]
  obtain ⟨G₀, hG₀⟩ := exists_X_mul_of_coeff_zero_eq_zero heF_coeff
  refine ⟨e.symm G₀, ?_⟩
  have happ := congrArg e.symm hG₀
  rw [AlgEquiv.symm_apply_apply, map_mul] at happ
  have hX : e.symm (PowerSeries.OnOpenDisc.polynomialHom Polynomial.X) =
      PowerSeries.OnOpenDisc.polynomialHom (Polynomial.X - Polynomial.C c) := by
    rw [TauCeti.PowerSeries.OnOpenDisc.taylorEquiv_symm_apply,
      TauCeti.PowerSeries.OnOpenDisc.taylorHom_polynomialHom, Polynomial.taylor_X, map_neg,
      sub_eq_add_neg]
  rwa [hX] at happ

/-- Simultaneous vanishing at a finite set $s \subset \mathfrak{m}_K$ of distinct open-unit-disc
points implies divisibility by $\prod_{c \in s} (X - c)$ inside
`PowerSeries.OnOpenDisc.subring K 1`. -/
theorem exists_mul_prod_X_sub_C_of_evalAt_eq_zero [IsUltrametricDist K] [CompleteSpace K]
    {F : PowerSeries.OnOpenDisc.subring K 1}
    (s : Finset K) (hs_norm : ∀ c ∈ s, ‖c‖ < 1)
    (hs_eval : ∀ c ∈ s, (F : PowerSeries K).evalAt c = 0) :
    ∃ G : PowerSeries.OnOpenDisc.subring K 1,
      F = PowerSeries.OnOpenDisc.polynomialHom (∏ c ∈ s, (Polynomial.X - Polynomial.C c)) * G := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F, by simp⟩
  | insert a s ha ih =>
    obtain ⟨G₁, hG₁⟩ := ih (fun c hc ↦ hs_norm c (Finset.mem_insert_of_mem hc))
      (fun c hc ↦ hs_eval c (Finset.mem_insert_of_mem hc))
    have ha_norm : ‖a‖ < 1 := hs_norm a (Finset.mem_insert_self a s)
    have ha_evalF : (F : PowerSeries K).evalAt a = 0 := hs_eval a (Finset.mem_insert_self a s)
    let P : K[X] := ∏ c ∈ s, (Polynomial.X - Polynomial.C c)
    have hmul_eval : (F : PowerSeries K).evalAt a =
        (P : PowerSeries K).evalAt a * (G₁ : PowerSeries K).evalAt a := by
      have hcoe := congrArg Subtype.val hG₁
      rw [Subring.coe_mul, PowerSeries.OnOpenDisc.coe_polynomialHom] at hcoe
      rw [hcoe, (PowerSeries.onOpenDisc_coe P).evalAt_mul
        (PowerSeries.OnOpenDisc.mem_subring.mp G₁.2) ha_norm]
    have hP_ne : (P : PowerSeries K).evalAt a ≠ 0 := by
      rw [PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun c hc ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr fun hac ↦ ha (hac ▸ hc)
    rw [ha_evalF] at hmul_eval
    have hG₁_eval : (G₁ : PowerSeries K).evalAt a = 0 :=
      (mul_eq_zero.mp hmul_eval.symm).resolve_left hP_ne
    obtain ⟨G₂, hG₂⟩ := exists_mul_X_sub_C_of_evalAt_eq_zero ha_norm hG₁_eval
    refine ⟨G₂, ?_⟩
    rw [Finset.prod_insert ha, map_mul, mul_comm (PowerSeries.OnOpenDisc.polynomialHom _),
      mul_assoc, ← hG₂, ← hG₁]

/-- Shifted cyclotomic factorization
$(X + 1)^{p^n} - 1 = \prod_{\zeta \in \mu_{p^n}} (X - (\zeta - 1))$ whenever $K$ contains a
primitive $p^n$-th root of unity. -/
theorem X_add_one_pow_sub_one_eq_prod_nthRootsFinset {p : ℕ} [hp : Fact p.Prime]
    {n : ℕ} {ζ₀ : K} (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n)) :
    (Polynomial.X + 1 : K[X]) ^ (p ^ n) - 1 =
      ∏ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
        (Polynomial.X - Polynomial.C (ζ - 1)) := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  have hprod := congrArg (fun P : K[X] ↦ P.comp (Polynomial.X + 1))
    (Polynomial.X_pow_sub_one_eq_prod hpos hζ₀)
  simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.prod_comp, Polynomial.C_comp] at hprod
  rw [hprod]
  refine Finset.prod_congr rfl fun ζ _ ↦ ?_
  rw [map_sub, map_one]
  ring

/-- If $F \in \mathcal{O}(B(0,1))$ vanishes at $\zeta - 1$ for all $p^n$-th roots of unity
$\zeta \in K$ (assuming $K$ contains a primitive $p^n$-th root of unity), then $(X + 1)^{p^n} - 1$
divides $F$ in `PowerSeries.OnOpenDisc.subring K 1`. -/
theorem exists_mul_X_add_one_pow_sub_one_of_evalAt_eq_zero {p : ℕ} [hp : Fact p.Prime]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    {F : PowerSeries.OnOpenDisc.subring K 1} {n : ℕ} {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n))
    (heval : ∀ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
      (F : PowerSeries K).evalAt (ζ - 1) = 0) :
    ∃ Q : PowerSeries.OnOpenDisc.subring K 1,
      F = PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (p ^ n) - 1) * Q := by
  classical
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  let s := (Polynomial.nthRootsFinset (p ^ n) (1 : K)).image fun ζ ↦ ζ - 1
  have hs_norm : ∀ c ∈ s, ‖c‖ < 1 := by
    intro c hc
    obtain ⟨ζ, hζS, rfl⟩ := Finset.mem_image.mp hc
    exact (norm_sub_one_lt_amiceRadius_of_pow_eq_one
      ((Polynomial.mem_nthRootsFinset hpos 1).mp hζS)).trans (TauCeti.amiceRadius_lt_one n)
  have hs_eval : ∀ c ∈ s, (F : PowerSeries K).evalAt c = 0 := by
    intro c hc
    obtain ⟨ζ, hζS, rfl⟩ := Finset.mem_image.mp hc
    exact heval ζ hζS
  obtain ⟨Q, hQ⟩ := exists_mul_prod_X_sub_C_of_evalAt_eq_zero s hs_norm hs_eval
  have hprod_s : (∏ c ∈ s, (Polynomial.X - Polynomial.C c)) =
      (Polynomial.X + 1 : K[X]) ^ (p ^ n) - 1 := by
    rw [Finset.prod_image fun ζ₁ _ ζ₂ _ h12 ↦ sub_left_injective h12,
      ← X_add_one_pow_sub_one_eq_prod_nthRootsFinset hζ₀]
  exact ⟨Q, hprod_s ▸ hQ⟩

end OpenDiscDivisibility

/-! ### Uniqueness of $o(\log_p)$ distributions from ball evaluations -/

section Uniqueness

variable {p : ℕ} [hp : Fact p.Prime]
  {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

omit [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [CompleteSpace K] in
private theorem gaussNorm_amiceRadius_zero_X_add_one_pow_sub_one_le (h : ℕ) :
    (((Polynomial.X + 1 : K[X]) ^ (p ^ h) - 1 : K[X]) : PowerSeries K).gaussNorm norm
        (TauCeti.amiceRadius p 0) ≤
      (p : ℝ)⁻¹ ^ h * TauCeti.amiceRadius p 0 := by
  let r₀ : Set.Ioo (0 : ℝ) 1 := ⟨TauCeti.amiceRadius p 0,
    TauCeti.amiceRadius_pos 0, TauCeti.amiceRadius_lt_one 0⟩
  have hpos_r₀ : Fact (0 < (r₀ : ℝ)) := ⟨r₀.2.1⟩
  let w (k : ℕ) : PowerSeries.IsRestricted.subring (R := K) (r₀ : ℝ) :=
    TauCeti.PowerSeries.OnOpenDisc.restrict r₀
      (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (p ^ k) - 1))
  suffices hnorm : ‖w h‖ ≤ (p : ℝ)⁻¹ ^ h * (r₀ : ℝ) by
    rwa [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.OnOpenDisc.coe_restrict,
      PowerSeries.OnOpenDisc.coe_polynomialHom] at hnorm
  induction h with
  | zero =>
    have hw0 : w 0 = TauCeti.PowerSeries.OnOpenDisc.restrict r₀
        (PowerSeries.OnOpenDisc.polynomialHom Polynomial.X) := by
      simp [w]
    rw [hw0, TauCeti.PowerSeries.OnOpenDisc.norm_restrict_X, pow_zero, one_mul]
  | succ h ih =>
    have hw_step : w (h + 1) = (1 + w h) ^ p - 1 := by
      dsimp only [w]
      rw [← map_one (TauCeti.PowerSeries.OnOpenDisc.restrict r₀), ← map_add, ← map_pow,
        ← map_sub, ← map_one PowerSeries.OnOpenDisc.polynomialHom, ← map_add, ← map_pow,
        ← map_sub]
      congr 2
      rw [pow_succ, pow_mul]
      ring
    have hr0_pos : 0 < (r₀ : ℝ) := r₀.2.1
    have hr0_lt : (r₀ : ℝ) < 1 := r₀.2.2
    have hp_inv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.pos)
    have hwh_le_r0 : ‖w h‖ ≤ (r₀ : ℝ) :=
      ih.trans (mul_le_of_le_one_left hr0_pos.le (pow_le_one₀ (by positivity) hp_inv_le))
    have hwh_le_one : ‖w h‖ ≤ 1 := hwh_le_r0.trans hr0_lt.le
    have hpow : ‖w h ^ p‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) * (r₀ : ℝ) := by
      calc ‖w h ^ p‖
          = ‖w h‖ ^ p := norm_pow (w h) p
        _ ≤ ((p : ℝ)⁻¹ ^ h * (r₀ : ℝ)) ^ p := pow_le_pow_left₀ (norm_nonneg _) ih p
        _ = ((p : ℝ)⁻¹ ^ h) ^ p * ((r₀ : ℝ) ^ (p - 1) * (r₀ : ℝ)) := by
              rw [mul_pow, pow_sub_one_mul hp.out.ne_zero]
        _ = ((p : ℝ)⁻¹ ^ h) ^ p * ((p : ℝ)⁻¹ * (r₀ : ℝ)) := by
              rw [TauCeti.amiceRadius_zero_pow_sub_one]
        _ ≤ (p : ℝ)⁻¹ ^ h * ((p : ℝ)⁻¹ * (r₀ : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [← pow_mul]
              exact pow_le_pow_of_le_one (by positivity) hp_inv_le
                (Nat.le_mul_of_pos_right h hp.out.pos)
        _ = (p : ℝ)⁻¹ ^ (h + 1) * (r₀ : ℝ) := by rw [pow_succ]; ring
    have hmid_eq : (1 + w h) ^ p - 1 - w h ^ p =
        ∑ i ∈ Finset.Ico 1 p, algebraMap K _ (p.choose i : K) * w h ^ i := by
      rw [add_comm, (Commute.one_right (w h)).add_pow, Finset.sum_range_succ,
        Finset.sum_range_eq_add_Ico _ hp.out.pos]
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
        map_natCast, Nat.cast_comm]
      abel
    have hmid : ‖(1 + w h) ^ p - 1 - w h ^ p‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) * (r₀ : ℝ) := by
      rw [hmid_eq]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
      have hi_mem := Finset.mem_Ico.mp hi
      obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (by omega) hi_mem.2
      have hnorm_choose : ‖(p.choose i : K)‖ ≤ (p : ℝ)⁻¹ := by
        rw [hm, Nat.cast_mul, norm_mul, ← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap',
          Padic.norm_p]
        have hm_le : ‖(m : K)‖ ≤ 1 := by
          rw [← map_natCast (algebraMap ℚ_[p] K) m, norm_algebraMap']
          simpa using Padic.norm_int_le_one m
        exact mul_le_of_le_one_right (by positivity) hm_le
      calc ‖algebraMap K _ (p.choose i : K) * w h ^ i‖
          = ‖(p.choose i : K) • w h ^ i‖ := by rw [Algebra.smul_def]
        _ ≤ ‖(p.choose i : K)‖ * ‖w h ^ i‖ := norm_smul_le _ _
        _ ≤ (p : ℝ)⁻¹ * ‖w h‖ ^ i :=
            mul_le_mul hnorm_choose (norm_pow_le' (w h) hi_mem.1) (norm_nonneg _) (by positivity)
        _ ≤ (p : ℝ)⁻¹ * ‖w h‖ :=
            mul_le_mul_of_nonneg_left
              (pow_le_of_le_one (norm_nonneg _) hwh_le_one
                (Nat.one_le_iff_ne_zero.mp hi_mem.1)) (by positivity)
        _ ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ ^ h * (r₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (p : ℝ)⁻¹ ^ (h + 1) * (r₀ : ℝ) := by rw [pow_succ']; ring
    rw [hw_step, ← add_sub_cancel (w h ^ p) ((1 + w h) ^ p - 1)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hpow hmid)

omit [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] in
private theorem gaussNorm_amiceRadius_succ_X_add_one_pow_sub_one_eq (h : ℕ) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ h)) :
    (((Polynomial.X + 1 : K[X]) ^ (p ^ h) - 1 : K[X]) : PowerSeries K).gaussNorm norm
        (TauCeti.amiceRadius p (h + 1)) =
      TauCeti.amiceRadius p 1 := by
  have hpos : 0 < p ^ h := pow_pos hp.out.pos h
  let r : Set.Ioo (0 : ℝ) 1 := ⟨TauCeti.amiceRadius p (h + 1),
    TauCeti.amiceRadius_pos (h + 1), TauCeti.amiceRadius_lt_one (h + 1)⟩
  have hpos_r : Fact (0 < (r : ℝ)) := ⟨r.2.1⟩
  have hnorm_factor : ∀ ζ ∈ Polynomial.nthRootsFinset (p ^ h) (1 : K),
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
          (PowerSeries.OnOpenDisc.polynomialHom (Polynomial.X - Polynomial.C (ζ - 1)))‖ =
        (r : ℝ) := by
    intro ζ hζS
    have hlt_r : ‖ζ - 1‖ < (r : ℝ) :=
      (norm_sub_one_lt_amiceRadius_of_pow_eq_one
        ((Polynomial.mem_nthRootsFinset hpos 1).mp hζS)).trans
        (TauCeti.strictMono_amiceRadius (Nat.lt_succ_self h))
    have hneg_lt_one : ‖-(ζ - 1)‖ < (1 : ℝ) := by rw [norm_neg]; exact hlt_r.trans r.2.2
    have hneg_le_r : ‖-(ζ - 1)‖ ≤ (r : ℝ) := by rw [norm_neg]; exact hlt_r.le
    have htaylor : PowerSeries.OnOpenDisc.polynomialHom
        (R₀ := (1 : ℝ)) (Polynomial.X - Polynomial.C (ζ - 1)) =
        TauCeti.PowerSeries.OnOpenDisc.taylorHom hneg_lt_one
          (PowerSeries.OnOpenDisc.polynomialHom Polynomial.X) := by
      rw [TauCeti.PowerSeries.OnOpenDisc.taylorHom_polynomialHom, Polynomial.taylor_X, map_neg,
        sub_eq_add_neg]
    rw [htaylor, TauCeti.PowerSeries.OnOpenDisc.norm_restrict_taylorHom hneg_lt_one r hneg_le_r,
      TauCeti.PowerSeries.OnOpenDisc.norm_restrict_X]
  have hcard : Finset.card (Polynomial.nthRootsFinset (p ^ h) (1 : K)) = p ^ h := by
    have hprod := Polynomial.X_pow_sub_one_eq_prod hpos hζ₀
    have hdeg := congrArg Polynomial.natDegree hprod
    rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_prod_of_monic _ _ fun ζ _ ↦ Polynomial.monic_X_sub_C ζ] at hdeg
    simpa using hdeg.symm
  have hprod_norm :
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
          (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (p ^ h) - 1))‖ =
        (r : ℝ) ^ (p ^ h) := by
    rw [X_add_one_pow_sub_one_eq_prod_nthRootsFinset hζ₀, map_prod, map_prod, norm_prod,
      Finset.prod_congr rfl hnorm_factor, Finset.prod_const, hcard]
  have hr_pow : (r : ℝ) ^ (p ^ h) = TauCeti.amiceRadius p 1 := by
    have hind : ∀ k : ℕ, TauCeti.amiceRadius p (k + 1) ^ (p ^ k) = TauCeti.amiceRadius p 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul', TauCeti.amiceRadius_succ_pow, ih]
    exact hind h
  have hcoe : (TauCeti.PowerSeries.OnOpenDisc.restrict r
      (PowerSeries.OnOpenDisc.polynomialHom
        ((Polynomial.X + 1 : K[X]) ^ (p ^ h) - 1)) : PowerSeries K) =
      (((Polynomial.X + 1 : K[X]) ^ (p ^ h) - 1 : K[X]) : PowerSeries K) := by
    rw [TauCeti.PowerSeries.OnOpenDisc.coe_restrict, PowerSeries.OnOpenDisc.coe_polynomialHom]
  rw [← hcoe, ← TauCeti.PowerSeries.norm_eq_gaussNorm, hprod_norm, hr_pow]

private theorem gaussNorm_amiceRadius_zero_le_of_isPrimitiveRoot
    (μ : TauCeti.LocallyAnalyticDistribution p K) (h : ℕ) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ h)) (hball : ∀ b : ℤ_[p], evalBall μ b h = 0) :
    (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
        (TauCeti.amiceRadius p 0) ≤
      ((p : ℝ) * TauCeti.amiceRadius p 0 / TauCeti.amiceRadius p 1) *
        ((TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
          (TauCeti.amiceRadius p (h + 1)) / (p : ℝ) ^ (h + 1)) := by
  let F : PowerSeries.OnOpenDisc.subring K 1 :=
    ⟨TauCeti.LocallyAnalyticDistribution.amiceTransform μ,
      PowerSeries.OnOpenDisc.mem_subring.mpr
        (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ)⟩
  let r₀ : Set.Ioo (0 : ℝ) 1 := ⟨TauCeti.amiceRadius p 0,
    TauCeti.amiceRadius_pos 0, TauCeti.amiceRadius_lt_one 0⟩
  have hpos_r₀ : Fact (0 < (r₀ : ℝ)) := ⟨r₀.2.1⟩
  have hpos : 0 < p ^ h := pow_pos hp.out.pos h
  have heval : ∀ ζ ∈ Polynomial.nthRootsFinset (p ^ h) (1 : K),
      (F : PowerSeries K).evalAt (ζ - 1) = 0 := by
    intro ζ hζS
    have hζ1 : ζ ^ (p ^ h) = 1 := (Polynomial.mem_nthRootsFinset hpos 1).mp hζS
    change (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).evalAt (ζ - 1) = 0
    rw [evalAt_amiceTransform_sub_one_eq_sum_evalBall μ hζ1]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hball (a.val : ℤ_[p]), mul_zero]
  obtain ⟨Q, hQ⟩ := exists_mul_X_add_one_pow_sub_one_of_evalAt_eq_zero hζ₀ heval
  let r₁ : Set.Ioo (0 : ℝ) 1 := ⟨TauCeti.amiceRadius p (h + 1),
    TauCeti.amiceRadius_pos (h + 1), TauCeti.amiceRadius_lt_one (h + 1)⟩
  have hpos_r₁ : Fact (0 < (r₁ : ℝ)) := ⟨r₁.2.1⟩
  let W : PowerSeries.OnOpenDisc.subring K 1 :=
    PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (p ^ h) - 1)
  have hW0 : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₀ W‖ ≤ (p : ℝ)⁻¹ ^ h * (r₀ : ℝ) := by
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.OnOpenDisc.coe_restrict]
    simpa [W, r₀] using gaussNorm_amiceRadius_zero_X_add_one_pow_sub_one_le (K := K) h
  have hW1 : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₁ W‖ = TauCeti.amiceRadius p 1 := by
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.OnOpenDisc.coe_restrict]
    simpa [W, r₁] using gaussNorm_amiceRadius_succ_X_add_one_pow_sub_one_eq h hζ₀
  have hQ_mono : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₀ Q‖ ≤
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₁ Q‖ := by
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.norm_eq_gaussNorm,
      TauCeti.PowerSeries.OnOpenDisc.coe_restrict, TauCeti.PowerSeries.OnOpenDisc.coe_restrict]
    exact TauCeti.PowerSeries.gaussNorm_le_gaussNorm_of_le norm_nonneg r₀.2.1.le
      (TauCeti.strictMono_amiceRadius (Nat.zero_lt_succ h)).le
      (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
        (PowerSeries.onOpenDisc_iff.mp (PowerSeries.OnOpenDisc.mem_subring.mp Q.2)
          r₁.1 r₁.2.1 r₁.2.2))
  have hF0 : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₀ F‖ ≤
      ((p : ℝ)⁻¹ ^ h * (r₀ : ℝ)) * ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₁ Q‖ := by
    rw [hQ, map_mul, norm_mul]
    exact mul_le_mul hW0 hQ_mono (norm_nonneg _)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) _) r₀.2.1.le)
  have hF1 : (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
      (TauCeti.amiceRadius p (h + 1)) =
      TauCeti.amiceRadius p 1 * ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₁ Q‖ := by
    have h1 : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₁ F‖ =
        (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
          (TauCeti.amiceRadius p (h + 1)) := by
      rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.OnOpenDisc.coe_restrict]
    rw [← h1, hQ, map_mul, norm_mul, hW1]
  have hc1_pos : 0 < TauCeti.amiceRadius p 1 := TauCeti.amiceRadius_pos 1
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hnormF : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₀ F‖ =
      (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
        (TauCeti.amiceRadius p 0) := by
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.OnOpenDisc.coe_restrict]
  calc (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
        (TauCeti.amiceRadius p 0)
      = ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₀ F‖ := hnormF.symm
    _ ≤ ((p : ℝ)⁻¹ ^ h * (r₀ : ℝ)) * ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₁ Q‖ := hF0
    _ = ((p : ℝ) * (r₀ : ℝ) / TauCeti.amiceRadius p 1) *
          ((TauCeti.amiceRadius p 1 * ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₁ Q‖) /
            (p : ℝ) ^ (h + 1)) := by
          rw [inv_pow, pow_succ]
          field_simp [hc1_pos.ne', hp0]
    _ = ((p : ℝ) * TauCeti.amiceRadius p 0 / TauCeti.amiceRadius p 1) *
          ((TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
            (TauCeti.amiceRadius p (h + 1)) / (p : ℝ) ^ (h + 1)) := by
          rw [hF1]

/-- An $o(\log_p)$ locally analytic distribution whose ball evaluations vanish on all cosets
$b + p^n \mathbb{Z}_p$ is zero. -/
theorem eq_zero_of_isLittleOLogP_of_forall_evalBall_eq_zero
    {μ : TauCeti.LocallyAnalyticDistribution p K}
    (hμ : IsLittleOLogP μ) (hball : ∀ (n : ℕ) (b : ℤ_[p]), evalBall μ b n = 0) :
    μ = 0 := by
  let F : PowerSeries.OnOpenDisc.subring K 1 :=
    ⟨TauCeti.LocallyAnalyticDistribution.amiceTransform μ,
      PowerSeries.OnOpenDisc.mem_subring.mpr
        (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ)⟩
  let r₀ : Set.Ioo (0 : ℝ) 1 := ⟨TauCeti.amiceRadius p 0,
    TauCeti.amiceRadius_pos 0, TauCeti.amiceRadius_lt_one 0⟩
  have hpos_r₀ : Fact (0 < (r₀ : ℝ)) := ⟨r₀.2.1⟩
  have hbound : ∀ h : ℕ,
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₀ F‖ ≤
        ((p : ℝ) * (r₀ : ℝ) / TauCeti.amiceRadius p 1) *
          ((TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
            (TauCeti.amiceRadius p (h + 1)) / (p : ℝ) ^ (h + 1)) := by
    intro h
    let E := CyclotomicField (p ^ h) K
    have hcharK : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
    have hfin : FiniteDimensional K E := IsCyclotomicExtension.finiteDimensional {p ^ h} K E
    let _ : NontriviallyNormedField E := spectralNorm.nontriviallyNormedField K E
    let _ : NormedAlgebra K E := spectralNorm.normedAlgebra K E
    let _ : IsUltrametricDist E := ⟨fun x y z ↦ by
      change spectralNorm K E (x - z) ≤
        max (spectralNorm K E (x - y)) (spectralNorm K E (y - z))
      rw [show x - z = (x - y) + (y - z) by ring]
      exact isNonarchimedean_spectralNorm _ _⟩
    let _ : CompleteSpace E := spectralNorm.completeSpace K E
    let _ : NormedAlgebra ℚ_[p] E :=
      { (inferInstance : Algebra ℚ_[p] E) with
        norm_smul_le := fun r x ↦ by
          rw [← IsScalarTower.algebraMap_smul K r x]
          exact (norm_smul_le (algebraMap ℚ_[p] K r) x).trans_eq (by rw [norm_algebraMap']) }
    let _ : IsBoundedSMul ℤ_[p] E := IsBoundedSMul.of_norm_smul_le fun r x ↦ by
      rw [← IsScalarTower.algebraMap_smul K r x]
      refine (norm_smul_le (algebraMap ℤ_[p] K r) x).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
      rw [Algebra.algebraMap_eq_smul_one]
      simpa using norm_smul_le r (1 : K)
    obtain ⟨ζ₀, hζ₀⟩ := @IsCyclotomicExtension.exists_isPrimitiveRoot {p ^ h} K E _ _ _ _
      (p ^ h) rfl (pow_pos hp.out.pos h).ne'
    have hE := gaussNorm_amiceRadius_zero_le_of_isPrimitiveRoot (extendDistribution E μ) h hζ₀
      fun b ↦ by rw [evalBall_extendDistribution, hball h b, map_zero]
    rw [amiceTransform_extendDistribution, gaussNorm_map_algebraMap,
      gaussNorm_map_algebraMap] at hE
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.OnOpenDisc.coe_restrict]
    exact hE
  have hlim : Tendsto (fun h : ℕ ↦
      ((p : ℝ) * (r₀ : ℝ) / TauCeti.amiceRadius p 1) *
        ((TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
          (TauCeti.amiceRadius p (h + 1)) / (p : ℝ) ^ (h + 1))) atTop (𝓝 0) := by
    have hg := ((isLittleOLogP_iff_tendsto_gaussNorm μ).mp hμ).comp (tendsto_add_atTop_nat 1)
    simpa using hg.const_mul ((p : ℝ) * (r₀ : ℝ) / TauCeti.amiceRadius p 1)
  have hle_zero : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r₀ F‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  have hF_zero : F = 0 :=
    TauCeti.PowerSeries.OnOpenDisc.restrict_injective r₀
      ((norm_le_zero_iff.mp hle_zero).trans (map_zero _).symm)
  exact TauCeti.LocallyAnalyticDistribution.amiceTransform_injective
    (by simpa [F] using congrArg Subtype.val hF_zero)

/-- Uniqueness of $o(\log_p)$ distributions from ball evaluations over an arbitrary complete
ultrametric normed $\mathbb{Q}_p$-field $K$. -/
theorem eq_of_isLittleOLogP_of_forall_evalBall_eq
    {μ ν : TauCeti.LocallyAnalyticDistribution p K}
    (hμ : IsLittleOLogP μ) (hν : IsLittleOLogP ν)
    (hball : ∀ (n : ℕ) (b : ℤ_[p]), evalBall μ b n = evalBall ν b n) :
    μ = ν :=
  sub_eq_zero.mp <| eq_zero_of_isLittleOLogP_of_forall_evalBall_eq_zero (hμ.sub hν) fun n b ↦ by
    rw [evalBall_sub, hball n b, sub_self]

end Uniqueness

end Papers.arxiv_2211_08334

end
