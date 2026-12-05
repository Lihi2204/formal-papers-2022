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

public import Papers.arxiv_2211_08334.TwoVariableBidisc

import TauCeti.NumberTheory.Padics.Basic

/-!
# Bivariate Ball Evaluations and Two-Variable Kronecker Chromatic Formula

This module develops bivariate product Amice--Mahler transforms and product-ball evaluations
supporting the two-variable Kronecker remark in Section 5 of Florian Sprung's `arXiv:2211.08334`:
- product Amice--Mahler transforms `twoVarProdAmice` and `twoVarProductAmiceMatrix`;
- the two-variable Kronecker distribution matrix `twoVarLogDistributionMatrix`;
- bivariate ball evaluation `twoVarEvalBall` and `matrixTwoVarEvalBall`, scalar-extension
  compatibility, and bivariate finite Fourier inversion `twoVarEvalBall_eq_inv_pow_mul_sum`;
- the two-variable chromatic Kronecker ball formula
  `matrixTwoVarEvalBall_twoVarLogDistributionMatrix`.

## Main declarations

- `Papers.«arxiv-2211.08334».twoVarProdAmice` and
  `Papers.«arxiv-2211.08334».twoVarLogDistributionMatrix`: product Amice--Mahler transforms and
  Kronecker logarithm distribution matrix.
- `Papers.«arxiv-2211.08334».twoVarEvalBall` and
  `Papers.«arxiv-2211.08334».matrixTwoVarEvalBall`: bivariate evaluation on product balls
  $(b_1 + p^{n_1} \mathbb{Z}_p) \times (b_2 + p^{n_2} \mathbb{Z}_p)$.
- `Papers.«arxiv-2211.08334».twoVarEvalBall_eq_inv_pow_mul_sum`: two-variable finite Fourier
  inversion over $\mu_{p^{n_1}} \times \mu_{p^{n_2}}$.
- `Papers.«arxiv-2211.08334».matrixTwoVarEvalBall_twoVarLogDistributionMatrix`: two-variable
  chromatic Kronecker ball formula.

## Source correspondence

- Section 5 (`arXiv:2211.08334`, p. 4, `Remarque`): two-variable Kronecker product of
  supersingular logarithm matrices on product balls.
-/

public section

open Filter Polynomial Matrix
open scoped Topology ZeroAtInfty

namespace Papers.arxiv_2211_08334

open scoped Kronecker _root_.Papers.arxiv_2211_08334

/-! ### Product Amice--Mahler transforms and `twoVarLogDistributionMatrix` -/

section TwoVarProdAmice

private noncomputable def pairEquivFinsupp : (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ) where
  toFun m := Finsupp.single 0 m.1 + Finsupp.single 1 m.2
  invFun d := (d 0, d 1)
  left_inv m := by ext <;> simp
  right_inv d := by ext i; fin_cases i <;> simp

private lemma fin2_finsupp_prod (c : Fin 2 → ℝ) (d : Fin 2 →₀ ℕ) :
    d.prod (c · ^ ·) = c 0 ^ d 0 * c 1 ^ d 1 := by
  rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ fun _ _ ↦ pow_zero _,
    Fin.prod_univ_two]

private lemma coeff_toMvPowerSeries_mul {R : Type*} [CommSemiring R] (f g : PowerSeries R)
    (m : ℕ × ℕ) :
    (f.toMvPowerSeries (0 : Fin 2) * g.toMvPowerSeries (1 : Fin 2)).coeff (pairEquivFinsupp m) =
      f.coeff m.1 * g.coeff m.2 := by
  classical
  have hs : (Finsupp.single (0 : Fin 2) m.1, Finsupp.single (1 : Fin 2) m.2) ∈
      Finset.antidiagonal (pairEquivFinsupp m) := Finset.mem_antidiagonal.mpr rfl
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single_of_mem _ hs]
  · simp [PowerSeries.coeff_toMvPowerSeries]
  · intro u hum hne
    rw [PowerSeries.coeff_toMvPowerSeries, PowerSeries.coeff_toMvPowerSeries]
    split_ifs with h0 h1
    · exfalso; apply hne
      have hu := Finset.mem_antidiagonal.mp hum
      have h0e : u.1 0 = m.1 := by
        have h20 : u.2 0 = 0 := by rw [h1, Finsupp.single_eq_of_ne (by decide)]
        simpa [Finsupp.add_apply, h20, pairEquivFinsupp] using congrArg (· 0) hu
      have h1e : u.2 1 = m.2 := by
        have h11 : u.1 1 = 0 := by rw [h0, Finsupp.single_eq_of_ne (by decide)]
        simpa [Finsupp.add_apply, h11, pairEquivFinsupp] using congrArg (· 1) hu
      exact Prod.ext (h0.trans (congrArg _ h0e)) (h1.trans (congrArg _ h1e))
    · simp
    · simp
    · simp

section ProdAmiceCore

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- Product Amice--Mahler transform `(amiceTransform μ₁)(T₁) * (amiceTransform μ₂)(T₂)`. -/
noncomputable def twoVarProdAmice
    (μ₁ μ₂ : TauCeti.LocallyAnalyticDistribution p K) : MvPowerSeries (Fin 2) K :=
  (TauCeti.LocallyAnalyticDistribution.amiceTransform μ₁).toMvPowerSeries 0 *
    (TauCeti.LocallyAnalyticDistribution.amiceTransform μ₂).toMvPowerSeries 1

/-- Unfolding lemma for `twoVarProdAmice`. -/
theorem twoVarProdAmice_def (μ₁ μ₂ : TauCeti.LocallyAnalyticDistribution p K) :
    twoVarProdAmice μ₁ μ₂ =
      (TauCeti.LocallyAnalyticDistribution.amiceTransform μ₁).toMvPowerSeries 0 *
        (TauCeti.LocallyAnalyticDistribution.amiceTransform μ₂).toMvPowerSeries 1 := by rfl

/-- `twoVarProdAmice μ₁ μ₂` converges on the open unit bidisc. -/
theorem onOpenBidisc_twoVarProdAmice [NormedAlgebra ℚ_[p] K]
    (μ₁ μ₂ : TauCeti.LocallyAnalyticDistribution p K) :
    OnOpenBidisc (twoVarProdAmice μ₁ μ₂) :=
  (onOpenBidisc_toMvPowerSeries
      (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ₁) 0).mul
    (onOpenBidisc_toMvPowerSeries
      (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ₂) 1)

/-- Kronecker product of two 1-variable distribution matrices in `MvPowerSeries (Fin 2) K`. -/
noncomputable def twoVarProductAmiceMatrix (μ₁ μ₂ : DistributionMatrix p K 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPowerSeries (Fin 2) K) :=
  Matrix.kroneckerMap twoVarProdAmice μ₁ μ₂

@[simp] theorem twoVarProductAmiceMatrix_apply (μ₁ μ₂ : DistributionMatrix p K 2)
    (i₁ i₂ j₁ j₂ : Fin 2) :
    twoVarProductAmiceMatrix μ₁ μ₂ (i₁, i₂) (j₁, j₂) = twoVarProdAmice (μ₁ i₁ j₁) (μ₂ i₂ j₂) := by
  rfl

end ProdAmiceCore

section LogDistMatrix

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Two-variable Kronecker product $\mu_{a_{p,1}} \otimes \mu_{a_{p,2}}$ represented by its
bivariate Amice--Mahler transform matrix in `MvPowerSeries (Fin 2) K`. -/
noncomputable def twoVarLogDistributionMatrix (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ)
    [Fact p.Prime] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPowerSeries (Fin 2) K) :=
  twoVarProductAmiceMatrix
    (logDistributionMatrix a_p₁ ε₁ α₁ β₁ p) (logDistributionMatrix a_p₂ ε₂ α₂ β₂ p)

/-- Unfolding lemma for `twoVarLogDistributionMatrix`. -/
theorem twoVarLogDistributionMatrix_def (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ)
    [Fact p.Prime] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] :
    twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p =
      twoVarProductAmiceMatrix
        (logDistributionMatrix a_p₁ ε₁ α₁ β₁ p) (logDistributionMatrix a_p₂ ε₂ α₂ β₂ p) := by rfl

@[simp] theorem twoVarLogDistributionMatrix_apply (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ)
    [Fact p.Prime] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K]
    (i₁ i₂ j₁ j₂ : Fin 2) :
    twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p (i₁, i₂) (j₁, j₂) =
      twoVarProdAmice (logDistributionMatrix a_p₁ ε₁ α₁ β₁ p i₁ j₁)
        (logDistributionMatrix a_p₂ ε₂ α₂ β₂ p i₂ j₂) := by rfl

/-- `twoVarLogDistributionMatrix` equals `twoVarLogMatrix`. -/
theorem twoVarLogDistributionMatrix_eq (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ)
    [Fact p.Prime] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K] :
    twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p =
      twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [twoVarLogDistributionMatrix_apply, twoVarProdAmice_def]

/-- Every entry of `twoVarLogDistributionMatrix` converges on the open unit bidisc. -/
theorem onOpenBidisc_twoVarLogDistributionMatrix (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (p : ℕ)
    [Fact p.Prime] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [NormedAlgebra ℚ_[p] K]
    (i j : Fin 2 × Fin 2) :
    OnOpenBidisc (twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p i j) := by
  rw [twoVarLogDistributionMatrix_eq]; exact onOpenBidisc_twoVarLogMatrix _ _ _ _ _ _ _ _ p i j

end LogDistMatrix

end TwoVarProdAmice

/-! ### Bivariate ball evaluation and two-variable finite Fourier inversion -/

section BivariateEvalBall

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K]

private noncomputable def ballAmiceVec (b : ℤ_[p]) (n : ℕ) : C₀(ℕ, K) :=
  (TauCeti.AnalyticStage.amiceEquiv p n K (E := K)).symm (ballStageIndicator p K b n)

omit [NormedAlgebra ℚ_[p] K] in
private lemma amiceMap_ballAmiceVec (b : ℤ_[p]) (n : ℕ) :
    TauCeti.AnalyticStage.amiceMap p n K (ballAmiceVec (K := K) b n) =
      ballStageIndicator p K b n := by
  rw [← TauCeti.AnalyticStage.amiceEquiv_apply]
  exact (TauCeti.AnalyticStage.amiceEquiv p n K (E := K)).apply_symm_apply _

omit [NormedAlgebra ℚ_[p] K] in
private lemma norm_ballAmiceVec_le_one (b : ℤ_[p]) (n m : ℕ) :
    ‖ballAmiceVec (K := K) b n m‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_coe_le_norm _ m).trans ?_
  rw [ballAmiceVec, (TauCeti.AnalyticStage.amiceEquiv p n K (E := K)).symm.norm_map,
    ballStageIndicator_def, ZeroAtInftyContinuousMap.norm_single, norm_one]

private lemma tendsto_twoVarEvalBallTerm {F : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    Tendsto (fun m : ℕ × ℕ ↦
        (Nat.factorial (m.1 / p ^ n₁) : K) * ballAmiceVec (K := K) b₁ n₁ m.1 *
          ((Nat.factorial (m.2 / p ^ n₂) : K) * ballAmiceVec (K := K) b₂ n₂ m.2) *
          F.coeff (pairEquivFinsupp m))
      cofinite (𝓝 0) := by
  have hlim := ((hF.isRestricted_amice (p := p) (n₁ + 1) (n₂ + 1)).comp
    pairEquivFinsupp.injective.tendsto_cofinite).const_mul ((p : ℝ) * p)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun m ↦ ?_) hlim
  have hf (b : ℤ_[p]) (n k : ℕ) :
      ‖(Nat.factorial (k / p ^ n) : K) * ballAmiceVec (K := K) b n k‖ ≤
        (p : ℝ) * TauCeti.amiceRadius p (n + 1) ^ k := by
    have hfac : ‖((Nat.factorial (k / p ^ n) : ℕ) : K)‖ ≤
        (p : ℝ) * TauCeti.amiceRadius p (n + 1) ^ k := by
      rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
      exact TauCeti.norm_factorial_le_mul_amiceRadius_succ_pow n k
    exact (norm_mul_le _ _).trans (mul_le_mul hfac (norm_ballAmiceVec_le_one b n k) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (TauCeti.amiceRadius_pos (p := p) _).le _))
      |>.trans_eq (mul_one _))
  have h12 := mul_le_mul (hf b₁ n₁ m.1) (hf b₂ n₂ m.2) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (TauCeti.amiceRadius_pos (p := p) _).le _))
  refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans h12)
    (norm_nonneg (F.coeff (pairEquivFinsupp m))))).trans_eq ?_
  dsimp only [Function.comp_def]; rw [fin2_finsupp_prod]; simp [pairEquivFinsupp]; ring

/-- Bivariate ball evaluation of $F(T_1, T_2)$ on $(b_1 + p^{n_1}\mathbb{Z}_p) \times
(b_2 + p^{n_2}\mathbb{Z}_p)$. -/
noncomputable def twoVarEvalBall (F : MvPowerSeries (Fin 2) K) (_hF : OnOpenBidisc F)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) : K :=
  ∑' m : ℕ × ℕ,
    (Nat.factorial (m.1 / p ^ n₁) : K) *
        (TauCeti.AnalyticStage.amiceEquiv p n₁ K (E := K)).symm (ballStageIndicator p K b₁ n₁) m.1 *
      ((Nat.factorial (m.2 / p ^ n₂) : K) *
        (TauCeti.AnalyticStage.amiceEquiv p n₂ K (E := K)).symm
          (ballStageIndicator p K b₂ n₂) m.2) *
      F.coeff (Finsupp.single 0 m.1 + Finsupp.single 1 m.2)

omit [NormedAlgebra ℚ_[p] K] in
/-- Unfolding lemma for `twoVarEvalBall`. -/
theorem twoVarEvalBall_def (F : MvPowerSeries (Fin 2) K) (hF : OnOpenBidisc F)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    twoVarEvalBall F hF b₁ b₂ n₁ n₂ =
      ∑' m : ℕ × ℕ,
        (Nat.factorial (m.1 / p ^ n₁) : K) *
            (TauCeti.AnalyticStage.amiceEquiv p n₁ K (E := K)).symm
              (ballStageIndicator p K b₁ n₁) m.1 *
          ((Nat.factorial (m.2 / p ^ n₂) : K) *
            (TauCeti.AnalyticStage.amiceEquiv p n₂ K (E := K)).symm
              (ballStageIndicator p K b₂ n₂) m.2) *
          F.coeff (Finsupp.single 0 m.1 + Finsupp.single 1 m.2) := by rfl

private lemma summable_twoVarEvalBall {F : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    Summable fun m : ℕ × ℕ ↦
      (Nat.factorial (m.1 / p ^ n₁) : K) * ballAmiceVec (K := K) b₁ n₁ m.1 *
        ((Nat.factorial (m.2 / p ^ n₂) : K) * ballAmiceVec (K := K) b₂ n₂ m.2) *
        F.coeff (pairEquivFinsupp m) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_twoVarEvalBallTerm hF b₁ b₂ n₁ n₂)

/-- Subtraction compatibility for `twoVarEvalBall` on open-unit-bidisc series. -/
theorem twoVarEvalBall_sub {F G : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F)
    (hG : OnOpenBidisc G) (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    twoVarEvalBall (F - G) (hF.sub hG) b₁ b₂ n₁ n₂ =
      twoVarEvalBall F hF b₁ b₂ n₁ n₂ - twoVarEvalBall G hG b₁ b₂ n₁ n₂ := by
  rw [twoVarEvalBall_def, twoVarEvalBall_def, twoVarEvalBall_def]
  exact (((summable_twoVarEvalBall hF b₁ b₂ n₁ n₂).hasSum.sub
    (summable_twoVarEvalBall hG b₁ b₂ n₁ n₂).hasSum).congr_fun fun m ↦ by
      simp [pairEquivFinsupp, ballAmiceVec, mul_sub]).tsum_eq

omit [NormedAlgebra ℚ_[p] K] in
/-- `twoVarEvalBall` factors multiplicatively on `twoVarProdAmice μ₁ μ₂`. -/
theorem twoVarEvalBall_twoVarProdAmice (μ₁ μ₂ : TauCeti.LocallyAnalyticDistribution p K)
    (h : OnOpenBidisc (twoVarProdAmice μ₁ μ₂)) (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    twoVarEvalBall (twoVarProdAmice μ₁ μ₂) h b₁ b₂ n₁ n₂ =
      evalBall μ₁ b₁ n₁ * evalBall μ₂ b₂ n₂ := by
  have hs (μ : TauCeti.LocallyAnalyticDistribution p K) (b : ℤ_[p]) (n : ℕ) :
      HasSum (fun m ↦ (Nat.factorial (m / p ^ n) : K) * ballAmiceVec (K := K) b n m *
        (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff m) (evalBall μ b n) := by
    rw [evalBall_eq_stage, ← amiceMap_ballAmiceVec b n]
    exact ((TauCeti.LocallyAnalyticDistribution.stage n μ).hasSum
      (TauCeti.AnalyticStage.hasSum_amiceMap K _)).congr_fun fun m ↦
        (TauCeti.LocallyAnalyticDistribution.stage_amiceTerm _ _ _ _).symm
  have : NonarchimedeanRing K := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  rw [twoVarEvalBall_def]
  exact (((hs μ₁ b₁ n₁).mul_of_nonarchimedean (hs μ₂ b₂ n₂)).congr_fun fun m ↦ by
    have hc : (twoVarProdAmice μ₁ μ₂).coeff (Finsupp.single 0 m.1 + Finsupp.single 1 m.2) =
        (TauCeti.LocallyAnalyticDistribution.amiceTransform μ₁).coeff m.1 *
          (TauCeti.LocallyAnalyticDistribution.amiceTransform μ₂).coeff m.2 := by
      rw [twoVarProdAmice_def]; exact coeff_toMvPowerSeries_mul _ _ m
    simp only [ballAmiceVec] at *; rw [hc]; ring).tsum_eq

/-- Entrywise `twoVarEvalBall` of a `MvPowerSeries (Fin 2) K` matrix on `OnOpenBidisc`. -/
noncomputable def matrixTwoVarEvalBall {ι κ : Type*}
    (F : Matrix ι κ (MvPowerSeries (Fin 2) K)) (hF : ∀ i j, OnOpenBidisc (F i j))
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) : Matrix ι κ K :=
  Matrix.of fun i j ↦ twoVarEvalBall (F i j) (hF i j) b₁ b₂ n₁ n₂

omit [NormedAlgebra ℚ_[p] K] in
@[simp] theorem matrixTwoVarEvalBall_apply {ι κ : Type*}
    (F : Matrix ι κ (MvPowerSeries (Fin 2) K)) (hF : ∀ i j, OnOpenBidisc (F i j))
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) (i : ι) (j : κ) :
    matrixTwoVarEvalBall F hF b₁ b₂ n₁ n₂ i j = twoVarEvalBall (F i j) (hF i j) b₁ b₂ n₁ n₂ := by
  rfl

omit [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] in
private lemma continuous_algebraMap_padicInt (R : Type*) [TopologicalSpace R] [Ring R]
    [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] : Continuous (algebraMap ℤ_[p] R) := by
  rw [show (algebraMap ℤ_[p] R : ℤ_[p] → R) = fun z ↦ z • (1 : R) from
    funext Algebra.algebraMap_eq_smul_one]
  exact continuous_id.smul continuous_const

omit [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] in
private lemma algebraMap_padicInt_smul {L : Type*} [NontriviallyNormedField L] [Algebra ℤ_[p] L]
    [IsBoundedSMul ℤ_[p] L] [NormedAlgebra K L] (r : ℤ_[p]) (x : K) :
    algebraMap K L (r • x) = r • algebraMap K L x := by
  have heq : (fun z : ℤ_[p] ↦ algebraMap K L (algebraMap ℤ_[p] K z)) = algebraMap ℤ_[p] L :=
    PadicInt.denseRange_natCast.equalizer
      ((continuous_algebraMap K L).comp (continuous_algebraMap_padicInt K))
      (continuous_algebraMap_padicInt L) (by ext m; simp)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, congrFun heq r]

omit [NormedAlgebra ℚ_[p] K] in
private lemma ballAmiceVec_map {L : Type*} [NontriviallyNormedField L] [Algebra ℤ_[p] L]
    [IsBoundedSMul ℤ_[p] L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (n : ℕ) (b : ℤ_[p]) (m : ℕ) :
    ballAmiceVec (K := L) b n m = algebraMap K L (ballAmiceVec (K := K) b n m) := by
  let vL : C₀(ℕ, L) := ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun k ↦ algebraMap K L (ballAmiceVec (K := K) b n k)) <| by
      have h0 := ((continuous_algebraMap K L).tendsto 0).comp
        (ballAmiceVec (K := K) b n).tendsto_cofinite
      rwa [map_zero] at h0
  have hmap : TauCeti.AnalyticStage.amiceMap p n L vL = ballStageIndicator p L b n := by
    ext i
    have hK := TauCeti.AnalyticStage.hasSum_amiceMap_apply K (ballAmiceVec (K := K) b n) i
    rw [amiceMap_ballAmiceVec, ballStageIndicator_apply] at hK
    have hite : algebraMap K L (if i = (PadicInt.toZModPow n b, 0) then (1 : K) else 0) =
        if i = (PadicInt.toZModPow n b, 0) then (1 : L) else 0 := by split_ifs <;> simp
    refine (TauCeti.AnalyticStage.hasSum_amiceMap_apply L vL i).unique ?_
    rw [ballStageIndicator_apply, ← hite]
    exact (hK.map (algebraMap K L) (continuous_algebraMap K L)).congr_fun fun k ↦ by
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact (algebraMap_padicInt_smul (p := p) (L := L) _ (ballAmiceVec (K := K) b n k)).symm
  have hvL : vL = ballAmiceVec (K := L) b n := by
    rw [ballAmiceVec, ← hmap, ← TauCeti.AnalyticStage.amiceEquiv_apply,
      (TauCeti.AnalyticStage.amiceEquiv p n L (E := L)).symm_apply_apply]
  simpa [vL] using congrFun (congrArg DFunLike.coe hvL.symm) m

/-- Scalar extension commutes with `twoVarEvalBall`. -/
theorem twoVarEvalBall_map {L : Type*} [NontriviallyNormedField L] [Algebra ℤ_[p] L]
    [IsBoundedSMul ℤ_[p] L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L]
    [NormedAlgebra K L] {F : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    twoVarEvalBall (F.map (algebraMap K L)) hF.map b₁ b₂ n₁ n₂ =
      algebraMap K L (twoVarEvalBall F hF b₁ b₂ n₁ n₂) := by
  have hsumK := (summable_twoVarEvalBall hF b₁ b₂ n₁ n₂).hasSum.map
    (algebraMap K L) (continuous_algebraMap K L)
  rw [twoVarEvalBall_def, twoVarEvalBall_def]
  refine (summable_twoVarEvalBall (K := L) hF.map b₁ b₂ n₁ n₂).hasSum.unique
    (hsumK.congr_fun fun m ↦ ?_)
  simp only [Function.comp_def, MvPowerSeries.coeff_map, map_mul, map_natCast,
    ← ballAmiceVec_map (K := K) (L := L)]

private lemma mem_nthRoots_pow_eq_one {L : Type*} [CommRing L] [IsDomain L]
    {n : ℕ} {ζ : L} (hζ : ζ ∈ nthRootsFinset (p ^ n) (1 : L)) :
    ζ ^ (p ^ n) = 1 :=
  (mem_nthRootsFinset (pow_pos hp.out.pos n) 1).mp hζ

private lemma mem_nthRoots_norm_sub_one_lt_amiceRadius {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L] {n : ℕ} {ζ : L}
    (hζ : ζ ∈ nthRootsFinset (p ^ n) (1 : L)) :
    ‖ζ - 1‖ < TauCeti.amiceRadius p n :=
  norm_sub_one_lt_amiceRadius_of_pow_eq_one (mem_nthRoots_pow_eq_one hζ)

private lemma mem_nthRoots_norm_sub_one_lt_one {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L] {n : ℕ} {ζ : L}
    (hζ : ζ ∈ nthRootsFinset (p ^ n) (1 : L)) : ‖ζ - 1‖ < 1 :=
  (mem_nthRoots_norm_sub_one_lt_amiceRadius hζ).trans (TauCeti.amiceRadius_lt_one n)

private lemma factorial_mul_ballAmiceVec_eq_fourier (b : ℤ_[p]) {n : ℕ} {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n)) (m : ℕ) :
    (Nat.factorial (m / p ^ n) : K) * ballAmiceVec (K := K) b n m =
      ((p : K) ^ n)⁻¹ * ∑ ζ ∈ nthRootsFinset (p ^ n) (1 : K),
        (ζ⁻¹) ^ (PadicInt.toZModPow n b).val * (ζ - 1) ^ m := by
  have hchar {ζ : K} (hζ : ζ ^ (p ^ n) = 1) :
      (Nat.factorial (m / p ^ n) : K) *
        (TauCeti.AnalyticStage.amiceEquiv p n K (E := K)).symm
          (TauCeti.AnalyticStage.addCharExpansion p n (ζ - 1)
            (norm_sub_one_lt_amiceRadius_of_pow_eq_one hζ)) m = (ζ - 1) ^ m := by
    let c : C₀(ℕ, K) := ZeroAtInftyContinuousMap.mkOfDiscrete
      (TauCeti.amiceCharCoeff p n (ζ - 1)) <| Nat.cofinite_eq_atTop ▸
        TauCeti.tendsto_amiceCharCoeff (norm_sub_one_lt_amiceRadius_of_pow_eq_one hζ)
    have hexp : TauCeti.AnalyticStage.addCharExpansion p n (ζ - 1)
        (norm_sub_one_lt_amiceRadius_of_pow_eq_one hζ) =
        TauCeti.AnalyticStage.amiceEquiv p n K (E := K) c := by
      rw [TauCeti.AnalyticStage.amiceEquiv_apply]; ext i
      rw [TauCeti.AnalyticStage.addCharExpansion_apply, TauCeti.AnalyticStage.amiceMap_apply,
        ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    rw [hexp, (TauCeti.AnalyticStage.amiceEquiv p n K (E := K)).symm_apply_apply]
    simpa [c, ← nsmul_eq_mul] using TauCeti.factorial_smul_amiceCharCoeff n (ζ - 1) m
  have hm := congrFun (congrArg DFunLike.coe <| congrArg
    (TauCeti.AnalyticStage.amiceEquiv p n K (E := K)).symm
      (ballStageIndicator_eq_inv_pow_mul_sum_addCharExpansion b hζ₀)) m
  simp only [map_smul, map_sum, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hm
  change ballAmiceVec (K := K) b n m = _ at hm
  rw [hm, mul_left_comm, Finset.mul_sum]; congr 1
  rw [← Finset.sum_attach (nthRootsFinset (p ^ n) (1 : K))]
  exact Finset.sum_congr rfl fun ζ _ ↦ by rw [mul_left_comm, hchar (mem_nthRoots_pow_eq_one ζ.2)]

/-- **Two-variable finite Fourier inversion** over $\mu_{p^{n_1}} \times \mu_{p^{n_2}}$. -/
theorem twoVarEvalBall_eq_inv_pow_mul_sum {F : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F)
    (b₁ b₂ : ℤ_[p]) {n₁ n₂ : ℕ} {ζ₀₁ ζ₀₂ : K}
    (hζ₀₁ : IsPrimitiveRoot ζ₀₁ (p ^ n₁)) (hζ₀₂ : IsPrimitiveRoot ζ₀₂ (p ^ n₂)) :
    twoVarEvalBall F hF b₁ b₂ n₁ n₂ =
      ((p : K) ^ (n₁ + n₂))⁻¹ *
        ∑ ζ₁ ∈ Polynomial.nthRootsFinset (p ^ n₁) (1 : K),
          ∑ ζ₂ ∈ Polynomial.nthRootsFinset (p ^ n₂) (1 : K),
            (ζ₁⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val *
              (ζ₂⁻¹) ^ (PadicInt.toZModPow n₂ b₂).val *
              twoVarEvalAt F (ζ₁ - 1) (ζ₂ - 1) := by
  have hsumF (ζ₁ : K) (hζ₁ : ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : K))
      (ζ₂ : K) (hζ₂ : ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : K)) :
      HasSum (fun m : ℕ × ℕ ↦ (ζ₁ - 1) ^ m.1 * (ζ₂ - 1) ^ m.2 * F.coeff (pairEquivFinsupp m))
        (twoVarEvalAt F (ζ₁ - 1) (ζ₂ - 1)) :=
    ((pairEquivFinsupp.hasSum_iff).mpr (hF.hasSum_twoVarEvalAt
      (mem_nthRoots_norm_sub_one_lt_one hζ₁) (mem_nthRoots_norm_sub_one_lt_one hζ₂))).congr_fun
      fun m ↦ by simp [pairEquivFinsupp]; ring
  have hsum_dbl : HasSum (fun m : ℕ × ℕ ↦
      ((p : K) ^ (n₁ + n₂))⁻¹ *
        ∑ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : K), ∑ ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : K),
          (ζ₁⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val * (ζ₂⁻¹) ^ (PadicInt.toZModPow n₂ b₂).val *
            ((ζ₁ - 1) ^ m.1 * (ζ₂ - 1) ^ m.2 * F.coeff (pairEquivFinsupp m)))
      (((p : K) ^ (n₁ + n₂))⁻¹ *
        ∑ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : K), ∑ ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : K),
          (ζ₁⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val * (ζ₂⁻¹) ^ (PadicInt.toZModPow n₂ b₂).val *
            twoVarEvalAt F (ζ₁ - 1) (ζ₂ - 1)) := by
    simpa only [smul_eq_mul] using (hasSum_sum fun ζ₁ hζ₁ ↦ hasSum_sum fun ζ₂ hζ₂ ↦
      (hsumF ζ₁ hζ₁ ζ₂ hζ₂).const_smul ((ζ₁⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val *
        (ζ₂⁻¹) ^ (PadicInt.toZModPow n₂ b₂).val)).const_smul ((p : K) ^ (n₁ + n₂))⁻¹
  rw [twoVarEvalBall_def]
  refine (summable_twoVarEvalBall hF b₁ b₂ n₁ n₂).hasSum.unique (hsum_dbl.congr_fun fun m ↦ ?_)
  have h1 := factorial_mul_ballAmiceVec_eq_fourier b₁ hζ₀₁ m.1
  have h2 := factorial_mul_ballAmiceVec_eq_fourier b₂ hζ₀₂ m.2
  change _ * ballAmiceVec (K := K) b₁ n₁ m.1 = _ at h1
  change _ * ballAmiceVec (K := K) b₂ n₂ m.2 = _ at h2
  rw [h1, h2, pow_add, mul_inv]; simp only [pairEquivFinsupp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ζ₁ _ ↦ Finset.sum_congr rfl fun ζ₂ _ ↦ by ring

/-- Kronecker factorization of `matrixTwoVarEvalBall` on `twoVarLogDistributionMatrix`. -/
theorem matrixTwoVarEvalBall_twoVarLogDist_eq_kronecker
    (a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K) (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    matrixTwoVarEvalBall (twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p)
        (onOpenBidisc_twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p) b₁ b₂ n₁ n₂ =
      matrixEvalBall (logDistributionMatrix a_p₁ ε₁ α₁ β₁ p) b₁ n₁ ⊗ₖ
        matrixEvalBall (logDistributionMatrix a_p₂ ε₂ α₂ β₂ p) b₂ n₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h := onOpenBidisc_twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p (i₁, i₂) (j₁, j₂)
  rw [twoVarLogDistributionMatrix_apply] at h
  rw [matrixTwoVarEvalBall_apply, Matrix.kronecker_apply, matrixEvalBall_apply,
    matrixEvalBall_apply, ← twoVarEvalBall_twoVarProdAmice _ _ h b₁ b₂ n₁ n₂]
  simp_rw [twoVarLogDistributionMatrix_apply]

/-- **Two-variable chromatic Kronecker ball formula** on $(b_1 + p^{n_1}\mathbb{Z}_p) \times
(b_2 + p^{n_2}\mathbb{Z}_p)$. -/
theorem matrixTwoVarEvalBall_twoVarLogDistributionMatrix
    {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    matrixTwoVarEvalBall (twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p)
        (onOpenBidisc_twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p) b₁ b₂ n₁ n₂ =
      (runLengthMatrixProduct a_p₁ ε₁ (zeroRunLengths (padicDigitsList b₁ n₁)) ⊗ₖ
          runLengthMatrixProduct a_p₂ ε₂ (zeroRunLengths (padicDigitsList b₂ n₂))) *
        (rootMatrix a_p₁ ε₁ α₁ β₁ p n₁ ⊗ₖ rootMatrix a_p₂ ε₂ α₂ β₂ p n₂) := by
  rw [matrixTwoVarEvalBall_twoVarLogDist_eq_kronecker,
    matrixEvalBall_logDistributionMatrix h₁ hε₁ ha₁ b₁ n₁,
    matrixEvalBall_logDistributionMatrix h₂ hε₂ ha₂ b₂ n₂, Matrix.mul_kronecker_mul]

end BivariateEvalBall

end Papers.arxiv_2211_08334

end
