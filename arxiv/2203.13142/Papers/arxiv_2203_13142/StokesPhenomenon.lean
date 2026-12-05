module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.BorelAsymptotics
public import Papers.arxiv_2203_13142.WeakSolutions
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Proposition 7.3 Asymptotics and the Stokes Phenomenon (Theorems 7.8–7.9, Remark 7.10)

This module completes Section 7.4 (Proposition 7.3, Eq. (7.51)) and formalizes Sections 7.5–7.6
(Theorems 7.8 and 7.9 and Remark 7.10, `Stokes2DToda-20220324f.tex`, lines 1512–1517 and
1608–1758) of Carlet–Hernández Iglesias (`arXiv:2203.13142v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2203_13142.specialContinuousU`,
  `Papers.arxiv_2203_13142.formalSolCoeffWeak`,
  `Papers.arxiv_2203_13142.formalSolCoeffWeak_eq_asympCoeffCircle`: continuous canonical
  coordinate `u_p = v + 2 e^u / p` and formal weak solution coefficients `r_p^k` at the special
  point `λ̂₀ = (z, v, u)`, matching `continuousU` and `asympCoeffCircle`.
* `Papers.arxiv_2203_13142.hasAllOrdersPoincareExpansion_weakSolDsUniv`,
  `Papers.arxiv_2203_13142.hasAllOrdersPoincareExpansion_weakSolDsUniv_sub_two_pi_I`:
  all-orders Poincaré asymptotics `ds_p(ζ) ~ dy_p^{formal}(ζ)` on the `3π`-sector
  `|arg ζ + θ₀| < 3π / 2` and its `-2πi`-shifted counterpart (Proposition 7.3, Eq. (7.51)).
* `Papers.arxiv_2203_13142.pairStokesLine`,
  `Papers.arxiv_2203_13142.exp_dominant_of_mem_Ioo`,
  `Papers.arxiv_2203_13142.stokesMatrixPlus`, `Papers.arxiv_2203_13142.stokesMatrixMinus`,
  `Papers.arxiv_2203_13142.pairSolRightUniv`, `Papers.arxiv_2203_13142.pairSolLeftUniv`,
  `Papers.arxiv_2203_13142.pairSolRightUniv_asymptotics`,
  `Papers.arxiv_2203_13142.pairSolLeftUniv_asymptotics`,
  `Papers.arxiv_2203_13142.pairSolLeftUniv_eq_right_mul_stokesPlus`,
  `Papers.arxiv_2203_13142.pairSolLeftUniv_add_two_pi_I_eq_right_mul_stokesMinus`:
  Stokes line, exponential dominance, pair solutions `Y_{right/left}`, and partial `2 × 2`
  Stokes matrices `S_±` (Theorem 7.8, Eqs. (7.63)–(7.69)).
* `Papers.arxiv_2203_13142.familySolRightUniv`, `Papers.arxiv_2203_13142.familySolLeftUniv`,
  `Papers.arxiv_2203_13142.familySolRightUniv_asymptotics`,
  `Papers.arxiv_2203_13142.familySolLeftUniv_asymptotics`,
  `Papers.arxiv_2203_13142.familySolLeftUniv_eq_stokesPlus`,
  `Papers.arxiv_2203_13142.familySolLeftUniv_add_two_pi_I_eq_stokesMinus`:
  fundamental families of weak solutions and infinite-dimensional Stokes jump formulas
  (Theorem 7.9, Eqs. (7.71)–(7.75)).
* `Papers.arxiv_2203_13142.stokesChi`, `Papers.arxiv_2203_13142.stokesOpPlus`,
  `Papers.arxiv_2203_13142.stokesOpMinus`,
  `Papers.arxiv_2203_13142.stokesOpPlus_transpose_integral`:
  Stokes operators and transpose symmetry (Remark 7.10, Eqs. (7.76)–(7.79)).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

/-! ### 1. Special-Point Formal Weak Solutions & Proposition 7.3 Asymptotics (§7.4, Eq. (7.51)) -/

/-- Continuous canonical coordinate `u_p = v + 2 e^u / p` at the special point `λ̂₀ = (z, v, u)`
for `p = e^{i θ_p}`. -/
def specialContinuousU (v u : ℂ) (θ_p : ℝ) : ℂ :=
  v + 2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)

/-- Unapplied definitional equation for `specialContinuousU`. -/
theorem specialContinuousU_def :
    specialContinuousU = fun (v u : ℂ) (θ_p : ℝ) ↦
      v + 2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) := by
  rfl

/-- Pointwise evaluation formula for `specialContinuousU`. -/
@[simp] theorem specialContinuousU_apply (v u : ℂ) (θ_p : ℝ) :
    specialContinuousU v u θ_p = v + 2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) := by
  rfl

/-- `specialContinuousU v u θ_p` agrees with `continuousU (specialPoint v u hu) (exp (i θ_p))`. -/
theorem specialContinuousU_eq_continuousU (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (θ_p : ℝ) :
    specialContinuousU v u θ_p =
      continuousU (specialPoint v u hu) (Complex.exp ((θ_p : ℂ) * Complex.I)) := by
  set p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  have hp : p ∈ unitCircle := mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p)
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hp0_proj : projLe 0 coordZ = 0 := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projLe, laurentCoeff_coordZ, map_zero]
    split_ifs <;> first | omega | rfl
  have hsig : wCoordSigma (specialPoint v u hu) = 1 + Complex.exp u • coordZInv ^ 2 := by
    rw [wCoordSigma_def, todaSigma_def, todaW_wCoordToManifold, todaLambda_wCoordToManifold,
      show (specialPoint v u hu).toWCoordPoint.w = coordZ from specialPoint_w v u hu,
      derivCircle_coordZ, divCircle_one, wCoordLambda_def,
      show (specialPoint v u hu).toWCoordPoint.w = coordZ from specialPoint_w v u hu,
      show (specialPoint v u hu).toWCoordPoint.v = v from specialPoint_v v u hu,
      show (specialPoint v u hu).toWCoordPoint.u = u from specialPoint_u v u hu, hp0_proj,
      zero_add, map_sub, map_sub, derivCircle_coordZ, derivCircle_algebraMap, sub_zero,
      derivCircle.map_smul, derivCircle_coordZInv, smul_neg, sub_neg_eq_add]
  have hlam : wCoordLambda (specialPoint v u hu).toWCoordPoint =
      coordZ - algebraMap ℂ HolomorphicCircle v - Complex.exp u • coordZInv := by
    rw [wCoordLambda_def,
      show (specialPoint v u hu).toWCoordPoint.w = coordZ from specialPoint_w v u hu,
      show (specialPoint v u hu).toWCoordPoint.v = v from specialPoint_v v u hu,
      show (specialPoint v u hu).toWCoordPoint.u = u from specialPoint_u v u hu, hp0_proj, zero_add]
  rw [continuousU_eq_continuousUCircle, continuousUCircle_def, hsig, hlam,
    show (specialPoint v u hu).w = coordZ from specialPoint_w v u hu,
    evalCircle_sub, evalCircle_mul, evalCircle_add, evalCircle_one hp, evalCircle_smul,
    evalCircle_pow _ _ hp, evalCircle_coordZInv hp, evalCircle_coordZ hp, evalCircle_sub,
    evalCircle_sub, evalCircle_coordZ hp, evalCircle_algebraMap _ hp, evalCircle_smul,
    evalCircle_coordZInv hp, specialContinuousU_apply]
  dsimp only [p]
  field_simp [hp0]
  ring

/-- Formal weak solution coefficient `r_p^k ∈ TodaWeakCotangent` at the special point
`λ̂₀ = (z, v, u)` for `p = e^{i θ_p}` (Lemma 7.1, Eqs. (7.13)–(7.16)). -/
def formalSolCoeffWeak (_v u : ℂ) (θ_p : ℝ) (k : ℕ) : TodaWeakCotangent :=
  let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  weakCotangentOfCoeffs
    (fun m ↦ (1 / 2 : ℂ) *
      (if 1 ≤ m then 1 + Complex.exp u / p ^ 2 else Complex.exp u / p ^ 2) *
      p ^ m * sqrtPDivExp u θ_p * formalPhiCoeff u p m k)
    ((1 / 2 : ℂ) * sqrtPDivExp u θ_p * formalPhiCoeff u p 0 k)
    ((1 / 2 : ℂ) * sqrtExpDivP u θ_p * formalPhiCoeff u p (-1) k)

/-- Unapplied definitional equation for `formalSolCoeffWeak`. -/
theorem formalSolCoeffWeak_def :
    formalSolCoeffWeak = fun (_v u : ℂ) (θ_p : ℝ) (k : ℕ) ↦
      let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
      weakCotangentOfCoeffs
        (fun m ↦ (1 / 2 : ℂ) *
          (if 1 ≤ m then 1 + Complex.exp u / p ^ 2 else Complex.exp u / p ^ 2) *
          p ^ m * sqrtPDivExp u θ_p * formalPhiCoeff u p m k)
        ((1 / 2 : ℂ) * sqrtPDivExp u θ_p * formalPhiCoeff u p 0 k)
        ((1 / 2 : ℂ) * sqrtExpDivP u θ_p * formalPhiCoeff u p (-1) k) := by
  rfl

/-- Evaluation of `formalSolCoeffWeak` on `testBasisZ m`. -/
@[simp] theorem formalSolCoeffWeak_testBasisZ (v u : ℂ) (θ_p : ℝ) (k : ℕ) (m : ℤ) :
    formalSolCoeffWeak v u θ_p k (testBasisZ m) =
      (1 / 2 : ℂ) *
        (if 1 ≤ m then 1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2
         else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
        Complex.exp ((θ_p : ℂ) * Complex.I) ^ m * sqrtPDivExp u θ_p *
        formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) m k := by
  exact weakCotangentOfCoeffs_testBasisZ _ _ _ m

/-- Evaluation of `formalSolCoeffWeak` on `testBasisV`. -/
@[simp] theorem formalSolCoeffWeak_testBasisV (v u : ℂ) (θ_p : ℝ) (k : ℕ) :
    formalSolCoeffWeak v u θ_p k testBasisV =
      (1 / 2 : ℂ) * sqrtPDivExp u θ_p *
        formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) 0 k := by
  exact weakCotangentOfCoeffs_testBasisV _ _ _

/-- Evaluation of `formalSolCoeffWeak` on `testBasisU`. -/
@[simp] theorem formalSolCoeffWeak_testBasisU (v u : ℂ) (θ_p : ℝ) (k : ℕ) :
    formalSolCoeffWeak v u θ_p k testBasisU =
      (1 / 2 : ℂ) * sqrtExpDivP u θ_p *
        formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) (-1) k := by
  exact weakCotangentOfCoeffs_testBasisU _ _ _

/-- `formalSolCoeffWeak v u θ_p k` matches the restriction of `asympCoeffCircle` at the special
point `λ̂₀ = (z, v, u)` to `TodaTestTangent` (Lemma 7.1, Eqs. (7.13)–(7.16)). -/
theorem formalSolCoeffWeak_eq_asympCoeffCircle (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (k : ℕ) (X : TodaTestTangent) :
    formalSolCoeffWeak v u θ_p k X =
      asympCoeffCircle (specialPoint v u hu) (Complex.exp ((θ_p : ℂ) * Complex.I))
        (mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p))
        (-Complex.exp (-(θ_p : ℂ) * Complex.I) * Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2))
        k (testToWTangent X) := by
  conv_lhs => rw [testTangent_eq_sum X]
  conv_rhs => rw [testTangent_eq_sum X]
  simp only [map_add, map_sum, map_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_)
  · by_cases hm : 1 ≤ m
    · rw [asympCoeffCircle_specialPoint_testBasisZ_pos v u hu θ_p hm k,
        formalSolCoeffWeak_testBasisZ, sqrtPDivExp_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    · have hm0 : m ≤ 0 := by omega
      rw [asympCoeffCircle_specialPoint_testBasisZ_nonpos v u hu θ_p hm0 k,
        formalSolCoeffWeak_testBasisZ, sqrtPDivExp_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  · rw [asympCoeffCircle_specialPoint_testBasisV v u hu θ_p k,
      formalSolCoeffWeak_testBasisV, sqrtPDivExp_apply]
  · rw [asympCoeffCircle_specialPoint_testBasisU v u hu θ_p k,
      formalSolCoeffWeak_testBasisU, sqrtExpDivP_apply]

private lemma exp_neg_specialContinuousU_mul_exp_v (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) * Complex.exp (Complex.exp η * v) =
      Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) := by
  rw [← Complex.exp_add, specialContinuousU_apply]
  congr 1; ring

/-- Normalized `weakSolDsUniv` on `testBasisZ m` expressed via `borelSumPhiUniv`. -/
theorem exp_mul_weakSolDsUniv_testBasisZ (v u : ℂ) (θ_p : ℝ) (η : ℂ) (m : ℤ) :
    Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
        weakSolDsUniv v u θ_p η (testBasisZ m) =
      (1 / 2 : ℂ) *
        (if 1 ≤ m then 1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2
         else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
        Complex.exp ((θ_p : ℂ) * Complex.I) ^ m * sqrtPDivExp u θ_p *
        borelSumPhiUniv u θ_p m η := by
  rw [weakSolDsUniv_testBasisZ, borelSumPhiUniv_apply, besselArgUniv_apply]
  have h1 : (if 1 ≤ m then Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2 + 1
      else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) =
      (if 1 ≤ m then 1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2
       else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) := by
    split_ifs <;> ring
  rw [h1,
    show Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
        ((Complex.I * (Real.pi : ℂ))⁻¹ *
          (if 1 ≤ m then 1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2
           else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
          Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
          Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
          Complex.besselKUniv m
            (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))) =
        (Complex.I * (Real.pi : ℂ))⁻¹ *
          (if 1 ≤ m then 1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2
           else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
          Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
          (Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
            Complex.exp (Complex.exp η * v)) * Complex.exp (η / 2) *
          Complex.besselKUniv m
            (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) by
      ring,
    exp_neg_specialContinuousU_mul_exp_v]
  have hsqrt := sqrtPDivExp_mul_sqrtExpDivP u θ_p
  have hdiv : (1 / 2 : ℂ) * (2 / (Complex.I * (Real.pi : ℂ))) = (Complex.I * (Real.pi : ℂ))⁻¹ := by
    rw [div_eq_mul_inv]; ring
  set C : ℂ := (if 1 ≤ m then 1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2
      else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
    Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
    Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
    Complex.exp (η / 2) *
    Complex.besselKUniv m
      (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))
  calc (Complex.I * (Real.pi : ℂ))⁻¹ *
        (if 1 ≤ m then 1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2
         else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
        Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
        Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
        Complex.exp (η / 2) *
        Complex.besselKUniv m
          (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))
      = ((Complex.I * (Real.pi : ℂ))⁻¹ * 1) * C := by dsimp only [C]; ring
    _ = ((1 / 2 : ℂ) * (2 / (Complex.I * (Real.pi : ℂ))) *
          (sqrtPDivExp u θ_p * sqrtExpDivP u θ_p)) * C := by rw [hdiv, hsqrt]
    _ = _ := by dsimp only [C]; ring

/-- Normalized `weakSolDsUniv` on `testBasisV` expressed via `borelSumPhiUniv`. -/
theorem exp_mul_weakSolDsUniv_testBasisV (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
        weakSolDsUniv v u θ_p η testBasisV =
      (1 / 2 : ℂ) * sqrtPDivExp u θ_p * borelSumPhiUniv u θ_p 0 η := by
  rw [weakSolDsUniv_testBasisV, borelSumPhiUniv_apply, besselArgUniv_apply,
    show Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
        ((Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
          Complex.besselKUniv 0
            (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))) =
        (Complex.I * (Real.pi : ℂ))⁻¹ *
          (Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
            Complex.exp (Complex.exp η * v)) * Complex.exp (η / 2) *
          Complex.besselKUniv 0
            (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) by
      ring,
    exp_neg_specialContinuousU_mul_exp_v]
  have hsqrt := sqrtPDivExp_mul_sqrtExpDivP u θ_p
  have hdiv : (1 / 2 : ℂ) * (2 / (Complex.I * (Real.pi : ℂ))) = (Complex.I * (Real.pi : ℂ))⁻¹ := by
    rw [div_eq_mul_inv]; ring
  set C : ℂ :=
    Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
    Complex.exp (η / 2) *
    Complex.besselKUniv 0
      (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))
  calc (Complex.I * (Real.pi : ℂ))⁻¹ *
        Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
        Complex.exp (η / 2) *
        Complex.besselKUniv 0
          (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))
      = ((Complex.I * (Real.pi : ℂ))⁻¹ * 1) * C := by dsimp only [C]; ring
    _ = ((1 / 2 : ℂ) * (2 / (Complex.I * (Real.pi : ℂ))) *
          (sqrtPDivExp u θ_p * sqrtExpDivP u θ_p)) * C := by rw [hdiv, hsqrt]
    _ = _ := by dsimp only [C]; ring

/-- Normalized `weakSolDsUniv` on `testBasisU` expressed via `borelSumPhiUniv`. -/
theorem exp_mul_weakSolDsUniv_testBasisU (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
        weakSolDsUniv v u θ_p η testBasisU =
      (1 / 2 : ℂ) * sqrtExpDivP u θ_p * borelSumPhiUniv u θ_p (-1) η := by
  rw [weakSolDsUniv_testBasisU, borelSumPhiUniv_apply, besselArgUniv_apply,
    Complex.besselKUniv_neg_left 1]
  have hsq : sqrtExpDivP u θ_p * sqrtExpDivP u θ_p =
      Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) := by
    rw [← sq, sqrtExpDivP_sq]
  have hexp := exp_neg_specialContinuousU_mul_exp_v v u θ_p η
  calc Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
        ((Complex.I * (Real.pi : ℂ))⁻¹ *
          (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) *
          Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
          Complex.besselKUniv 1
            (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)))
      = (Complex.I * (Real.pi : ℂ))⁻¹ *
          (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) *
          (Complex.exp (-Complex.exp η * specialContinuousU v u θ_p) *
            Complex.exp (Complex.exp η * v)) * Complex.exp (η / 2) *
          Complex.besselKUniv 1
            (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) := by
        ring
    _ = (Complex.I * (Real.pi : ℂ))⁻¹ *
          (sqrtExpDivP u θ_p * sqrtExpDivP u θ_p) *
          Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
          Complex.exp (η / 2) *
          Complex.besselKUniv 1
            (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) := by
        rw [hexp, hsq]
    _ = _ := by ring

private lemma hasAllOrdersPoincareExpansion_finset_sum {ι α 𝕜 E : Type*}
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {l : Filter α} {φ : ℕ → α → 𝕜} (s : Finset ι) {f : ι → α → E} {c : ι → ℕ → E}
    (h : ∀ i ∈ s, Asymptotics.HasAllOrdersPoincareExpansion l φ (f i) (c i)) :
    Asymptotics.HasAllOrdersPoincareExpansion l φ
      (fun x ↦ ∑ i ∈ s, f i x) (fun k ↦ ∑ i ∈ s, c i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Asymptotics.HasAllOrdersPoincareExpansion.zero (E := E) l φ
  | insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ha'.add hs'

/-- **Proposition 7.3 (`prop:dsp`, Eq. (7.51))**: on the `3π`-sector `|arg ζ + θ₀| < 3π / 2`,
the resummed weak functional `weakSolDsUniv v u θ_p` admits the all-orders Poincaré asymptotic
expansion with coefficients `formalSolCoeffWeak v u θ_p` on every test tangent `X`. -/
theorem hasAllOrdersPoincareExpansion_weakSolDsUniv (v u : ℂ) (θ_p : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (-theta0 u θ_p - 3 * Real.pi / 2) (-theta0 u θ_p + 3 * Real.pi / 2))
    (X : TodaTestTangent) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) * specialContinuousU v u θ_p) *
          weakSolDsUniv v u θ_p ((Real.log r : ℂ) + (α : ℂ) * Complex.I) X)
      (fun k ↦ formalSolCoeffWeak v u θ_p k X) := by
  let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  let cZ : ℤ → ℂ := fun m ↦ X.1.coeff m *
    ((1 / 2 : ℂ) * (if 1 ≤ m then 1 + Complex.exp u / p ^ 2 else Complex.exp u / p ^ 2) *
      p ^ m * sqrtPDivExp u θ_p)
  let cV : ℂ := X.2.1 * ((1 / 2 : ℂ) * sqrtPDivExp u θ_p)
  let cU : ℂ := X.2.2 * ((1 / 2 : ℂ) * sqrtExpDivP u θ_p)
  have hZ : Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦ ∑ m ∈ X.1.coeff.support,
        cZ m * borelSumPhiUniv u θ_p m ((Real.log r : ℂ) + (α : ℂ) * Complex.I))
      (fun k ↦ ∑ m ∈ X.1.coeff.support, cZ m * formalPhiCoeff u p m k) :=
    hasAllOrdersPoincareExpansion_finset_sum X.1.coeff.support fun m _ ↦
      (hasAllOrdersPoincareExpansion_borelSumPhiUniv u θ_p m hα).const_smul (cZ m)
  have hV : Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦ cV * borelSumPhiUniv u θ_p 0 ((Real.log r : ℂ) + (α : ℂ) * Complex.I))
      (fun k ↦ cV * formalPhiCoeff u p 0 k) :=
    (hasAllOrdersPoincareExpansion_borelSumPhiUniv u θ_p 0 hα).const_smul cV
  have hU : Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦ cU * borelSumPhiUniv u θ_p (-1) ((Real.log r : ℂ) + (α : ℂ) * Complex.I))
      (fun k ↦ cU * formalPhiCoeff u p (-1) k) :=
    (hasAllOrdersPoincareExpansion_borelSumPhiUniv u θ_p (-1) hα).const_smul cU
  have hsum : Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦ ((∑ m ∈ X.1.coeff.support,
          cZ m * borelSumPhiUniv u θ_p m ((Real.log r : ℂ) + (α : ℂ) * Complex.I)) +
        cV * borelSumPhiUniv u θ_p 0 ((Real.log r : ℂ) + (α : ℂ) * Complex.I)) +
        cU * borelSumPhiUniv u θ_p (-1) ((Real.log r : ℂ) + (α : ℂ) * Complex.I))
      (fun k ↦ ((∑ m ∈ X.1.coeff.support, cZ m * formalPhiCoeff u p m k) +
        cV * formalPhiCoeff u p 0 k) + cU * formalPhiCoeff u p (-1) k) :=
    (hZ.add hV).add hU
  have hcoeff : (fun k ↦ ((∑ m ∈ X.1.coeff.support, cZ m * formalPhiCoeff u p m k) +
        cV * formalPhiCoeff u p 0 k) + cU * formalPhiCoeff u p (-1) k) =
      fun k ↦ formalSolCoeffWeak v u θ_p k X := by
    ext k
    conv_rhs => rw [testTangent_eq_sum X]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, formalSolCoeffWeak_testBasisZ,
      formalSolCoeffWeak_testBasisV, formalSolCoeffWeak_testBasisU, cZ, cV, cU, p]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun m _ ↦ by ring) (by ring)) (by ring)
  rw [hcoeff] at hsum
  refine hsum.congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
  let η : ℂ := (Real.log r : ℂ) + (α : ℂ) * Complex.I
  have hexp_η : Complex.exp η = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    dsimp only [η]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  change ((∑ m ∈ X.1.coeff.support, cZ m * borelSumPhiUniv u θ_p m η) +
      cV * borelSumPhiUniv u θ_p 0 η) + cU * borelSumPhiUniv u θ_p (-1) η =
    Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) * specialContinuousU v u θ_p) *
      weakSolDsUniv v u θ_p η X
  rw [← hexp_η]
  conv_rhs => rw [testTangent_eq_sum X]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_) ?_) ?_
  · rw [← mul_left_comm (X.1.coeff m), exp_mul_weakSolDsUniv_testBasisZ]
    dsimp only [cZ, p]; ring
  · rw [← mul_left_comm X.2.1, exp_mul_weakSolDsUniv_testBasisV]
    dsimp only [cV]; ring
  · rw [← mul_left_comm X.2.2, exp_mul_weakSolDsUniv_testBasisU]
    dsimp only [cU]; ring

/-- Shifted `-2πi` asymptotic corollary of Proposition 7.3: on
`α ∈ (-θ₀ + π/2, -θ₀ + 7π/2)`, `weakSolDsUniv v u θ_p (log r + i α - 2πi)` has the same
all-orders Poincaré expansion `formalSolCoeffWeak v u θ_p`. -/
theorem hasAllOrdersPoincareExpansion_weakSolDsUniv_sub_two_pi_I (v u : ℂ) (θ_p : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (-theta0 u θ_p + Real.pi / 2) (-theta0 u θ_p + 7 * Real.pi / 2))
    (X : TodaTestTangent) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) * specialContinuousU v u θ_p) *
          weakSolDsUniv v u θ_p
            ((Real.log r : ℂ) + (α : ℂ) * Complex.I - 2 * (Real.pi : ℂ) * Complex.I) X)
      (fun k ↦ formalSolCoeffWeak v u θ_p k X) := by
  have hα' : α - 2 * Real.pi ∈
      Set.Ioo (-theta0 u θ_p - 3 * Real.pi / 2) (-theta0 u θ_p + 3 * Real.pi / 2) :=
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hexp : Complex.exp (((α - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) := by
    rw [show ((α - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (α : ℂ) * Complex.I - 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have h := hasAllOrdersPoincareExpansion_weakSolDsUniv v u θ_p hα' X
  have harg : ∀ r : ℝ, (Real.log r : ℂ) + ((α - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (Real.log r : ℂ) + (α : ℂ) * Complex.I - 2 * (Real.pi : ℂ) * Complex.I := fun r ↦ by
    push_cast; ring
  simpa only [hexp, harg] using h

/-! ### 2. Section 7.5 — Theorem 7.8 (`thm:Stokes`, Eqs. (7.63)–(7.69)) -/

/-- Stokes line `ℓ_St = {ζ ∈ ℂ | Re(ζ u_p) = Re(ζ u_{-p})}` separating the half-planes where
`e^{ζ u_p}` and `e^{ζ u_{-p}}` dominate (Eq. (7.63)). -/
def pairStokesLine (v u : ℂ) (θ_p : ℝ) : Set ℂ :=
  {ζ : ℂ | (ζ * specialContinuousU v u θ_p).re =
    (ζ * specialContinuousU v u (θ_p - Real.pi)).re}

/-- Unapplied definitional equation for `pairStokesLine`. -/
theorem pairStokesLine_def :
    pairStokesLine = fun (v u : ℂ) (θ_p : ℝ) ↦
      {ζ : ℂ | (ζ * specialContinuousU v u θ_p).re =
        (ζ * specialContinuousU v u (θ_p - Real.pi)).re} := by
  rfl

private lemma exp_sub_pi_mul_I_eq (θ_p : ℝ) :
    Complex.exp (((θ_p - Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((θ_p : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private lemma specialContinuousU_sub_specialContinuousU_sub_pi (v u : ℂ) (θ_p : ℝ) :
    specialContinuousU v u θ_p - specialContinuousU v u (θ_p - Real.pi) =
      4 * (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) := by
  rw [specialContinuousU_apply, specialContinuousU_apply, exp_sub_pi_mul_I_eq]
  ring

/-- Characterization of the Stokes line `ℓ_St`: `ζ ∈ pairStokesLine v u θ_p` iff
`Re(ζ e^u / p) = 0`. -/
@[simp] theorem mem_pairStokesLine_iff (v u : ℂ) (θ_p : ℝ) (ζ : ℂ) :
    ζ ∈ pairStokesLine v u θ_p ↔
      (ζ * (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))).re = 0 := by
  change (ζ * specialContinuousU v u θ_p).re =
      (ζ * specialContinuousU v u (θ_p - Real.pi)).re ↔ _
  rw [← sub_eq_zero, ← Complex.sub_re, ← mul_sub,
    specialContinuousU_sub_specialContinuousU_sub_pi,
    show ζ * (4 * (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) =
      ((4 : ℝ) : ℂ) * (ζ * (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) by
      push_cast; ring,
    Complex.re_ofReal_mul]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (by norm_num), fun h ↦ by rw [h, mul_zero]⟩

private lemma re_ray_mul_exp_div_p (u : ℂ) (θ_p r α : ℝ) :
    (((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
        (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))).re =
      -r * Real.exp u.re * Real.cos (α + theta0 u θ_p) := by
  have hu : Complex.exp u = (Real.exp u.re : ℂ) * Complex.exp ((u.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im u]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [hu]
  have h1 : ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
      (((Real.exp u.re : ℂ) * Complex.exp ((u.im : ℂ) * Complex.I)) /
        Complex.exp ((θ_p : ℂ) * Complex.I)) =
      (((r * Real.exp u.re : ℝ) : ℂ)) *
        Complex.exp (((α + theta0 u θ_p - Real.pi : ℝ) : ℂ) * Complex.I) := by
    have hpow : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((u.im : ℂ) * Complex.I) /
        Complex.exp ((θ_p : ℂ) * Complex.I) =
        Complex.exp (((α + theta0 u θ_p - Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      simp only [theta0_apply]
      push_cast; ring
    rw [← hpow]; push_cast; ring
  rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi]
  ring

/-- **Exponential dominance across the Stokes line** (`Stokes2DToda-20220324f.tex:1625`):
for `r > 0`, `e^{ζ u_p}` dominates `e^{ζ u_{-p}}` on `(-θ₀ + π/2, -θ₀ + 3π/2)`, while
`e^{ζ u_{-p}}` dominates `e^{ζ u_p}` on `(-θ₀ - π/2, -θ₀ + π/2)`. -/
theorem exp_dominant_of_mem_Ioo (v u : ℂ) (θ_p : ℝ) {r : ℝ} (hr : 0 < r) :
    (∀ α ∈ Set.Ioo (-theta0 u θ_p + Real.pi / 2) (-theta0 u θ_p + 3 * Real.pi / 2),
      ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) *
          specialContinuousU v u (θ_p - Real.pi)).re <
        ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * specialContinuousU v u θ_p).re) ∧
    (∀ α ∈ Set.Ioo (-theta0 u θ_p - Real.pi / 2) (-theta0 u θ_p + Real.pi / 2),
      ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * specialContinuousU v u θ_p).re <
        ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) *
          specialContinuousU v u (θ_p - Real.pi)).re) := by
  have hdiff : ∀ α : ℝ,
      ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * specialContinuousU v u θ_p).re -
        ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) *
          specialContinuousU v u (θ_p - Real.pi)).re =
        -4 * r * Real.exp u.re * Real.cos (α + theta0 u θ_p) := fun α ↦ by
    rw [← Complex.sub_re, ← mul_sub, specialContinuousU_sub_specialContinuousU_sub_pi,
      show (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) *
          (4 * (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) =
        ((4 : ℝ) : ℂ) * (((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) by push_cast; ring,
      Complex.re_ofReal_mul, re_ray_mul_exp_div_p]
    ring
  refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · have hcos : Real.cos (α + theta0 u θ_p) < 0 := by
      have h1 : Real.cos (α + theta0 u θ_p - Real.pi) > 0 :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
      rw [Real.cos_sub_pi] at h1; linarith
    have hpos : 0 < 4 * r * Real.exp u.re := by positivity
    linarith [hdiff α, mul_neg_of_pos_of_neg hpos hcos]
  · have hcos : 0 < Real.cos (α + theta0 u θ_p) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hpos : 0 < 4 * r * Real.exp u.re := by positivity
    linarith [hdiff α, mul_pos hpos hcos]

/-- Upper-triangular partial Stokes matrix `S_+ = [[1, -2], [0, 1]]` (Eq. (7.69)). -/
def stokesMatrixPlus : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -2; 0, 1]

/-- Unapplied definitional equation for `stokesMatrixPlus`. -/
theorem stokesMatrixPlus_def :
    stokesMatrixPlus = !![(1 : ℂ), -2; 0, 1] := by
  rfl

/-- Lower-triangular partial Stokes matrix `S_- = [[1, 0], [-2, 1]]` (Eq. (7.69)). -/
def stokesMatrixMinus : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; -2, 1]

/-- Unapplied definitional equation for `stokesMatrixMinus`. -/
theorem stokesMatrixMinus_def :
    stokesMatrixMinus = !![(1 : ℂ), 0; -2, 1] := by
  rfl

/-- Transpose relation `S_+^T = S_-`. -/
@[simp] theorem stokesMatrixPlus_transpose :
    stokesMatrixPlus.transpose = stokesMatrixMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesMatrixPlus, stokesMatrixMinus]

/-- Right action of a `2 × 2` complex matrix on a pair (row) of weak cotangent functionals:
`(Y · S)_j = ∑_i S_{i j} • Y_i`. -/
def rowMulMatrix (Y : Fin 2 → TodaWeakCotangent) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 2 → TodaWeakCotangent :=
  fun j ↦ ∑ i : Fin 2, S i j • Y i

/-- Unapplied definitional equation for `rowMulMatrix`. -/
theorem rowMulMatrix_def :
    rowMulMatrix = fun (Y : Fin 2 → TodaWeakCotangent) (S : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) ↦
      ∑ i : Fin 2, S i j • Y i := by
  rfl

/-- Pointwise evaluation formula for `rowMulMatrix`. -/
@[simp] theorem rowMulMatrix_apply (Y : Fin 2 → TodaWeakCotangent) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin 2) :
    rowMulMatrix Y S j = ∑ i : Fin 2, S i j • Y i := by
  rfl

/-- Right-sector pair solution `Y_{right}(e^η) = (ds_p(e^η), ds_{-p}(e^η))` (Eq. (7.64)). -/
def pairSolRightUniv (v u : ℂ) (θ_p : ℝ) (η : ℂ) : Fin 2 → TodaWeakCotangent :=
  ![weakSolDsUniv v u θ_p η, weakSolDsUniv v u (θ_p - Real.pi) η]

/-- Unapplied definitional equation for `pairSolRightUniv`. -/
theorem pairSolRightUniv_def :
    pairSolRightUniv = fun (v u : ℂ) (θ_p : ℝ) (η : ℂ) ↦
      ![weakSolDsUniv v u θ_p η, weakSolDsUniv v u (θ_p - Real.pi) η] := by
  rfl

/-- Entry `0` of `pairSolRightUniv`. -/
@[simp] theorem pairSolRightUniv_zero (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    pairSolRightUniv v u θ_p η 0 = weakSolDsUniv v u θ_p η := by
  rfl

/-- Entry `1` of `pairSolRightUniv`. -/
@[simp] theorem pairSolRightUniv_one (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    pairSolRightUniv v u θ_p η 1 = weakSolDsUniv v u (θ_p - Real.pi) η := by
  rfl

/-- Left-sector pair solution `Y_{left}(e^η) = (ds_p(e^η), ds_{-p}(e^{η - 2πi}))` (Eq. (7.65)). -/
def pairSolLeftUniv (v u : ℂ) (θ_p : ℝ) (η : ℂ) : Fin 2 → TodaWeakCotangent :=
  ![weakSolDsUniv v u θ_p η,
    weakSolDsUniv v u (θ_p - Real.pi) (η - 2 * (Real.pi : ℂ) * Complex.I)]

/-- Unapplied definitional equation for `pairSolLeftUniv`. -/
theorem pairSolLeftUniv_def :
    pairSolLeftUniv = fun (v u : ℂ) (θ_p : ℝ) (η : ℂ) ↦
      ![weakSolDsUniv v u θ_p η,
        weakSolDsUniv v u (θ_p - Real.pi) (η - 2 * (Real.pi : ℂ) * Complex.I)] := by
  rfl

/-- Entry `0` of `pairSolLeftUniv`. -/
@[simp] theorem pairSolLeftUniv_zero (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    pairSolLeftUniv v u θ_p η 0 = weakSolDsUniv v u θ_p η := by
  rfl

/-- Entry `1` of `pairSolLeftUniv`. -/
@[simp] theorem pairSolLeftUniv_one (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    pairSolLeftUniv v u θ_p η 1 =
      weakSolDsUniv v u (θ_p - Real.pi) (η - 2 * (Real.pi : ℂ) * Complex.I) := by
  rfl

private lemma isWeakDubrovinSolUniv_comp_sub_two_pi_I {v u : ℂ} {ξ : ℂ → TodaWeakCotangent}
    (hξ : IsWeakDubrovinSolUniv v u ξ) :
    IsWeakDubrovinSolUniv v u (fun η ↦ ξ (η - 2 * (Real.pi : ℂ) * Complex.I)) := by
  rw [isWeakDubrovinSolUniv_iff] at hξ ⊢
  intro η X
  have hexp : Complex.exp (η - 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp η := by
    rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hd := (hξ (η - 2 * (Real.pi : ℂ) * Complex.I) X).comp η
    ((hasDerivAt_id' η).sub_const (2 * (Real.pi : ℂ) * Complex.I))
  simpa only [Function.comp_def, mul_one, hexp] using hd

/-- Each entry of `pairSolRightUniv` satisfies the weak Dubrovin equation. -/
theorem pairSolRightUniv_isWeakDubrovinSolUniv (v u : ℂ) (θ_p : ℝ) (j : Fin 2) :
    IsWeakDubrovinSolUniv v u (fun η ↦ pairSolRightUniv v u θ_p η j) := by
  fin_cases j
  · exact weakSolDsUniv_isWeakDubrovinSolUniv v u θ_p
  · exact weakSolDsUniv_isWeakDubrovinSolUniv v u (θ_p - Real.pi)

/-- Each entry of `pairSolLeftUniv` satisfies the weak Dubrovin equation. -/
theorem pairSolLeftUniv_isWeakDubrovinSolUniv (v u : ℂ) (θ_p : ℝ) (j : Fin 2) :
    IsWeakDubrovinSolUniv v u (fun η ↦ pairSolLeftUniv v u θ_p η j) := by
  fin_cases j
  · exact weakSolDsUniv_isWeakDubrovinSolUniv v u θ_p
  · exact isWeakDubrovinSolUniv_comp_sub_two_pi_I
      (weakSolDsUniv_isWeakDubrovinSolUniv v u (θ_p - Real.pi))

/-- **Theorem 7.8 (`thm:Stokes`, right-sector asymptotics)**: on `Π^ε_{right}`, both entries of
`pairSolRightUniv` admit their formal all-orders Poincaré expansions. -/
theorem pairSolRightUniv_asymptotics (v u : ℂ) (θ_p : ℝ) {θ ε α : ℝ}
    (_hθ : θ ∈ Set.Ioo (-theta0 u θ_p - Real.pi / 2) (-theta0 u θ_p + Real.pi / 2))
    (_hε : 0 < ε) (hε_hi : θ + ε < -theta0 u θ_p + Real.pi / 2)
    (hε_lo : -theta0 u θ_p - Real.pi / 2 < θ - ε)
    (hα : α ∈ Set.Ioo (θ - Real.pi - ε) (θ + ε)) (X : TodaTestTangent) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) * specialContinuousU v u θ_p) *
          pairSolRightUniv v u θ_p ((Real.log r : ℂ) + (α : ℂ) * Complex.I) 0 X)
      (fun k ↦ formalSolCoeffWeak v u θ_p k X) ∧
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
            specialContinuousU v u (θ_p - Real.pi)) *
          pairSolRightUniv v u θ_p ((Real.log r : ℂ) + (α : ℂ) * Complex.I) 1 X)
      (fun k ↦ formalSolCoeffWeak v u (θ_p - Real.pi) k X) := by
  have hθ0_sub : theta0 u (θ_p - Real.pi) = theta0 u θ_p + Real.pi := by
    simp only [theta0_apply]; ring
  have hα0 : α ∈ Set.Ioo (-theta0 u θ_p - 3 * Real.pi / 2) (-theta0 u θ_p + 3 * Real.pi / 2) :=
    ⟨by linarith [hα.1, hε_lo], by linarith [hα.2, hε_hi, Real.pi_pos]⟩
  have hα1 : α ∈ Set.Ioo (-theta0 u (θ_p - Real.pi) - 3 * Real.pi / 2)
      (-theta0 u (θ_p - Real.pi) + 3 * Real.pi / 2) := by
    rw [hθ0_sub]
    exact ⟨by linarith [hα.1, hε_lo, Real.pi_pos], by linarith [hα.2, hε_hi]⟩
  exact ⟨hasAllOrdersPoincareExpansion_weakSolDsUniv v u θ_p hα0 X,
    hasAllOrdersPoincareExpansion_weakSolDsUniv v u (θ_p - Real.pi) hα1 X⟩

/-- **Theorem 7.8 (`thm:Stokes`, left-sector asymptotics)**: on `Π^ε_{left}`, both entries of
`pairSolLeftUniv` admit their formal all-orders Poincaré expansions. -/
theorem pairSolLeftUniv_asymptotics (v u : ℂ) (θ_p : ℝ) {θ ε α : ℝ}
    (_hθ : θ ∈ Set.Ioo (-theta0 u θ_p - Real.pi / 2) (-theta0 u θ_p + Real.pi / 2))
    (_hε : 0 < ε) (hε_hi : θ + ε < -theta0 u θ_p + Real.pi / 2)
    (hε_lo : -theta0 u θ_p - Real.pi / 2 < θ - ε)
    (hα : α ∈ Set.Ioo (θ - ε) (θ + Real.pi + ε)) (X : TodaTestTangent) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) * specialContinuousU v u θ_p) *
          pairSolLeftUniv v u θ_p ((Real.log r : ℂ) + (α : ℂ) * Complex.I) 0 X)
      (fun k ↦ formalSolCoeffWeak v u θ_p k X) ∧
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
            specialContinuousU v u (θ_p - Real.pi)) *
          pairSolLeftUniv v u θ_p ((Real.log r : ℂ) + (α : ℂ) * Complex.I) 1 X)
      (fun k ↦ formalSolCoeffWeak v u (θ_p - Real.pi) k X) := by
  have hθ0_sub : theta0 u (θ_p - Real.pi) = theta0 u θ_p + Real.pi := by
    simp only [theta0_apply]; ring
  have hα0 : α ∈ Set.Ioo (-theta0 u θ_p - 3 * Real.pi / 2) (-theta0 u θ_p + 3 * Real.pi / 2) :=
    ⟨by linarith [hα.1, hε_lo, Real.pi_pos], by linarith [hα.2, hε_hi]⟩
  have hα1 : α ∈ Set.Ioo (-theta0 u (θ_p - Real.pi) + Real.pi / 2)
      (-theta0 u (θ_p - Real.pi) + 7 * Real.pi / 2) := by
    rw [hθ0_sub]
    exact ⟨by linarith [hα.1, hε_lo], by linarith [hα.2, hε_hi, Real.pi_pos]⟩
  exact ⟨hasAllOrdersPoincareExpansion_weakSolDsUniv v u θ_p hα0 X,
    hasAllOrdersPoincareExpansion_weakSolDsUniv_sub_two_pi_I v u (θ_p - Real.pi) hα1 X⟩

/-- **Theorem 7.8 (`thm:Stokes`, Eq. (7.67))**: on `Π^ε_+`,
`Y_{left}(e^η) = Y_{right}(e^η) S_+`. -/
theorem pairSolLeftUniv_eq_right_mul_stokesPlus (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    pairSolLeftUniv v u θ_p η = rowMulMatrix (pairSolRightUniv v u θ_p η) stokesMatrixPlus := by
  funext j
  fin_cases j
  · simp [rowMulMatrix_apply, stokesMatrixPlus, Fin.sum_univ_two]
  · change pairSolLeftUniv v u θ_p η 1 =
      rowMulMatrix (pairSolRightUniv v u θ_p η) stokesMatrixPlus 1
    simp only [pairSolLeftUniv_one, rowMulMatrix_apply, Fin.sum_univ_two, stokesMatrixPlus,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pairSolRightUniv_zero, pairSolRightUniv_one, one_smul, neg_smul,
      weakSolDsUniv_monodromy_sub v u θ_p η]
    abel

/-- **Theorem 7.8 (`thm:Stokes`, Eq. (7.68))**: on `Π^ε_-` (where the left-sector branch sits
at `η + 2πi` relative to the right-sector branch `η`),
`Y_{left}(e^{η + 2πi}) = Y_{right}(e^η) S_-`. -/
theorem pairSolLeftUniv_add_two_pi_I_eq_right_mul_stokesMinus (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    pairSolLeftUniv v u θ_p (η + 2 * (Real.pi : ℂ) * Complex.I) =
      rowMulMatrix (pairSolRightUniv v u θ_p η) stokesMatrixMinus := by
  funext j
  fin_cases j
  · change pairSolLeftUniv v u θ_p (η + 2 * (Real.pi : ℂ) * Complex.I) 0 =
      rowMulMatrix (pairSolRightUniv v u θ_p η) stokesMatrixMinus 0
    simp only [pairSolLeftUniv_zero, rowMulMatrix_apply, Fin.sum_univ_two, stokesMatrixMinus,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pairSolRightUniv_zero, pairSolRightUniv_one, one_smul, neg_smul,
      weakSolDsUniv_monodromy_add v u θ_p η]
    abel
  · simp [rowMulMatrix_apply, stokesMatrixMinus, Fin.sum_univ_two]

/-! ### 3. Section 7.6 — Theorem 7.9 & Remark 7.10 (Eqs. (7.71)–(7.79)) -/

/-- Right-half-plane fundamental family `(Y_{right}(e^η))_p = ds_p(e^η)` (Eq. (7.71)). -/
def familySolRightUniv (v u : ℂ) (θ_p : ℝ) (η : ℂ) : TodaWeakCotangent :=
  weakSolDsUniv v u θ_p η

/-- Unapplied definitional equation for `familySolRightUniv`. -/
theorem familySolRightUniv_def :
    familySolRightUniv = fun (v u : ℂ) (θ_p : ℝ) (η : ℂ) ↦ weakSolDsUniv v u θ_p η := by
  rfl

/-- Pointwise evaluation formula for `familySolRightUniv`. -/
@[simp] theorem familySolRightUniv_apply (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    familySolRightUniv v u θ_p η = weakSolDsUniv v u θ_p η := by
  rfl

/-- Left-half-plane fundamental family `(Y_{left}(e^η))_p` (Eq. (7.72)):
equals `ds_p(e^η)` for `θ_p > Im u + θ + π/2` and `ds_p(e^{η - 2πi})` otherwise. -/
def familySolLeftUniv (v u : ℂ) (θ : ℝ) (θ_p : ℝ) (η : ℂ) : TodaWeakCotangent :=
  if u.im + θ + Real.pi / 2 < θ_p then weakSolDsUniv v u θ_p η
  else weakSolDsUniv v u θ_p (η - 2 * (Real.pi : ℂ) * Complex.I)

/-- Unapplied definitional equation for `familySolLeftUniv`. -/
theorem familySolLeftUniv_def :
    familySolLeftUniv = fun (v u : ℂ) (θ : ℝ) (θ_p : ℝ) (η : ℂ) ↦
      if u.im + θ + Real.pi / 2 < θ_p then weakSolDsUniv v u θ_p η
      else weakSolDsUniv v u θ_p (η - 2 * (Real.pi : ℂ) * Complex.I) := by
  rfl

/-- Pointwise evaluation formula for `familySolLeftUniv`. -/
@[simp] theorem familySolLeftUniv_apply (v u : ℂ) (θ : ℝ) (θ_p : ℝ) (η : ℂ) :
    familySolLeftUniv v u θ θ_p η =
      if u.im + θ + Real.pi / 2 < θ_p then weakSolDsUniv v u θ_p η
      else weakSolDsUniv v u θ_p (η - 2 * (Real.pi : ℂ) * Complex.I) := by
  rfl

/-- Every member of `familySolRightUniv` satisfies the weak Dubrovin equation. -/
theorem familySolRightUniv_isWeakDubrovinSolUniv (v u : ℂ) (θ_p : ℝ) :
    IsWeakDubrovinSolUniv v u (familySolRightUniv v u θ_p) :=
  weakSolDsUniv_isWeakDubrovinSolUniv v u θ_p

/-- Every member of `familySolLeftUniv` satisfies the weak Dubrovin equation. -/
theorem familySolLeftUniv_isWeakDubrovinSolUniv (v u : ℂ) (θ θ_p : ℝ) :
    IsWeakDubrovinSolUniv v u (familySolLeftUniv v u θ θ_p) := by
  by_cases h : u.im + θ + Real.pi / 2 < θ_p
  · have heq : familySolLeftUniv v u θ θ_p = weakSolDsUniv v u θ_p :=
      funext fun η ↦ by simp [familySolLeftUniv_apply, h]
    rw [heq]
    exact weakSolDsUniv_isWeakDubrovinSolUniv v u θ_p
  · have heq : familySolLeftUniv v u θ θ_p =
        fun η ↦ weakSolDsUniv v u θ_p (η - 2 * (Real.pi : ℂ) * Complex.I) :=
      funext fun η ↦ by simp [familySolLeftUniv_apply, h]
    rw [heq]
    exact isWeakDubrovinSolUniv_comp_sub_two_pi_I (weakSolDsUniv_isWeakDubrovinSolUniv v u θ_p)

/-- **Theorem 7.9 (right-half-plane asymptotics)**: for
`θ_p ∈ [Im u + θ - π/2, Im u + θ + 3π/2)` and `α ∈ (θ - π, θ)`, `familySolRightUniv v u θ_p`
has the all-orders Poincaré expansion `formalSolCoeffWeak v u θ_p`. -/
theorem familySolRightUniv_asymptotics (v u : ℂ) (θ : ℝ) {θ_p α : ℝ}
    (hθp : θ_p ∈ Set.Ico (u.im + θ - Real.pi / 2) (u.im + θ + 3 * Real.pi / 2))
    (hα : α ∈ Set.Ioo (θ - Real.pi) θ) (X : TodaTestTangent) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) * specialContinuousU v u θ_p) *
          familySolRightUniv v u θ_p ((Real.log r : ℂ) + (α : ℂ) * Complex.I) X)
      (fun k ↦ formalSolCoeffWeak v u θ_p k X) := by
  have hα' : α ∈ Set.Ioo (-theta0 u θ_p - 3 * Real.pi / 2) (-theta0 u θ_p + 3 * Real.pi / 2) := by
    simp only [theta0_apply, Set.mem_Ioo]
    exact ⟨by linarith [hθp.2, hα.1], by linarith [hθp.1, hα.2]⟩
  exact hasAllOrdersPoincareExpansion_weakSolDsUniv v u θ_p hα' X

/-- **Theorem 7.9 (left-half-plane asymptotics)**: for
`θ_p ∈ (Im u + θ - π/2, Im u + θ + π/2) ∪ (Im u + θ + π/2, Im u + θ + 3π/2)` and
`α ∈ (θ, θ + π)`, `familySolLeftUniv v u θ θ_p` has the all-orders Poincaré expansion
`formalSolCoeffWeak v u θ_p`. -/
theorem familySolLeftUniv_asymptotics (v u : ℂ) (θ : ℝ) {θ_p α : ℝ}
    (hθp : θ_p ∈ Set.Ioo (u.im + θ - Real.pi / 2) (u.im + θ + Real.pi / 2) ∪
      Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2))
    (hα : α ∈ Set.Ioo θ (θ + Real.pi)) (X : TodaTestTangent) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) * specialContinuousU v u θ_p) *
          familySolLeftUniv v u θ θ_p ((Real.log r : ℂ) + (α : ℂ) * Complex.I) X)
      (fun k ↦ formalSolCoeffWeak v u θ_p k X) := by
  rcases hθp with hlo | hhi
  · have hnot : ¬ (u.im + θ + Real.pi / 2 < θ_p) := by linarith [hlo.2]
    have hα' : α ∈ Set.Ioo (-theta0 u θ_p + Real.pi / 2) (-theta0 u θ_p + 7 * Real.pi / 2) := by
      simp only [theta0_apply, Set.mem_Ioo]
      exact ⟨by linarith [hlo.2, hα.1], by linarith [hlo.1, hα.2, Real.pi_pos]⟩
    simpa only [familySolLeftUniv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] using
      hasAllOrdersPoincareExpansion_weakSolDsUniv_sub_two_pi_I v u θ_p hα' X
  · have hgt : u.im + θ + Real.pi / 2 < θ_p := hhi.1
    have hα' : α ∈ Set.Ioo (-theta0 u θ_p - 3 * Real.pi / 2) (-theta0 u θ_p + 3 * Real.pi / 2) := by
      simp only [theta0_apply, Set.mem_Ioo]
      exact ⟨by linarith [hhi.2, hα.1, Real.pi_pos], by linarith [hhi.1, hα.2]⟩
    simpa only [familySolLeftUniv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hgt h] using
      hasAllOrdersPoincareExpansion_weakSolDsUniv v u θ_p hα' X

/-- **Theorem 7.9 (Eq. (7.74), Stokes jump on `Π^ε_+`)**:
relation between `familySolLeftUniv` and `familySolRightUniv` on the two subintervals of
`[Im u + θ - π/2, Im u + θ + 3π/2)`. -/
theorem familySolLeftUniv_eq_stokesPlus (v u : ℂ) (θ : ℝ) (η : ℂ) :
    (∀ θ_p ∈ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2),
      familySolLeftUniv v u θ θ_p η = familySolRightUniv v u θ_p η) ∧
    (∀ θ_p ∈ Set.Ioo (u.im + θ - Real.pi / 2) (u.im + θ + Real.pi / 2),
      familySolLeftUniv v u θ θ_p η =
        familySolRightUniv v u θ_p η - (2 : ℂ) • familySolRightUniv v u (θ_p + Real.pi) η) := by
  refine ⟨fun θ_p hθp ↦ ?_, fun θ_p hθp ↦ ?_⟩
  · simp [familySolLeftUniv_apply, familySolRightUniv_apply, hθp.1]
  · have hnot : ¬ (u.im + θ + Real.pi / 2 < θ_p) := by linarith [hθp.2]
    simp only [familySolLeftUniv_apply, familySolRightUniv_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hsub := weakSolDsUniv_monodromy_sub v u (θ_p + Real.pi) η
    simpa only [add_sub_cancel_right] using hsub

/-- **Theorem 7.9 (Eq. (7.75), Stokes jump on `Π^ε_-`)**:
relation between `familySolLeftUniv` at `η + 2πi` and `familySolRightUniv` at `η`. -/
theorem familySolLeftUniv_add_two_pi_I_eq_stokesMinus (v u : ℂ) (θ : ℝ) (η : ℂ) :
    (∀ θ_p ∈ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2),
      familySolLeftUniv v u θ θ_p (η + 2 * (Real.pi : ℂ) * Complex.I) =
        familySolRightUniv v u θ_p η - (2 : ℂ) • familySolRightUniv v u (θ_p - Real.pi) η) ∧
    (∀ θ_p ∈ Set.Ioo (u.im + θ - Real.pi / 2) (u.im + θ + Real.pi / 2),
      familySolLeftUniv v u θ θ_p (η + 2 * (Real.pi : ℂ) * Complex.I) =
        familySolRightUniv v u θ_p η) := by
  refine ⟨fun θ_p hθp ↦ ?_, fun θ_p hθp ↦ ?_⟩
  · simp only [familySolLeftUniv_apply, familySolRightUniv_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hθp.1 h]
    exact weakSolDsUniv_monodromy_add v u θ_p η
  · have hnot : ¬ (u.im + θ + Real.pi / 2 < θ_p) := by linarith [hθp.2]
    simp [familySolLeftUniv_apply, familySolRightUniv_apply, hnot]

/-- Indicator function `χ(p)` equal to `1` on `(Im u + θ + π/2, Im u + θ + 3π/2)` and `0`
elsewhere (Remark 7.10, `Stokes2DToda-20220324f.tex:1750`). -/
def stokesChi (u : ℂ) (θ θ_p : ℝ) : ℂ :=
  if θ_p ∈ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) then 1 else 0

/-- Unapplied definitional equation for `stokesChi`. -/
theorem stokesChi_def :
    stokesChi = fun (u : ℂ) (θ θ_p : ℝ) ↦
      if θ_p ∈ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) then 1 else 0 := by
  rfl

/-- Pointwise evaluation formula for `stokesChi`. -/
@[simp] theorem stokesChi_apply (u : ℂ) (θ θ_p : ℝ) :
    stokesChi u θ θ_p =
      if θ_p ∈ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) then 1 else 0 := by
  rfl

/-- Stokes operator `(S_+ F)(θ_p) = F(θ_p) - 2 χ(θ_p + π) F(θ_p + π)` (Remark 7.10, Eq. (7.77)). -/
def stokesOpPlus {E : Type*} [AddCommGroup E] [Module ℂ E] (u : ℂ) (θ : ℝ)
    (F : ℝ → E) (θ_p : ℝ) : E :=
  F θ_p - (2 * stokesChi u θ (θ_p + Real.pi)) • F (θ_p + Real.pi)

/-- Unapplied definitional equation for `stokesOpPlus`. -/
theorem stokesOpPlus_def {E : Type*} [AddCommGroup E] [Module ℂ E] :
    (stokesOpPlus (E := E)) = fun (u : ℂ) (θ : ℝ) (F : ℝ → E) (θ_p : ℝ) ↦
      F θ_p - (2 * stokesChi u θ (θ_p + Real.pi)) • F (θ_p + Real.pi) := by
  rfl

/-- Pointwise evaluation formula for `stokesOpPlus`. -/
@[simp] theorem stokesOpPlus_apply {E : Type*} [AddCommGroup E] [Module ℂ E] (u : ℂ) (θ : ℝ)
    (F : ℝ → E) (θ_p : ℝ) :
    stokesOpPlus u θ F θ_p =
      F θ_p - (2 * stokesChi u θ (θ_p + Real.pi)) • F (θ_p + Real.pi) := by
  rfl

/-- Stokes operator `(S_- F)(θ_p) = F(θ_p) - 2 χ(θ_p) F(θ_p - π)` (Remark 7.10, Eq. (7.78)). -/
def stokesOpMinus {E : Type*} [AddCommGroup E] [Module ℂ E] (u : ℂ) (θ : ℝ)
    (F : ℝ → E) (θ_p : ℝ) : E :=
  F θ_p - (2 * stokesChi u θ θ_p) • F (θ_p - Real.pi)

/-- Unapplied definitional equation for `stokesOpMinus`. -/
theorem stokesOpMinus_def {E : Type*} [AddCommGroup E] [Module ℂ E] :
    (stokesOpMinus (E := E)) = fun (u : ℂ) (θ : ℝ) (F : ℝ → E) (θ_p : ℝ) ↦
      F θ_p - (2 * stokesChi u θ θ_p) • F (θ_p - Real.pi) := by
  rfl

/-- Pointwise evaluation formula for `stokesOpMinus`. -/
@[simp] theorem stokesOpMinus_apply {E : Type*} [AddCommGroup E] [Module ℂ E] (u : ℂ) (θ : ℝ)
    (F : ℝ → E) (θ_p : ℝ) :
    stokesOpMinus u θ F θ_p =
      F θ_p - (2 * stokesChi u θ θ_p) • F (θ_p - Real.pi) := by
  rfl

/-- **Remark 7.10 (Eqs. (7.76)–(7.77))**: `familySolLeftUniv` equals `stokesOpPlus` applied to
`familySolRightUniv` on `(Im u + θ - π/2, Im u + θ + π/2) ∪ (Im u + θ + π/2, Im u + θ + 3π/2)`. -/
theorem familySolLeftUniv_eq_stokesOpPlus (v u : ℂ) (θ : ℝ) (η : ℂ) {θ_p : ℝ}
    (hθp : θ_p ∈ Set.Ioo (u.im + θ - Real.pi / 2) (u.im + θ + Real.pi / 2) ∪
      Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2)) :
    familySolLeftUniv v u θ θ_p η =
      stokesOpPlus u θ (fun q ↦ familySolRightUniv v u q η) θ_p := by
  rcases hθp with hlo | hhi
  · have hmem : θ_p + Real.pi ∈ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) :=
      ⟨by linarith [hlo.1], by linarith [hlo.2]⟩
    rw [(familySolLeftUniv_eq_stokesPlus v u θ η).2 θ_p hlo, stokesOpPlus_apply, stokesChi_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mul_one]
  · have hnot : θ_p + Real.pi ∉ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) :=
      fun h ↦ by linarith [h.2, hhi.1, Real.pi_pos]
    rw [(familySolLeftUniv_eq_stokesPlus v u θ η).1 θ_p hhi, stokesOpPlus_apply, stokesChi_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, zero_smul, sub_zero]

/-- **Remark 7.10 (Eqs. (7.76) and (7.78))**: `familySolLeftUniv` at `η + 2πi` equals
`stokesOpMinus` applied to `familySolRightUniv` at `η` on
`(Im u + θ - π/2, Im u + θ + π/2) ∪ (Im u + θ + π/2, Im u + θ + 3π/2)`. -/
theorem familySolLeftUniv_add_two_pi_I_eq_stokesOpMinus (v u : ℂ) (θ : ℝ) (η : ℂ) {θ_p : ℝ}
    (hθp : θ_p ∈ Set.Ioo (u.im + θ - Real.pi / 2) (u.im + θ + Real.pi / 2) ∪
      Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2)) :
    familySolLeftUniv v u θ θ_p (η + 2 * (Real.pi : ℂ) * Complex.I) =
      stokesOpMinus u θ (fun q ↦ familySolRightUniv v u q η) θ_p := by
  rcases hθp with hlo | hhi
  · have hnot : θ_p ∉ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) :=
      fun h ↦ by linarith [h.1, hlo.2]
    rw [(familySolLeftUniv_add_two_pi_I_eq_stokesMinus v u θ η).2 θ_p hlo, stokesOpMinus_apply,
      stokesChi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, zero_smul, sub_zero]
  · rw [(familySolLeftUniv_add_two_pi_I_eq_stokesMinus v u θ η).1 θ_p hhi, stokesOpMinus_apply,
      stokesChi_apply, ite_eq_left_iff.mpr fun h ↦ absurd hhi h, mul_one]

/-- **Remark 7.10 (transpose symmetry, Eq. (7.79))**: with respect to the integral pairing on
`[Im u + θ - π/2, Im u + θ + 3π/2]`, `stokesOpPlus` and `stokesOpMinus` are formal transposes:
`∫ p, g p * (S_+ f) p = ∫ q, (S_- g) q * f q`. -/
theorem stokesOpPlus_transpose_integral (u : ℂ) (θ : ℝ) {f g : ℝ → ℂ}
    (hfg : IntervalIntegrable (fun p ↦ g p * f p) volume
      (u.im + θ - Real.pi / 2) (u.im + θ + 3 * Real.pi / 2))
    (hshift : IntervalIntegrable (fun p ↦ g p * f (p + Real.pi)) volume
      (u.im + θ - Real.pi / 2) (u.im + θ + Real.pi / 2)) :
    ∫ p in (u.im + θ - Real.pi / 2)..(u.im + θ + 3 * Real.pi / 2),
        g p * stokesOpPlus u θ f p =
      ∫ q in (u.im + θ - Real.pi / 2)..(u.im + θ + 3 * Real.pi / 2),
        stokesOpMinus u θ g q * f q := by
  set a : ℝ := u.im + θ - Real.pi / 2
  set m : ℝ := u.im + θ + Real.pi / 2
  set b : ℝ := u.im + θ + 3 * Real.pi / 2
  have ham : a ≤ m := by dsimp only [a, m]; linarith [Real.pi_pos]
  have hmb : m ≤ b := by dsimp only [m, b]; linarith [Real.pi_pos]
  have hfg_am : IntervalIntegrable (fun p ↦ g p * f p) volume a m :=
    hfg.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ham, hmb⟩)))
  have hfg_mb : IntervalIntegrable (fun p ↦ g p * f p) volume m b :=
    hfg.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ham, hmb⟩)))
  have hshift_mb : IntervalIntegrable (fun q ↦ g (q - Real.pi) * f q) volume m b := by
    have hcomp := hshift.comp_sub_right Real.pi
    have h1 : a + Real.pi = m := by dsimp only [a, m]; ring
    have h2 : m + Real.pi = b := by dsimp only [m, b]; ring
    rw [h1, h2] at hcomp
    simpa only [sub_add_cancel] using hcomp
  have hL_am_ae : ∀ p ∈ Set.Ioo a m,
      g p * stokesOpPlus u θ f p = g p * f p - 2 * (g p * f (p + Real.pi)) := fun p hp ↦ by
    have hmem : p + Real.pi ∈ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) := by
      dsimp only [a, m] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    simp only [stokesOpPlus_apply, stokesChi_apply, smul_eq_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mul_one]; ring
  have hL_mb_ae : ∀ p ∈ Set.Ioo m b, g p * stokesOpPlus u θ f p = g p * f p := fun p hp ↦ by
    have hnot : p + Real.pi ∉ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) :=
      fun h ↦ by dsimp only [m, b] at hp; linarith [h.2, hp.1, Real.pi_pos]
    simp only [stokesOpPlus_apply, stokesChi_apply, smul_eq_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, zero_mul, sub_zero]
  have hR_am_ae : ∀ q ∈ Set.Ioo a m, stokesOpMinus u θ g q * f q = g q * f q := fun q hq ↦ by
    have hnot : q ∉ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) :=
      fun h ↦ by dsimp only [a, m] at hq; linarith [h.1, hq.2]
    simp only [stokesOpMinus_apply, stokesChi_apply, smul_eq_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, zero_mul, sub_zero]
  have hR_mb_ae : ∀ q ∈ Set.Ioo m b,
      stokesOpMinus u θ g q * f q = g q * f q - 2 * (g (q - Real.pi) * f q) := fun q hq ↦ by
    have hmem : q ∈ Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) := hq
    simp only [stokesOpMinus_apply, stokesChi_apply, smul_eq_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mul_one]; ring
  have hcongr_Ioo : ∀ (x y : ℝ) (_hxy : x ≤ y) {F G : ℝ → ℂ},
      (∀ t ∈ Set.Ioo x y, F t = G t) →
      (∀ᵐ t ∂volume, t ∈ Set.uIoc x y → F t = G t) := fun x y hxy F G hFG ↦ by
    rw [Set.uIoc_of_le hxy]
    have hne : ∀ᵐ t ∂volume, t ≠ y := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t ht hmem
    exact hFG t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  have hL_am_int : IntervalIntegrable (fun p ↦ g p * stokesOpPlus u θ f p) volume a m :=
    (hfg_am.sub (hshift.const_mul 2)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        ((hcongr_Ioo a m ham hL_am_ae).mono fun _ h hm ↦ (h hm).symm))
  have hL_mb_int : IntervalIntegrable (fun p ↦ g p * stokesOpPlus u θ f p) volume m b :=
    hfg_mb.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      ((hcongr_Ioo m b hmb hL_mb_ae).mono fun _ h hm ↦ (h hm).symm))
  have hR_am_int : IntervalIntegrable (fun q ↦ stokesOpMinus u θ g q * f q) volume a m :=
    hfg_am.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      ((hcongr_Ioo a m ham hR_am_ae).mono fun _ h hm ↦ (h hm).symm))
  have hR_mb_int : IntervalIntegrable (fun q ↦ stokesOpMinus u θ g q * f q) volume m b :=
    (hfg_mb.sub (hshift_mb.const_mul 2)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        ((hcongr_Ioo m b hmb hR_mb_ae).mono fun _ h hm ↦ (h hm).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hL_am_int hL_mb_int,
    ← intervalIntegral.integral_add_adjacent_intervals hR_am_int hR_mb_int,
    intervalIntegral.integral_congr_ae (hcongr_Ioo a m ham hL_am_ae),
    intervalIntegral.integral_congr_ae (hcongr_Ioo m b hmb hL_mb_ae),
    intervalIntegral.integral_congr_ae (hcongr_Ioo a m ham hR_am_ae),
    intervalIntegral.integral_congr_ae (hcongr_Ioo m b hmb hR_mb_ae),
    intervalIntegral.integral_sub hfg_am (hshift.const_mul 2),
    intervalIntegral.integral_sub hfg_mb (hshift_mb.const_mul 2)]
  have htrans : (∫ q in m..b, 2 * (g (q - Real.pi) * f q)) =
      ∫ p in a..m, 2 * (g p * f (p + Real.pi)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun q ↦ 2 * (g (q - Real.pi) * f q)) Real.pi (a := a) (b := m)
    rw [show a + Real.pi = m by dsimp only [a, m]; ring,
      show m + Real.pi = b by dsimp only [m, b]; ring] at hcomp
    simpa only [add_sub_cancel_right] using hcomp.symm
  rw [htrans]; ring

/-- Non-vacuity witness at `(v, u, θ_p, θ, ε) = (0, 1, 0, -π, π/4)` simultaneously satisfying
all special-point, sector, and Stokes-interval hypotheses of Theorems 7.8 and 7.9. -/
theorem stokes_pair_and_family_nonvacuity :
    let v : ℂ := 0
    let u : ℂ := 1
    let θ_p : ℝ := 0
    let θ : ℝ := -Real.pi
    let ε : ℝ := Real.pi / 4
    ‖Complex.exp u‖ ≠ 1 ∧
      θ ∈ Set.Ioo (-theta0 u θ_p - Real.pi / 2) (-theta0 u θ_p + Real.pi / 2) ∧
      0 < ε ∧
      θ + ε < -theta0 u θ_p + Real.pi / 2 ∧
      -theta0 u θ_p - Real.pi / 2 < θ - ε ∧
      θ_p ∈ Set.Ico (u.im + θ - Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) ∧
      θ_p ∈ Set.Ioo (u.im + θ - Real.pi / 2) (u.im + θ + Real.pi / 2) ∪
        Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) ∧
      θ_p - Real.pi ∈ Set.Ioo (u.im + θ - Real.pi / 2) (u.im + θ + Real.pi / 2) ∪
        Set.Ioo (u.im + θ + Real.pi / 2) (u.im + θ + 3 * Real.pi / 2) ∧
      (∀ η : ℂ, pairSolLeftUniv v u θ_p η =
        rowMulMatrix (pairSolRightUniv v u θ_p η) stokesMatrixPlus) ∧
      (∀ η : ℂ, pairSolLeftUniv v u θ_p (η + 2 * (Real.pi : ℂ) * Complex.I) =
        rowMulMatrix (pairSolRightUniv v u θ_p η) stokesMatrixMinus) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    pairSolLeftUniv_eq_right_mul_stokesPlus 0 1 0,
    pairSolLeftUniv_add_two_pi_I_eq_right_mul_stokesMinus 0 1 0⟩
  · rw [Complex.norm_exp, Complex.one_re]
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  · simp only [theta0_apply, Complex.one_im, Set.mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · positivity
  · simp only [theta0_apply, Complex.one_im]; linarith [Real.pi_pos]
  · simp only [theta0_apply, Complex.one_im]; linarith [Real.pi_pos]
  · simp only [Complex.one_im, Set.mem_Ico]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · right
    simp only [Complex.one_im, Set.mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · left
    simp only [Complex.one_im, Set.mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

end Papers.arxiv_2203_13142

end
