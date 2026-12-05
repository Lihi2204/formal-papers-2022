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

public import Papers.arxiv_2203_13142.BorelLaplace
public import Papers.arxiv_2203_13142.IntegralAsymptotics
public import Papers.arxiv_2203_13142.IntegralSolutions

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.IntegerOrder
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Weak Solutions of the Dubrovin Equation and Resummed Functionals

This module formalizes Sections 7.1, 7.2, and 7.4 (`Stokes2DToda-20220324f.tex`, lines
1294–1362 and 1501–1529) of `arXiv:2203.13142v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* Weak test tangent space `TodaTestTangent`, weak cotangent space `TodaWeakCotangent`,
  restricted operators `opUTest` and `opVTest`, and the weak Dubrovin equation
  `IsWeakDubrovinSolUniv` (§7.1, Eqs. (7.3)–(7.5)).
* Explicit coefficients of the formal integral solutions at the special point `λ̂₀`
  (Lemma 7.1, Eqs. (7.13)–(7.16)).
* Weak resummed functionals `weakSolDsUniv` (`ds_p(ζ)`), solving the weak Dubrovin equation
  with explicit `2πi` monodromy (Proposition 7.3, Eqs. (7.47)–(7.53)).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology MeasureTheory
open scoped Real

/-! ### 1. Weak cotangent space & test tangents (§7.1, Eqs. (7.3)–(7.5)) -/

/-- Test tangent space `T_{λ̂₀} M^{test} ≅ ℂ[z, z⁻¹] ⊕ ℂ²` of Laurent-polynomial tangents. -/
abbrev TodaTestTangent : Type := AddMonoidAlgebra ℂ ℤ × ℂ × ℂ

/-- Weak cotangent space `T*_{λ̂₀} M^{weak} = (T_{λ̂₀} M^{test})*`. -/
abbrev TodaWeakCotangent : Type := Module.Dual ℂ TodaTestTangent

/-- Laurent monomial basis element `e_m = (z^m, 0, 0)` of `TodaTestTangent` (Eq. (7.3)). -/
def testBasisZ (m : ℤ) : TodaTestTangent := (AddMonoidAlgebra.single m 1, 0, 0)

/-- Unapplied definitional equation for `testBasisZ`. -/
theorem testBasisZ_def :
    testBasisZ = fun m : ℤ ↦
      ((AddMonoidAlgebra.single m (1 : ℂ), (0 : ℂ), (0 : ℂ)) : TodaTestTangent) := by rfl

/-- Coordinate basis element `e_v = (0, 1, 0)` of `TodaTestTangent` (Eq. (7.3)). -/
def testBasisV : TodaTestTangent := (0, 1, 0)

/-- Coordinate basis element `e_u = (0, 0, 1)` of `TodaTestTangent` (Eq. (7.3)). -/
def testBasisU : TodaTestTangent := (0, 0, 1)

/-- Decomposition of any `X : TodaTestTangent` in the basis `{e_m, e_v, e_u}`. -/
theorem testTangent_eq_sum (X : TodaTestTangent) :
    X = (∑ m ∈ X.1.coeff.support, X.1.coeff m • testBasisZ m) +
      X.2.1 • testBasisV + X.2.2 • testBasisU := by
  refine Prod.ext ?_ (Prod.ext (by simp [testBasisZ, testBasisV, testBasisU, Prod.snd_sum])
    (by simp [testBasisZ, testBasisV, testBasisU, Prod.snd_sum]))
  simp only [Prod.fst_add, Prod.smul_fst, testBasisV, testBasisU, smul_zero, add_zero,
    Prod.fst_sum, testBasisZ]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single X.1]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Weak cotangent functional defined by arbitrary coefficients `C_Z : ℤ → ℂ`, `C_v`, `C_u`
(Eq. (7.4)). -/
def weakCotangentOfCoeffs (C_Z : ℤ → ℂ) (C_v C_u : ℂ) : TodaWeakCotangent where
  toFun X := (X.1.coeff.sum fun m c ↦ c * C_Z m) + X.2.1 * C_v + X.2.2 * C_u
  map_add' X Y := by
    simp only [Prod.fst_add, Prod.snd_add, AddMonoidAlgebra.coeff_add]
    rw [Finsupp.sum_add_index (fun _ _ ↦ zero_mul _) (fun _ _ _ _ ↦ add_mul _ _ _)]; ring
  map_smul' a X := by
    simp only [Prod.smul_fst, Prod.smul_snd, AddMonoidAlgebra.coeff_smul, RingHom.id_apply,
      smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]; ring

/-- Pointwise evaluation of `weakCotangentOfCoeffs`. -/
@[simp] theorem weakCotangentOfCoeffs_apply (C_Z : ℤ → ℂ) (C_v C_u : ℂ) (X : TodaTestTangent) :
    weakCotangentOfCoeffs C_Z C_v C_u X =
      (X.1.coeff.sum fun m c ↦ c * C_Z m) + X.2.1 * C_v + X.2.2 * C_u := by rfl

theorem weakCotangentOfCoeffs_testBasisZ (C_Z : ℤ → ℂ) (C_v C_u : ℂ) (m : ℤ) :
    weakCotangentOfCoeffs C_Z C_v C_u (testBasisZ m) = C_Z m := by
  simp only [weakCotangentOfCoeffs_apply, testBasisZ, AddMonoidAlgebra.coeff_single, zero_mul,
    add_zero]
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]

theorem weakCotangentOfCoeffs_testBasisV (C_Z : ℤ → ℂ) (C_v C_u : ℂ) :
    weakCotangentOfCoeffs C_Z C_v C_u testBasisV = C_v := by
      simp [weakCotangentOfCoeffs_apply, testBasisV]

theorem weakCotangentOfCoeffs_testBasisU (C_Z : ℤ → ℂ) (C_v C_u : ℂ) :
    weakCotangentOfCoeffs C_Z C_v C_u testBasisU = C_u := by
      simp [weakCotangentOfCoeffs_apply, testBasisU]

/-- Extensionality for `TodaWeakCotangent` on the basis `{testBasisZ m, testBasisV, testBasisU}`. -/
theorem weakCotangent_ext {ξ₁ ξ₂ : TodaWeakCotangent}
    (hZ : ∀ m : ℤ, ξ₁ (testBasisZ m) = ξ₂ (testBasisZ m))
    (hv : ξ₁ testBasisV = ξ₂ testBasisV) (hu : ξ₁ testBasisU = ξ₂ testBasisU) : ξ₁ = ξ₂ :=
  LinearMap.ext fun X ↦ by
    conv_lhs => rw [testTangent_eq_sum X]
    conv_rhs => rw [testTangent_eq_sum X]
    simp only [map_add, map_sum, map_smul, hZ, hv, hu]

/-- Canonical linear embedding `TodaTestTangent →ₗ[ℂ] TodaWTangent`. -/
def testToWTangent : TodaTestTangent →ₗ[ℂ] TodaWTangent where
  toFun X := (X.1.coeff.sum fun m c ↦ c • coordZPow m, X.2.1, X.2.2)
  map_add' X Y := Prod.ext (by
    simp only [Prod.fst_add, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index (fun _ _ ↦ zero_smul _ _) (fun _ _ _ _ ↦ add_smul _ _ _))
    (Prod.ext rfl rfl)
  map_smul' a X := Prod.ext (by
    simp only [Prod.smul_fst, AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (h := fun m c ↦ c • coordZPow m) (fun _ ↦ zero_smul _ _),
      Finsupp.smul_sum]
    exact Finsupp.sum_congr fun m _ ↦ by rw [smul_eq_mul, mul_smul]) (Prod.ext rfl rfl)

/-- Pointwise formula for `testToWTangent`. -/
@[simp] theorem testToWTangent_apply (X : TodaTestTangent) :
    testToWTangent X = (X.1.coeff.sum fun m c ↦ c • coordZPow m, X.2.1, X.2.2) := by rfl

theorem testToWTangent_testBasisZ (m : ℤ) :
    testToWTangent (testBasisZ m) = (coordZPow m, 0, 0) :=
  Prod.ext (by
    simp only [testToWTangent_apply, testBasisZ, AddMonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (h := fun n c ↦ c • coordZPow n) (zero_smul _ _), one_smul])
    (Prod.ext rfl rfl)

theorem testToWTangent_testBasisV : testToWTangent testBasisV = (0, 1, 0) := by
  simp [testToWTangent_apply, testBasisV]

theorem testToWTangent_testBasisU : testToWTangent testBasisU = (0, 0, 1) := by
  simp [testToWTangent_apply, testBasisU]

/-- Injectivity of the embedding `testToWTangent`. -/
theorem testToWTangent_injective : Function.Injective testToWTangent := fun X Y hXY ↦ by
  refine Prod.ext ?_ (Prod.ext (congrArg (fun p ↦ p.2.1) hXY) (congrArg (fun p ↦ p.2.2) hXY))
  rw [← AddMonoidAlgebra.coeff_inj]; ext k
  have hk := congrArg (laurentCoeff k) (congrArg Prod.fst hXY)
  simp only [testToWTangent_apply, Finsupp.sum, map_sum, map_smul, laurentCoeff_coordZPow,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finsupp.mem_support_iff] at hk
  have h0 : ∀ f : AddMonoidAlgebra ℂ ℤ, (if f.coeff k ≠ 0 then f.coeff k else 0) = f.coeff k :=
    fun f ↦ by split_ifs with h <;> first | rfl | (push Not at h; exact h.symm)
  exact (h0 X.1).symm.trans (hk.trans (h0 Y.1))

/-- Restricted multiplication-by-Euler operator `𝒰` on `TodaTestTangent` at `λ̂₀ = (z, v, u)`. -/
def opUTest (v u : ℂ) : TodaTestTangent →ₗ[ℂ] TodaTestTangent where
  toFun X :=
    (v • X.1 + AddMonoidAlgebra.single (-1 : ℤ) (2 * Complex.exp u) * X.1 +
        AddMonoidAlgebra.single (0 : ℤ) (2 * Complex.exp u * X.2.2),
      2 * Complex.exp u * X.1.coeff 1 + v * X.2.1, 2 * X.2.1 + v * X.2.2)
  map_add' X Y := Prod.ext
    (by simp only [Prod.fst_add, Prod.snd_add, smul_add, mul_add,
      AddMonoidAlgebra.single_add]; abel)
    (Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]; ring) (by simp only [Prod.snd_add, Prod.fst_add]; ring))
  map_smul' a X := Prod.ext (by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, smul_add,
      mul_smul_comm, AddMonoidAlgebra.smul_single]
    rw [smul_comm v a]; congr 2; ring)
    (Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
      (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring))

/-- Action of `opUTest v u` on `testBasisZ m`. -/
@[simp] theorem opUTest_testBasisZ (v u : ℂ) (m : ℤ) :
    opUTest v u (testBasisZ m) =
      v • testBasisZ m + (2 * Complex.exp u) • testBasisZ (m - 1) +
        (if m = 1 then (2 * Complex.exp u) • testBasisV else 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (by split_ifs <;> simp [opUTest, testBasisZ, testBasisV]))
  · simp only [opUTest, LinearMap.coe_mk, AddHom.coe_mk, testBasisZ, testBasisV, mul_zero,
      AddMonoidAlgebra.single_zero, add_zero, AddMonoidAlgebra.single_mul_single, mul_one,
      Prod.fst_add, Prod.smul_fst, show (-1 : ℤ) + m = m - 1 by omega]
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]; split_ifs <;> simp
  · simp only [opUTest, LinearMap.coe_mk, AddHom.coe_mk, testBasisZ, testBasisV, mul_zero,
      add_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.snd_add, Prod.fst_add,
      Prod.smul_snd, Prod.smul_fst, smul_zero, zero_add]; split_ifs <;> simp

/-- Action of `opUTest v u` on `testBasisV`. -/
@[simp] theorem opUTest_testBasisV (v u : ℂ) :
    opUTest v u testBasisV = v • testBasisV + (2 : ℂ) • testBasisU := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [opUTest, testBasisV, testBasisU]

/-- Action of `opUTest v u` on `testBasisU`. -/
@[simp] theorem opUTest_testBasisU (v u : ℂ) :
    opUTest v u testBasisU = (2 * Complex.exp u) • testBasisZ 0 + v • testBasisU := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [opUTest, testBasisU, testBasisZ, AddMonoidAlgebra.smul_single]

/-- Restricted grading operator `𝒱` on `TodaTestTangent` at `λ̂₀ = (z, v, u)`. -/
def opVTest : TodaTestTangent →ₗ[ℂ] TodaTestTangent where
  toFun X :=
    (X.1.coeff.sum fun m c ↦ AddMonoidAlgebra.single m (((m : ℂ) - 1 / 2) * c),
      -(X.2.1 / 2), X.2.2 / 2)
  map_add' X Y := Prod.ext (by
    simp only [Prod.fst_add, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index (fun _ _ ↦ by simp) fun _ _ _ _ ↦ by
      rw [mul_add, AddMonoidAlgebra.single_add])
    (Prod.ext (by simp only [Prod.snd_add, Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring))
  map_smul' a X := Prod.ext (by
    simp only [Prod.smul_fst, AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring)
    (Prod.ext (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring)
      (by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring))

/-- Action of `opVTest` on `testBasisZ m`. -/
@[simp] theorem opVTest_testBasisZ (m : ℤ) :
    opVTest (testBasisZ m) = ((m : ℂ) - 1 / 2) • testBasisZ m := by
  refine Prod.ext ?_ (Prod.ext (by simp [opVTest, testBasisZ]) (by simp [opVTest, testBasisZ]))
  simp only [opVTest, LinearMap.coe_mk, AddHom.coe_mk, testBasisZ, AddMonoidAlgebra.coeff_single,
    Prod.smul_fst]
  rw [Finsupp.sum_single_index (by simp), mul_one, AddMonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]

/-- Action of `opVTest` on `testBasisV`. -/
@[simp] theorem opVTest_testBasisV : opVTest testBasisV = (-(1 / 2 : ℂ)) • testBasisV := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [opVTest, testBasisV]

/-- Action of `opVTest` on `testBasisU`. -/
@[simp] theorem opVTest_testBasisU : opVTest testBasisU = (1 / 2 : ℂ) • testBasisU := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [opVTest, testBasisU]

/-- Intertwining of `opUTest` with `opU` at `specialPoint v u hu`. -/
theorem testToWTangent_opUTest (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (X : TodaTestTangent) :
    testToWTangent (opUTest v u X) = opU (specialPoint v u hu) (testToWTangent X) := by
  rw [testTangent_eq_sum X]; simp only [map_add, map_sum, map_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_)
    (congrArg _ (by rw [opUTest_testBasisV, map_add, map_smul, map_smul,
      testToWTangent_testBasisV, testToWTangent_testBasisU, opU_specialPoint]; simp)))
    (congrArg _ (by
      rw [opUTest_testBasisU, map_add, map_smul, map_smul, testToWTangent_testBasisZ,
        testToWTangent_testBasisU, opU_specialPoint]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Algebra.algebraMap_eq_smul_one]))
  rw [opUTest_testBasisZ, map_add, map_add, map_smul, map_smul, testToWTangent_testBasisZ,
    testToWTangent_testBasisZ, opU_specialPoint]
  refine Prod.ext ?_ (Prod.ext ?_ (by split_ifs <;> simp [testBasisV]))
  · simp only [Prod.fst_add, Prod.smul_fst, map_zero, mul_zero, add_zero]
    rw [show (testToWTangent (if m = 1 then (2 * Complex.exp u) • testBasisV else 0)).1 = 0 by
      split_ifs <;> simp [testBasisV], add_zero, add_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, ← coordZPow_neg_one, ← coordZPow_add,
      show -1 + m = m - 1 by omega]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_zero, zero_add,
      mul_zero, add_zero, laurentCoeff_coordZPow]
    by_cases hm : m = 1
    · subst hm; simp [testBasisV]
    · simp [hm, (Ne.symm hm : (1 : ℤ) ≠ m)]

/-- Intertwining of `opVTest` with `opV` at `specialPoint v u hu`. -/
theorem testToWTangent_opVTest (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (X : TodaTestTangent) :
    testToWTangent (opVTest X) = opV (specialPoint v u hu) (testToWTangent X) := by
  rw [testTangent_eq_sum X]; simp only [map_add, map_sum, map_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_)
    (congrArg _ (by
      rw [opVTest_testBasisV, map_smul, testToWTangent_testBasisV, opV_specialPoint]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp)))
    (congrArg _ (by
      rw [opVTest_testBasisU, map_smul, testToWTangent_testBasisU, opV_specialPoint]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp))
  rw [opVTest_testBasisZ, map_smul, testToWTangent_testBasisZ, opV_specialPoint]
  refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
  simp only [Prod.smul_fst, derivCircle_coordZPow, mul_smul_comm, ← coordZPow_one,
    ← coordZPow_add, show 1 + (m - 1) = m by omega, ← add_smul]; congr 1; ring

/-- Weak Dubrovin equation on the universal cover `ζ = e^η` at the special point `λ̂₀ = (z, v, u)`
(Eq. (7.5)): `∂_η ⟨ξ(η), X⟩ = ⟨ξ(η), (e^η 𝒰 - 𝒱) X⟩` for all `X ∈ TodaTestTangent`. -/
def IsWeakDubrovinSolUniv (v u : ℂ) (ξ : ℂ → TodaWeakCotangent) : Prop :=
  ∀ (η : ℂ) (X : TodaTestTangent),
    HasDerivAt (fun w ↦ ξ w X) (ξ η (Complex.exp η • opUTest v u X - opVTest X)) η

/-- Unfolding equivalence for `IsWeakDubrovinSolUniv`. -/
@[simp] theorem isWeakDubrovinSolUniv_iff (v u : ℂ) (ξ : ℂ → TodaWeakCotangent) :
    IsWeakDubrovinSolUniv v u ξ ↔
      ∀ (η : ℂ) (X : TodaTestTangent),
        HasDerivAt (fun w ↦ ξ w X) (ξ η (Complex.exp η • opUTest v u X - opVTest X)) η := Iff.rfl

/-! ### 2. Lemma 7.1: Coefficients of formal integral solutions at `λ̂₀` (§7.2,
  Eqs. (7.13)–(7.16)) -/

private lemma iteratedDeriv_sub_mul_self (n : ℕ) {p : ℂ} :
    ∀ {q : ℂ → ℂ}, AnalyticAt ℂ q p →
      iteratedDeriv (n + 1) (fun z ↦ (z - p) * q z) p = (n + 1 : ℂ) * iteratedDeriv n q p := by
  induction n with
  | zero =>
    intro q hq; rw [iteratedDeriv_one, iteratedDeriv_zero,
      (((hasDerivAt_id' p).sub_const p).fun_mul hq.differentiableAt.hasDerivAt).deriv]; ring
  | succ n ih =>
    intro q hq; rw [iteratedDeriv_succ']
    have hd_ev : deriv (fun z ↦ (z - p) * q z) =ᶠ[𝓝 p] fun z ↦ q z + (z - p) * deriv q z :=
      (hq.eventually_analyticAt.mono fun _ hz ↦ hz.differentiableAt).mono fun z hz ↦ by
        simpa [one_mul] using (((hasDerivAt_id' z).sub_const p).fun_mul hz.hasDerivAt).deriv
    have hcd2 : ContDiffAt ℂ (n + 1 : ℕ) (fun z ↦ (z - p) * deriv q z) p :=
      ((analyticAt_id.fun_sub analyticAt_const).fun_mul hq.deriv).contDiffAt (n := (n + 1 : ℕ))
    rw [hd_ev.iteratedDeriv_eq (n + 1), iteratedDeriv_fun_add (hq.contDiffAt (n := (n + 1 : ℕ)))
      hcd2, ih hq.deriv, ← iteratedDeriv_succ']; push_cast; ring

private lemma analyticOnNhd_dslope_of {h : ℂ → ℂ} {p : ℂ} {s : Set ℂ}
    (hh : AnalyticOnNhd ℂ h s) : AnalyticOnNhd ℂ (dslope h p) s := fun z hz ↦ by
  by_cases hzp : z = p
  · subst hzp; exact (hh z hz).dslope z
  · have hev : dslope h p =ᶠ[𝓝 z] fun w ↦ (w - p)⁻¹ * (h w - h p) :=
      Filter.Eventually.mono (isOpen_compl_singleton.mem_nhds hzp) fun w hw ↦ by
        rw [dslope_of_ne _ hw, slope_def_field, div_eq_inv_mul]
    exact (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hzp)).mul
      ((hh z hz).sub analyticAt_const)).congr hev.symm

private lemma residueAt_div_pow (n : ℕ) {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ {h : ℂ → ℂ}, AnalyticOnNhd ℂ h (closedBall p ρ) →
      residueAt p (fun z ↦ h z / (z - p) ^ (n + 1)) ρ =
        iteratedDeriv n h p / (n.factorial : ℂ) := by
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  induction n with
  | zero =>
    intro h hh
    simp only [zero_add, pow_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      residueAt_apply]
    have hdiff : DifferentiableOn ℂ h (closedBall p ρ) :=
      fun z hz ↦ (hh z hz).differentiableAt.differentiableWithinAt
    rw [circleIntegral.integral_congr hρ.le fun z _ ↦ (by simp [div_eq_inv_mul] :
      h z / (z - p) = (z - p)⁻¹ • h z), hdiff.circleIntegral_sub_inv_smul (mem_ball_self hρ),
      smul_eq_mul, inv_mul_cancel_left₀ h2pi_ne]
  | succ n ih =>
    intro h hh
    have hds_an : AnalyticOnNhd ℂ (dslope h p) (closedBall p ρ) := analyticOnNhd_dslope_of hh
    have hsub_ne : ∀ z ∈ sphere p ρ, z - p ≠ 0 := fun z hz ↦ by
      rw [mem_sphere, dist_eq_norm] at hz; exact norm_pos_iff.mp (hz.symm ▸ hρ)
    have hdecomp : ∀ z ∈ sphere p ρ, h z / (z - p) ^ (n + 2) =
        h p * (z - p) ^ (-((n + 2 : ℕ) : ℤ)) + dslope h p z / (z - p) ^ (n + 1) := fun z hz ↦ by
      have h1 : h z = h p + (z - p) * dslope h p z := by
        have := sub_smul_dslope h p z; rw [smul_eq_mul] at this; linear_combination -this
      rw [h1, add_div, div_eq_mul_inv, zpow_neg, zpow_natCast]; congr 1
      rw [pow_succ']; field_simp [hsub_ne z hz]
    have hci1 : CircleIntegrable (fun z ↦ h p * (z - p) ^ (-((n + 2 : ℕ) : ℤ))) p ρ :=
      (continuousOn_const.mul (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) _
        fun z hz ↦ Or.inl (hsub_ne z hz))).circleIntegrable hρ.le
    have hci2 : CircleIntegrable (fun z ↦ dslope h p z / (z - p) ^ (n + 1)) p ρ :=
      (ContinuousOn.div
        (fun z hz ↦ (hds_an z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt)
        ((continuousOn_id.sub continuousOn_const).pow _)
        fun z hz ↦ pow_ne_zero _ (hsub_ne z hz)).circleIntegrable hρ.le
    rw [residueAt_apply, circleIntegral.integral_congr hρ.le hdecomp,
      circleIntegral.integral_add hci1 hci2, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by omega : (-((n + 2 : ℕ) : ℤ)) ≠ -1),
      mul_zero, zero_add]
    have hres := ih hds_an; rw [residueAt_apply] at hres; rw [hres]
    have hiter : iteratedDeriv (n + 1) h p = (n + 1 : ℂ) * iteratedDeriv n (dslope h p) p := by
      have heq : h = fun z ↦ h p + (z - p) * dslope h p z := funext fun z ↦ by
        have := sub_smul_dslope h p z; rw [smul_eq_mul] at this; linear_combination -this
      have hcd2 : ContDiffAt ℂ (n + 1 : ℕ) (fun z ↦ (z - p) * dslope h p z) p :=
        ((analyticAt_id.fun_sub analyticAt_const).fun_mul
          (hds_an p (mem_closedBall_self hρ.le))).contDiffAt (n := (n + 1 : ℕ))
      conv_lhs => rw [heq]
      rw [iteratedDeriv_fun_add contDiffAt_const hcd2, iteratedDeriv_const,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        zero_add, iteratedDeriv_sub_mul_self n (hds_an p (mem_closedBall_self hρ.le))]
    rw [hiter, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [(by exact_mod_cast Nat.succ_ne_zero n : ((n : ℂ) + 1) ≠ 0)]

private lemma iteratedDeriv_exp_mul_log_div (n : ℕ) {p : ℂ} :
    ∀ (α : ℂ) {z : ℂ}, z / p ∈ Complex.slitPlane →
      iteratedDeriv n (fun w ↦ Complex.exp (α * Complex.log (w / p))) z =
        (descPochhammer ℤ n).smeval α * p⁻¹ ^ n * Complex.exp ((α - n) * Complex.log (z / p)) := by
  induction n with
  | zero => intro α z _; simp
  | succ n ih =>
    intro α z hz; rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun w ↦ Complex.exp (α * Complex.log (w / p))) =ᶠ[𝓝 z]
        fun w ↦ (descPochhammer ℤ n).smeval α * p⁻¹ ^ n *
          Complex.exp ((α - n) * Complex.log (w / p)) :=
      Filter.Eventually.mono
        ((Complex.isOpen_slitPlane.preimage (continuous_id.div_const p)).mem_nhds hz)
        fun w hw ↦ ih α hw
    rw [hev.deriv_eq]
    have hd_div : HasDerivAt (fun t ↦ t / p) p⁻¹ z := by
      simpa [one_div] using (hasDerivAt_id z).div_const p
    have hd_log : HasDerivAt (fun t ↦ Complex.log (t / p)) ((z / p)⁻¹ * p⁻¹) z := by
      change HasDerivAt (Complex.log ∘ fun t ↦ t / p) _ z
      exact (Complex.hasDerivAt_log hz).comp z hd_div
    rw [(((hd_log.const_mul (α - n)).cexp).const_mul
      ((descPochhammer ℤ n).smeval α * p⁻¹ ^ n)).deriv,
      show (z / p)⁻¹ = Complex.exp (-Complex.log (z / p)) by
        rw [Complex.exp_neg, Complex.exp_log (Complex.slitPlane_ne_zero hz)],
      descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_succ,
      show (α - ((n + 1 : ℕ) : ℂ)) * Complex.log (z / p) =
        (α - (n : ℂ)) * Complex.log (z / p) + (-Complex.log (z / p)) by push_cast; ring,
      Complex.exp_add]
    simp only [nsmul_eq_mul]; ring

private lemma evalCircle_wCoordSigma_specialPoint (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    {p : ℂ} (hp : p ∈ unitCircle) :
    evalCircle (wCoordSigma (specialPoint v u hu)) p = 1 + Complex.exp u / p ^ 2 := by
  have hp0 : projLe 0 coordZ = 0 := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projLe, laurentCoeff_coordZ,
      map_zero]; split_ifs <;> first | omega | rfl
  have hsig : wCoordSigma (specialPoint v u hu) = 1 + Complex.exp u • coordZInv ^ 2 := by
    rw [wCoordSigma_def, todaSigma_def, todaW_wCoordToManifold, todaLambda_wCoordToManifold,
      show (specialPoint v u hu).toWCoordPoint.w = coordZ from specialPoint_w v u hu,
      derivCircle_coordZ, divCircle_one, wCoordLambda_def,
      show (specialPoint v u hu).toWCoordPoint.w = coordZ from specialPoint_w v u hu,
      show (specialPoint v u hu).toWCoordPoint.v = v from specialPoint_v v u hu,
      show (specialPoint v u hu).toWCoordPoint.u = u from specialPoint_u v u hu, hp0, zero_add,
      map_sub, map_sub, derivCircle_coordZ, derivCircle_algebraMap, sub_zero,
      derivCircle.map_smul, derivCircle_coordZInv, smul_neg, sub_neg_eq_add]
  rw [hsig, evalCircle_add, evalCircle_one hp, evalCircle_smul, evalCircle_pow _ _ hp,
    evalCircle_coordZInv hp, inv_pow, div_eq_mul_inv]

private lemma evalCircle_lambdaSigma_specialPoint (v u σ : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    {z : ℂ} (hz : z ∈ unitCircle) :
    evalCircle (lambdaSigma (specialPoint v u hu) σ) z =
      (σ - 1) * z + v + Complex.exp u / z := by
  have hp1 : projGe 1 coordZ = coordZ := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projGe, laurentCoeff_coordZ]; split_ifs <;> first | omega | rfl
  rw [lambdaSigma_eq, specialPoint_w, specialPoint_v, specialPoint_u, hp1, add_sub_cancel_right,
    evalCircle_add, evalCircle_add, evalCircle_smul, evalCircle_coordZ hz,
    evalCircle_algebraMap _ hz, evalCircle_smul, evalCircle_coordZInv hz, div_eq_mul_inv]

private lemma projGe_one_coordZPow (m : ℤ) :
    projGe 1 (coordZPow m) = if 1 ≤ m then coordZPow m else 0 := laurentCoeff_ext fun k ↦ by
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceIte, laurentCoeff_projGe, laurentCoeff_coordZPow]
    split_ifs <;> first | omega | rfl
  · simp only [hm, ↓reduceIte, laurentCoeff_projGe, laurentCoeff_coordZPow, map_zero]
    split_ifs <;> first | omega | rfl

private lemma morseSaddleCoeff_specialPoint_zpow (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (m : ℤ) (k : ℕ) :
    let pt := specialPoint v u hu
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    let σ : ℂ := evalCircle (wCoordSigma pt) p
    let s_c : ℂ :=
      -Complex.exp (-(θ_p : ℂ) * Complex.I) * Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2)
    morseSaddleCoeff (lambdaSigmaFun pt σ) (fun z ↦ z ^ m / z) p s_c k =
      (1 / 2 : ℂ) * p ^ m * (-Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2)) *
        formalPhiCoeff u p m k := by
  intro pt p σ s_c
  have hp : p ∈ unitCircle := mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p)
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hσ : σ = 1 + Complex.exp u / p ^ 2 := evalCircle_wCoordSigma_specialPoint v u hu hp
  let f : ℂ → ℂ := fun z ↦ (Complex.exp u / p ^ 2) * z + v + Complex.exp u / z
  have hlam_ev : lambdaSigmaFun pt σ =ᶠ[𝓝 p] f :=
    eventuallyEq_nhds_of_analyticAt_unitCircle hp ((lambdaSigmaFun_spec pt σ).1 p hp)
      (((analyticAt_const.mul analyticAt_id).add analyticAt_const).add
        (analyticAt_const.div analyticAt_id hp0)) fun z hz ↦ by
      rw [(lambdaSigmaFun_spec pt σ).2 z hz, evalCircle_lambdaSigma_specialPoint v u σ hu hz, hσ]
      dsimp only [f]; ring
  have hf_deriv : ∀ z ≠ 0, HasDerivAt f (Complex.exp u / p ^ 2 - Complex.exp u / z ^ 2) z :=
    fun z hz ↦ by
      have h1 : HasDerivAt (fun w ↦ (Complex.exp u / p ^ 2) * w + v) (Complex.exp u / p ^ 2) z := by
        simpa using ((hasDerivAt_id z).const_mul (Complex.exp u / p ^ 2)).add_const v
      have h2 : HasDerivAt (fun w ↦ Complex.exp u / w) (-(Complex.exp u / z ^ 2)) z := by
        simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hz).const_mul (Complex.exp u)
      simpa [sub_eq_add_neg] using h1.fun_add h2
  have hf1 : deriv f p = 0 := by rw [(hf_deriv p hp0).deriv, sub_self]
  have hf2_val : deriv (deriv f) p = 2 * Complex.exp u / p ^ 3 := by
    have hdev : deriv f =ᶠ[𝓝 p] fun z ↦ Complex.exp u / p ^ 2 - Complex.exp u / z ^ 2 :=
      Filter.Eventually.mono (isOpen_compl_singleton.mem_nhds hp0) fun z hz ↦ (hf_deriv z hz).deriv
    rw [hdev.deriv_eq]
    have hdiv := (hasDerivAt_const p (Complex.exp u)).fun_div
      (by simpa using (hasDerivAt_id p).fun_pow 2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * p) p)
      (pow_ne_zero 2 hp0)
    rw [((hasDerivAt_const p _).fun_sub hdiv).deriv]; field_simp [hp0]; ring
  have hsc_sq : s_c ^ 2 = deriv (deriv f) p / 2 := by
    rw [hf2_val]; dsimp only [s_c, p]
    rw [mul_pow, neg_sq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      show (2 : ℕ) * (-(θ_p : ℂ) * Complex.I) + (2 : ℕ) * ((u - (θ_p : ℂ) * Complex.I) / 2) =
        u + -(((3 : ℕ) : ℂ) * ((θ_p : ℂ) * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul]
    field_simp [Complex.exp_ne_zero _]
  have hlam2_val : deriv (deriv (lambdaSigmaFun pt σ)) p = deriv (deriv f) p :=
    (hlam_ev.deriv).deriv_eq
  have hlam2_ne : deriv (deriv (lambdaSigmaFun pt σ)) p ≠ 0 := by
    rw [hlam2_val, hf2_val]
    exact div_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero u)) (pow_ne_zero 3 hp0)
  have hg_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ m / z) p :=
    (analyticAt_id.zpow hp0).div analyticAt_id hp0
  obtain ⟨ρ₀, hρ₀, hres⟩ := morseSaddleCoeff_eq_residueAt ((lambdaSigmaFun_spec pt σ).1 p hp)
    (by rw [hlam_ev.deriv_eq, hf1]) hlam2_ne hg_an (by rw [hlam2_val]; exact hsc_sq)
  have hre_of_ball : ∀ z ∈ ball p 1, 0 < (z / p).re := fun z hzb ↦ by
    have hz_div : ‖z / p - 1‖ < 1 := by
      rw [show z / p - 1 = (z - p) / p by field_simp [hp0], norm_div, mem_unitCircle_iff.mp hp,
        div_one]
      simpa [dist_eq_norm] using mem_ball.mp hzb
    have h1 : |(z / p).re - 1| < 1 :=
      (by simpa using Complex.abs_re_le_norm (z / p - 1) : |(z / p).re - 1| ≤ ‖z / p - 1‖).trans_lt
        hz_div
    linarith [(abs_lt.mp h1).1]
  have hmorse_ev : morseCoord (lambdaSigmaFun pt σ) p =ᶠ[𝓝 p]
      fun z ↦ (z - p) * Complex.exp (-(Complex.log (z / p)) / 2) := by
    have hsub : (fun w ↦ lambdaSigmaFun pt σ w - lambdaSigmaFun pt σ p) =ᶠ[𝓝 p]
        fun w ↦ f w - f p := hlam_ev.mono fun w hw ↦ by dsimp only; rw [hw, hlam_ev.self_of_nhds]
    have hcomb : dslope (fun w ↦ lambdaSigmaFun pt σ w - lambdaSigmaFun pt σ p) p =ᶠ[𝓝 p]
        fun w ↦ (w - p) * (Complex.exp u / (w * p ^ 2)) := by
      filter_upwards [hsub, isOpen_compl_singleton.mem_nhds hp0] with w hw hw0
      have hw0' : w ≠ 0 := hw0
      by_cases hwp : w = p
      · subst hwp; rw [dslope_same, hsub.deriv_eq, deriv_sub_const, hf1, sub_self, zero_mul]
      · rw [dslope_of_ne _ hwp, slope_def_field, hw]; dsimp only [f]
        field_simp [hw0', hp0, sub_ne_zero.mpr hwp]; ring
    have h0val : dslope (fun w ↦ lambdaSigmaFun pt σ w - lambdaSigmaFun pt σ p) p p = 0 := by
      have h0 := hcomb.self_of_nhds; dsimp only at h0; rw [h0, sub_self, zero_mul]
    have hderiv_comb :
        deriv (dslope (fun w ↦ lambdaSigmaFun pt σ w - lambdaSigmaFun pt σ p) p) p =
          Complex.exp u / (p * p ^ 2) := by
      rw [hcomb.deriv_eq]
      have hq_an : AnalyticAt ℂ (fun w ↦ Complex.exp u / (w * p ^ 2)) p :=
        analyticAt_const.fun_div (analyticAt_id.fun_mul analyticAt_const)
          (mul_ne_zero hp0 (pow_ne_zero 2 hp0))
      simpa using (((hasDerivAt_id p).sub_const p).fun_mul hq_an.differentiableAt.hasDerivAt).deriv
    filter_upwards [hcomb, Metric.ball_mem_nhds p zero_lt_one] with z hz hzb
    have hre := hre_of_ball z hzb
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_div, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have hd2 : dslope (dslope (fun w ↦ lambdaSigmaFun pt σ w - lambdaSigmaFun pt σ p) p) p z =
        Complex.exp u / (z * p ^ 2) := by
      by_cases hzp : z = p
      · subst hzp; rw [dslope_same, hderiv_comb]
      · rw [dslope_of_ne _ hzp, slope_def_field, hz, h0val, sub_zero,
          mul_div_cancel_left₀ _ (sub_ne_zero.mpr hzp)]
    rw [morseCoord_apply, hlam2_val, hf2_val, hd2,
      show (2 * Complex.exp u / p ^ 3 / 2)⁻¹ * (Complex.exp u / (z * p ^ 2)) = (z / p)⁻¹ by
        field_simp [hp0, hz0, Complex.exp_ne_zero u],
      Complex.log_inv _ (by
        have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
        linarith [(abs_lt.mp hlt).2, Real.pi_pos])]
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp hmorse_ev
  let ρ : ℝ := min (ρ₀ / 2) (min (r₁ / 2) (1 / 2))
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀) (lt_min (half_pos hr₁) (by norm_num))
  have hρ_lt_r₁ : ρ < r₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁)
  have hρ_lt_one : ρ < 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  rw [hres k ρ ⟨hρ_pos, (min_le_left _ _).trans_lt (half_lt_self hρ₀)⟩]
  let α : ℂ := (m : ℂ) + (k : ℂ) - 1 / 2
  let h : ℂ → ℂ := fun z ↦ Complex.exp (α * Complex.log (z / p))
  have hcb_slit : ∀ z ∈ closedBall p ρ, z / p ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hre_of_ball z (closedBall_subset_ball hρ_lt_one hz)))
  have hcongr_res : residueAt p
        (fun z ↦ z ^ m / z / (s_c * morseCoord (lambdaSigmaFun pt σ) p z) ^ (2 * k + 1)) ρ =
      (s_c ^ (2 * k + 1))⁻¹ * p ^ (m - 1) *
        residueAt p (fun z ↦ h z / (z - p) ^ (2 * k + 1)) ρ := by
    rw [residueAt_apply, residueAt_apply, mul_assoc,
      mul_left_comm ((s_c ^ (2 * k + 1))⁻¹ * p ^ (m - 1)), ← mul_assoc,
      ← circleIntegral.integral_const_mul ((s_c ^ (2 * k + 1))⁻¹ * p ^ (m - 1)), mul_assoc]
    congr 1; refine circleIntegral.integral_congr hρ_pos.le fun z hz ↦ ?_
    have hzp0 : z / p ≠ 0 := Complex.slitPlane_ne_zero (hcb_slit z (sphere_subset_closedBall hz))
    have hz0 : z ≠ 0 := fun h0 ↦ hzp0 (by rw [h0, zero_div])
    have hpow_m : (s_c * morseCoord (lambdaSigmaFun pt σ) p z) ^ (2 * k + 1) =
        s_c ^ (2 * k + 1) * ((z - p) ^ (2 * k + 1) *
          Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (-Complex.log (z / p) / 2))) := by
      rw [hr₁_sub ((mem_sphere.mp hz).trans_lt hρ_lt_r₁)]; dsimp only
      rw [mul_pow, Complex.exp_nat_mul]; congr 1; rw [mul_pow]
    rw [hpow_m,
      show z ^ m / z = p ^ (m - 1) * Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.log (z / p)) by
        rw [Complex.exp_int_mul, Complex.exp_log hzp0, div_zpow, zpow_sub₀ hp0, zpow_sub₀ hz0,
          zpow_one, zpow_one]; field_simp [hp0, hz0]]
    have hdiv_exp : Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.log (z / p)) /
        Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (-Complex.log (z / p) / 2)) = h z := by
      dsimp only [h, α]; rw [← Complex.exp_sub]; congr 1; push_cast; ring
    rw [← hdiv_exp]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hh_an : AnalyticOnNhd ℂ h (closedBall p ρ) := fun z hz ↦
    (analyticAt_const.mul ((analyticAt_id.div analyticAt_const hp0).clog (hcb_slit z hz))).cexp
  rw [hcongr_res, residueAt_div_pow (2 * k) hρ_pos hh_an]
  have hiter := iteratedDeriv_exp_mul_log_div (2 * k) α (by
    rw [div_self hp0]; exact Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))
  rw [div_self hp0, Complex.log_one, mul_zero, Complex.exp_zero, mul_one] at hiter
  have hsc_inv_pow : (s_c ^ (2 * k + 1))⁻¹ * p ^ (m - 1) * p⁻¹ ^ (2 * k) =
      (p / Complex.exp u) ^ k * p ^ m * (-Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2)) := by
    have hsc_inv : s_c⁻¹ = -p * Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2) := by
      dsimp only [s_c, p]
      rw [mul_inv, inv_neg, ← Complex.exp_neg, ← Complex.exp_neg,
        show -(-(θ_p : ℂ) * Complex.I) = (θ_p : ℂ) * Complex.I by ring,
        show -((u - (θ_p : ℂ) * Complex.I) / 2) = ((θ_p : ℂ) * Complex.I - u) / 2 by ring]
    have hsq_exp : Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2) ^ 2 = p / Complex.exp u := by
      rw [← Complex.exp_nat_mul, show (2 : ℕ) * (((θ_p : ℂ) * Complex.I - u) / 2) =
        (θ_p : ℂ) * Complex.I + (-u) by push_cast; ring, Complex.exp_add, Complex.exp_neg,
        div_eq_mul_inv]
    rw [← inv_pow, hsc_inv, pow_succ, pow_mul, mul_pow, neg_sq, hsq_exp, zpow_sub₀ hp0, zpow_one,
      mul_pow, div_pow, inv_pow, ← pow_mul]
    field_simp [hp0, Complex.exp_ne_zero u]
  rw [hiter, formalPhiCoeff_apply, mul_div_right_comm,
    show (descPochhammer ℤ (2 * k)).smeval α / ((2 * k).factorial : ℂ) = Ring.choose α (2 * k) by
      rw [Ring.choose_eq_smul, smul_eq_mul, div_eq_inv_mul]]
  linear_combination ((1 / 2 : ℂ) * (Complex.Gamma (1 / 2 - (k : ℂ)))⁻¹ * Ring.choose α (2 * k)) *
    hsc_inv_pow

private lemma asympCoeffCircle_specialPoint_of_mul_zpow (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (X : TodaWTangent) (c : ℂ) (m : ℤ) (k : ℕ)
    (hX : ∀ z (hz : z ∈ unitCircle),
      dLambdaSigma u (evalCircle (wCoordSigma (specialPoint v u hu))
        (Complex.exp ((θ_p : ℂ) * Complex.I))) z hz X = c * z ^ m) :
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    asympCoeffCircle (specialPoint v u hu) p
        (mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p))
        (-Complex.exp (-(θ_p : ℂ) * Complex.I) * Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2))
        k X =
      c * ((1 / 2 : ℂ) * p ^ m * (-Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2)) *
        formalPhiCoeff u p m k) := by
  intro p
  have hp : p ∈ unitCircle := mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p)
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  let σ : ℂ := evalCircle (wCoordSigma (specialPoint v u hu)) p
  rw [asympCoeffCircle_apply]
  have hg_ev : (fun z ↦ dLambdaSigmaFun (specialPoint v u hu) σ X z / z) =ᶠ[𝓝 p]
      fun z ↦ c * (z ^ m / z) :=
    eventuallyEq_nhds_of_analyticAt_unitCircle hp
      ((analyticAt_dLambdaSigmaFun _ σ X hp).div analyticAt_id hp0)
      (analyticAt_const.mul ((analyticAt_id.zpow hp0).div analyticAt_id hp0)) fun z hz ↦ by
      rw [dLambdaSigmaFun_eq_on_unitCircle _ σ X hz, specialPoint_u, hX z hz]; ring
  rw [morseSaddleCoeff_congr k hg_ev, morseSaddleCoeff_smul,
    morseSaddleCoeff_specialPoint_zpow v u hu θ_p m k]

/-- **Lemma 7.1 (Eq. (7.13))**: formal integral solution coefficients on `e_m` (`m ≥ 1`) at the
special point `λ̂₀ = (z, v, u)`. -/
theorem asympCoeffCircle_specialPoint_testBasisZ_pos (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) {m : ℤ} (hm : 1 ≤ m) (k : ℕ) :
    asympCoeffCircle (specialPoint v u hu) (Complex.exp ((θ_p : ℂ) * Complex.I))
        (mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p))
        (-Complex.exp (-(θ_p : ℂ) * Complex.I) * Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2))
        k (testToWTangent (testBasisZ m)) =
      (1 / 2 : ℂ) * (1 + Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
        Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
        (-Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2)) *
        formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) m k := by
  have hp := mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p)
  rw [asympCoeffCircle_specialPoint_of_mul_zpow v u hu θ_p _
    (evalCircle (wCoordSigma (specialPoint v u hu)) (Complex.exp ((θ_p : ℂ) * Complex.I))) m k
    fun z hz ↦ by
      rw [dLambdaSigma_apply, testToWTangent_testBasisZ, projGe_one_coordZPow,
        ite_eq_left_iff.mpr (fun h ↦ absurd hm h), evalCircle_coordZPow m hz]; ring,
    evalCircle_wCoordSigma_specialPoint v u hu hp]; ring

/-- **Lemma 7.1 (Eq. (7.14))**: formal integral solution coefficients on `e_m` (`m ≤ 0`) at the
special point `λ̂₀ = (z, v, u)`. -/
theorem asympCoeffCircle_specialPoint_testBasisZ_nonpos (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) {m : ℤ} (hm : m ≤ 0) (k : ℕ) :
    asympCoeffCircle (specialPoint v u hu) (Complex.exp ((θ_p : ℂ) * Complex.I))
        (mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p))
        (-Complex.exp (-(θ_p : ℂ) * Complex.I) * Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2))
        k (testToWTangent (testBasisZ m)) =
      (1 / 2 : ℂ) * (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
        Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
        (-Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2)) *
        formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) m k := by
  have hp := mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p)
  have hnot : ¬ (1 : ℤ) ≤ m := by omega
  rw [asympCoeffCircle_specialPoint_of_mul_zpow v u hu θ_p _
    (evalCircle (wCoordSigma (specialPoint v u hu)) (Complex.exp ((θ_p : ℂ) * Complex.I)) - 1) m k
    fun z hz ↦ by
      rw [dLambdaSigma_apply, testToWTangent_testBasisZ, projGe_one_coordZPow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), evalCircle_coordZPow m hz, evalCircle_zero]
      ring, evalCircle_wCoordSigma_specialPoint v u hu hp]; ring

/-- **Lemma 7.1 (Eq. (7.15))**: formal integral solution coefficients on `e_v` at the special point
`λ̂₀ = (z, v, u)`. -/
theorem asympCoeffCircle_specialPoint_testBasisV (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (k : ℕ) :
    asympCoeffCircle (specialPoint v u hu) (Complex.exp ((θ_p : ℂ) * Complex.I))
        (mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p))
        (-Complex.exp (-(θ_p : ℂ) * Complex.I) * Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2))
        k (testToWTangent testBasisV) =
      (1 / 2 : ℂ) * (-Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2)) *
        formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) 0 k := by
  rw [asympCoeffCircle_specialPoint_of_mul_zpow v u hu θ_p _ 1 0 k fun z _ ↦ by
    rw [dLambdaSigma_apply, testToWTangent_testBasisV, map_zero, evalCircle_zero, zpow_zero]; ring,
    zpow_zero]; ring

/-- **Lemma 7.1 (Eq. (7.16))**: formal integral solution coefficients on `e_u` at the special point
`λ̂₀ = (z, v, u)`. -/
theorem asympCoeffCircle_specialPoint_testBasisU (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (θ_p : ℝ) (k : ℕ) :
    asympCoeffCircle (specialPoint v u hu) (Complex.exp ((θ_p : ℂ) * Complex.I))
        (mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I θ_p))
        (-Complex.exp (-(θ_p : ℂ) * Complex.I) * Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2))
        k (testToWTangent testBasisU) =
      (1 / 2 : ℂ) * (-Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2)) *
        formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) (-1) k := by
  rw [asympCoeffCircle_specialPoint_of_mul_zpow v u hu θ_p _ (Complex.exp u) (-1) k fun z _ ↦ by
    rw [dLambdaSigma_apply, testToWTangent_testBasisU, map_zero, evalCircle_zero, zpow_neg_one]
    ring, zpow_neg_one]
  have hexp_comb : Complex.exp u * (Complex.exp ((θ_p : ℂ) * Complex.I))⁻¹ *
      (-Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2)) =
      -Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2) := by
    rw [← Complex.exp_neg, mul_neg, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  linear_combination ((1 / 2 : ℂ) *
    formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) (-1) k) * hexp_comb

/-! ### 3. Weak resummed functionals `ds_p(ζ)` (§7.4, Eqs. (7.47)–(7.50)) -/

/-- Resummed weak functional `ds_p(e^η) ∈ TodaWeakCotangent` at the special point `λ̂₀ = (z, v, u)`
for `p = e^{i θ_p}` on the universal cover `ζ = e^η` (Eqs. (7.47)–(7.50)). -/
def weakSolDsUniv (v u : ℂ) (θ_p : ℝ) (η : ℂ) : TodaWeakCotangent :=
  let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  let w : ℂ := η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)
  weakCotangentOfCoeffs
    (fun m ↦ (Complex.I * (Real.pi : ℂ))⁻¹ *
      (if 1 ≤ m then Complex.exp u / p ^ 2 + 1 else Complex.exp u / p ^ 2) *
      p ^ m * Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) * Complex.besselKUniv m w)
    ((Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
      Complex.besselKUniv 0 w)
    ((Complex.I * (Real.pi : ℂ))⁻¹ * (Complex.exp u / p) * Complex.exp (Complex.exp η * v) *
      Complex.exp (η / 2) * Complex.besselKUniv 1 w)

/-- Evaluation of `weakSolDsUniv` on `testBasisZ m` (general `m : ℤ`). -/
@[simp] theorem weakSolDsUniv_testBasisZ (v u : ℂ) (θ_p : ℝ) (η : ℂ) (m : ℤ) :
    weakSolDsUniv v u θ_p η (testBasisZ m) =
      (Complex.I * (Real.pi : ℂ))⁻¹ *
        (if 1 ≤ m then Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2 + 1
         else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
        Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
        Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
        Complex.besselKUniv m
          (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) := by
  exact weakCotangentOfCoeffs_testBasisZ _ _ _ m

/-- Evaluation of `weakSolDsUniv` on `testBasisZ m` for `1 ≤ m` (Eq. (7.47)). -/
theorem weakSolDsUniv_testBasisZ_pos (v u : ℂ) (θ_p : ℝ) (η : ℂ) {m : ℤ} (hm : 1 ≤ m) :
    weakSolDsUniv v u θ_p η (testBasisZ m) =
      (Complex.I * (Real.pi : ℂ))⁻¹ *
        (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2 + 1) *
        Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
        Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
        Complex.besselKUniv m
          (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) := by
  simp [hm]

/-- Evaluation of `weakSolDsUniv` on `testBasisZ m` for `m ≤ 0` (Eq. (7.48)). -/
theorem weakSolDsUniv_testBasisZ_nonpos (v u : ℂ) (θ_p : ℝ) (η : ℂ) {m : ℤ}
    (hm : m ≤ 0) :
    weakSolDsUniv v u θ_p η (testBasisZ m) =
      (Complex.I * (Real.pi : ℂ))⁻¹ *
        (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
        Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
        Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
        Complex.besselKUniv m
          (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) := by
  have hnot : ¬ (1 : ℤ) ≤ m := by omega
  simp [hnot]

/-- Evaluation of `weakSolDsUniv` on `testBasisV` (Eq. (7.49)). -/
@[simp] theorem weakSolDsUniv_testBasisV (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    weakSolDsUniv v u θ_p η testBasisV =
      (Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
        Complex.besselKUniv 0
          (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) := by
  exact weakCotangentOfCoeffs_testBasisV _ _ _

/-- Evaluation of `weakSolDsUniv` on `testBasisU` (Eq. (7.50)). -/
@[simp] theorem weakSolDsUniv_testBasisU (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    weakSolDsUniv v u θ_p η testBasisU =
      (Complex.I * (Real.pi : ℂ))⁻¹ *
        (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) *
        Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
        Complex.besselKUniv 1
          (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) := by
  exact weakCotangentOfCoeffs_testBasisU _ _ _

/-! ### 4. Proposition 7.3: Weak Dubrovin equation & monodromy (§7.4, Eqs. (7.52)–(7.53)) -/

private lemma exp_besselArg (u : ℂ) (θ_p : ℝ) (η : ℂ) :
    Complex.exp (η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)) =
      -(2 * Complex.exp η * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) := by
  have hlog2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log zero_lt_two]; norm_num
  rw [show η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ) =
      η + (Real.pi : ℂ) * Complex.I + u + (-((θ_p : ℂ) * Complex.I)) + (Real.log 2 : ℂ) by ring]
  simp only [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg, hlog2]; ring

private lemma hasDerivAt_dsMode (v u : ℂ) (θ_p : ℝ) (m : ℤ) (η : ℂ) :
    let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
    let w : ℂ → ℂ := fun s ↦
      s + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)
    let g : ℤ → ℂ → ℂ := fun n s ↦
      (Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp s * v) * Complex.exp (s / 2) *
        Complex.besselKUniv n (w s)
    HasDerivAt (g m)
      (Complex.exp η * (v * g m η + 2 * Complex.exp u / p * g (m - 1) η) -
        ((m : ℂ) - 1 / 2) * g m η) η := by
  intro p w g
  have hd_e1 : HasDerivAt (fun s ↦ Complex.exp (Complex.exp s * v))
      (Complex.exp (Complex.exp η * v) * (Complex.exp η * v)) η := by
    simpa [mul_comm] using ((Complex.hasDerivAt_exp η).mul_const v).cexp
  have hd_e2 : HasDerivAt (fun s ↦ Complex.exp (s / 2)) (Complex.exp (η / 2) * (1 / 2)) η := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id η).div_const (2 : ℂ)).cexp
  have hd_w : HasDerivAt w 1 η := by
    rw [show w = fun s ↦ s + ((Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I +
      (Real.log 2 : ℂ)) from funext fun s ↦ by dsimp only [w]; ring]
    exact (hasDerivAt_id η).add_const _
  have hd_K : HasDerivAt (fun s ↦ Complex.besselKUniv m (w s))
      ((-Complex.exp (w η) * Complex.besselKUniv (m - 1) (w η) -
        (m : ℂ) * Complex.besselKUniv m (w η)) * 1) η :=
    (Complex.hasDerivAt_besselKUniv m (w η)).comp η hd_w
  have hd_pref : HasDerivAt
      (fun s ↦ (Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp s * v) *
        Complex.exp (s / 2))
      ((Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp η * v) * Complex.exp (η / 2) *
        (Complex.exp η * v + 1 / 2)) η := by
    convert (hd_e1.const_mul (Complex.I * (Real.pi : ℂ))⁻¹).fun_mul hd_e2 using 1; ring
  convert hd_pref.fun_mul hd_K using 1; dsimp only [g, w, p]; rw [exp_besselArg]; ring

/-- **Proposition 7.3 (Dubrovin equation)**: the weak resummed functionals `weakSolDsUniv v u θ_p`
satisfy the weak Dubrovin equation on the universal cover `ζ = e^η`. -/
theorem weakSolDsUniv_isWeakDubrovinSolUniv (v u : ℂ) (θ_p : ℝ) :
    IsWeakDubrovinSolUniv v u (weakSolDsUniv v u θ_p) := by
  intro η X; let p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I); have hp : p ≠ 0 :=
    Complex.exp_ne_zero _
  have hZ : ∀ m : ℤ, HasDerivAt (fun s ↦ weakSolDsUniv v u θ_p s (testBasisZ m))
      (weakSolDsUniv v u θ_p η
        (Complex.exp η • opUTest v u (testBasisZ m) - opVTest (testBasisZ m))) η := fun m ↦ by
    let C : ℂ := (if 1 ≤ m then Complex.exp u / p ^ 2 + 1 else Complex.exp u / p ^ 2) * p ^ m
    rw [show (fun s ↦ weakSolDsUniv v u θ_p s (testBasisZ m)) =
        fun s ↦ C * ((Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp s * v) *
          Complex.exp (s / 2) * Complex.besselKUniv m
            (s + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))) from
      funext fun s ↦ by simp only [weakSolDsUniv_testBasisZ, C, p]; ring]
    convert (hasDerivAt_dsMode v u θ_p m η).const_mul C using 1
    rw [map_sub, map_smul, opUTest_testBasisZ, opVTest_testBasisZ]
    have hpm : p ^ (m - 1) = p ^ m / p := by rw [zpow_sub₀ hp, zpow_one]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [↓reduceIte, le_rfl, map_add, map_smul,
        weakSolDsUniv_testBasisZ_pos _ _ _ _ le_rfl, show (1 : ℤ) - 1 = 0 by rfl,
        weakSolDsUniv_testBasisZ_nonpos _ _ _ _ le_rfl, weakSolDsUniv_testBasisV, zpow_one,
        zpow_zero, smul_eq_mul, Int.cast_one, C, p]
      field_simp [hp]; ring
    · by_cases hm : 1 ≤ m
      · simp only [hm1, ↓reduceIte, add_zero, map_add, map_smul,
          weakSolDsUniv_testBasisZ_pos _ _ _ _ hm,
          weakSolDsUniv_testBasisZ_pos _ _ _ _ (by omega : 1 ≤ m - 1), smul_eq_mul, C, p, hm]
        rw [hpm]; ring
      · simp only [hm1, ↓reduceIte, add_zero, map_add, map_smul,
          weakSolDsUniv_testBasisZ_nonpos _ _ _ _ (by omega : m ≤ 0),
          weakSolDsUniv_testBasisZ_nonpos _ _ _ _ (by omega : m - 1 ≤ 0), smul_eq_mul, C, p, hm]
        rw [hpm]; ring
  have hV : HasDerivAt (fun s ↦ weakSolDsUniv v u θ_p s testBasisV)
      (weakSolDsUniv v u θ_p η (Complex.exp η • opUTest v u testBasisV -
        opVTest testBasisV)) η := by
    rw [show (fun s ↦ weakSolDsUniv v u θ_p s testBasisV) = _ from
      funext fun s ↦ weakSolDsUniv_testBasisV v u θ_p s]
    convert hasDerivAt_dsMode v u θ_p 0 η using 1; dsimp only
    rw [map_sub, map_smul, opUTest_testBasisV, opVTest_testBasisV, map_add, map_smul, map_smul,
      map_smul, weakSolDsUniv_testBasisV, weakSolDsUniv_testBasisU,
      show (0 : ℤ) - 1 = -(1 : ℤ) by rfl, Complex.besselKUniv_neg_left]
    simp only [smul_eq_mul, Int.cast_zero]; ring
  have hU : HasDerivAt (fun s ↦ weakSolDsUniv v u θ_p s testBasisU)
      (weakSolDsUniv v u θ_p η (Complex.exp η • opUTest v u testBasisU -
        opVTest testBasisU)) η := by
    rw [show (fun s ↦ weakSolDsUniv v u θ_p s testBasisU) =
        fun s ↦ (Complex.exp u / p) * ((Complex.I * (Real.pi : ℂ))⁻¹ *
          Complex.exp (Complex.exp s * v) * Complex.exp (s / 2) * Complex.besselKUniv 1
            (s + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ))) from
      funext fun s ↦ by simp only [weakSolDsUniv_testBasisU, p]; ring]
    convert (hasDerivAt_dsMode v u θ_p 1 η).const_mul (Complex.exp u / p) using 1; dsimp only
    rw [map_sub, map_smul, opUTest_testBasisU, opVTest_testBasisU, map_add, map_smul, map_smul,
      map_smul, weakSolDsUniv_testBasisU, weakSolDsUniv_testBasisZ_nonpos _ _ _ _ le_rfl]
    simp only [smul_eq_mul, zpow_zero, mul_one, Int.cast_one, sub_self, p]; ring
  rw [show (fun s ↦ weakSolDsUniv v u θ_p s X) =
      fun s ↦ (∑ m ∈ X.1.coeff.support, X.1.coeff m * weakSolDsUniv v u θ_p s (testBasisZ m)) +
        X.2.1 * weakSolDsUniv v u θ_p s testBasisV +
        X.2.2 * weakSolDsUniv v u θ_p s testBasisU from funext fun s ↦ by
    conv_lhs => rw [testTangent_eq_sum X]; simp only [map_add, map_sum, map_smul, smul_eq_mul]]
  convert ((HasDerivAt.fun_sum fun m _ ↦ (hZ m).const_mul (X.1.coeff m)).add
    (hV.const_mul X.2.1)).add (hU.const_mul X.2.2) using 1
  conv_lhs => rw [testTangent_eq_sum X]
  simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]
  rw [mul_add, mul_add, show Complex.exp η * (∑ m ∈ X.1.coeff.support, X.1.coeff m *
      weakSolDsUniv v u θ_p η (opUTest v u (testBasisZ m))) =
      ∑ m ∈ X.1.coeff.support, X.1.coeff m * (Complex.exp η *
        weakSolDsUniv v u θ_p η (opUTest v u (testBasisZ m))) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma exp_sub_pi_mul_I (θ_p : ℝ) :
    Complex.exp (((θ_p - Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((θ_p : ℂ) * Complex.I) := by
  rw [show ((θ_p - Real.pi : ℝ) : ℂ) * Complex.I =
      (θ_p : ℂ) * Complex.I + (-((Real.pi : ℂ) * Complex.I)) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

private lemma besselKUniv_monodromy_add_two_pi (n : ℤ) (w : ℂ) :
    -Complex.besselKUniv n (w + 2 * (Real.pi : ℂ) * Complex.I) =
      Complex.besselKUniv n w -
        2 * (-1 : ℂ) ^ n * Complex.besselKUniv n (w + (Real.pi : ℂ) * Complex.I) := by
  have h := Complex.besselKUniv_add_int_mul_pi_I_two_term n 2 w
  rw [show (-1 : ℂ) ^ (n * (2 - 1 : ℤ)) = (-1 : ℂ) ^ n by rw [show (2 - 1 : ℤ) = 1 by rfl, mul_one],
    show (-1 : ℂ) ^ (n * 2) = 1 by rw [mul_comm, zpow_mul]; norm_num] at h
  push_cast at h; linear_combination -h

private lemma besselKUniv_monodromy_sub_two_pi (n : ℤ) (w : ℂ) :
    -((-1 : ℂ) ^ n * Complex.besselKUniv n (w - (Real.pi : ℂ) * Complex.I)) =
      (-1 : ℂ) ^ n * Complex.besselKUniv n (w + (Real.pi : ℂ) * Complex.I) -
        2 * Complex.besselKUniv n w := by
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have hsum : Complex.besselKUniv n (w - (Real.pi : ℂ) * Complex.I) +
      Complex.besselKUniv n (w + (Real.pi : ℂ) * Complex.I) =
      2 * (-1 : ℂ) ^ n * Complex.besselKUniv n w := by
    rw [Complex.besselKUniv_sub_pi_I, Complex.besselKUniv_add_pi_I]; ring
  linear_combination -((-1 : ℂ) ^ n) * hsum - (2 * Complex.besselKUniv n w) * hsq

/-- **Proposition 7.3 (monodromy Eq. (7.52))**:
`ds_p(e^{η + 2πi}) = ds_p(e^η) - 2 ds_{-p}(e^η)`. -/
theorem weakSolDsUniv_monodromy_add (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    weakSolDsUniv v u θ_p (η + 2 * (Real.pi : ℂ) * Complex.I) =
      weakSolDsUniv v u θ_p η - (2 : ℂ) • weakSolDsUniv v u (θ_p - Real.pi) η := by
  let w : ℂ := η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)
  have he_add : Complex.exp (η + 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp η := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have he_half : Complex.exp ((η + 2 * (Real.pi : ℂ) * Complex.I) / 2) = -Complex.exp (η / 2) := by
    rw [show (η + 2 * (Real.pi : ℂ) * Complex.I) / 2 = η / 2 + (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hw_add : (η + 2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I + u -
      (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ) = w + 2 * (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]; ring
  have hw_sub : η + (Real.pi : ℂ) * Complex.I + u - ((θ_p - Real.pi : ℝ) : ℂ) * Complex.I +
      (Real.log 2 : ℂ) = w + (Real.pi : ℂ) * Complex.I := by dsimp only [w]; push_cast; ring
  refine weakCotangent_ext (fun m ↦ ?_) ?_ ?_
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, weakSolDsUniv_testBasisZ,
      he_add, he_half, hw_add, hw_sub, exp_sub_pi_mul_I, neg_sq]
    rw [show (-Complex.exp ((θ_p : ℂ) * Complex.I)) ^ m =
      (-1 : ℂ) ^ m * Complex.exp ((θ_p : ℂ) * Complex.I) ^ m by rw [neg_eq_neg_one_mul, mul_zpow]]
    linear_combination ((Complex.I * (Real.pi : ℂ))⁻¹ *
      (if 1 ≤ m then Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2 + 1
       else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
      Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
      Complex.exp (Complex.exp η * v) * Complex.exp (η / 2)) * besselKUniv_monodromy_add_two_pi m w
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, weakSolDsUniv_testBasisV,
      he_add, he_half, hw_add, hw_sub]
    have h0 := besselKUniv_monodromy_add_two_pi 0 w; rw [zpow_zero, mul_one] at h0
    linear_combination
      ((Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp η * v) * Complex.exp (η / 2)) * h0
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, weakSolDsUniv_testBasisU,
      he_add, he_half, hw_add, hw_sub, exp_sub_pi_mul_I, div_neg]
    have h1 := besselKUniv_monodromy_add_two_pi 1 w; rw [zpow_one] at h1
    linear_combination ((Complex.I * (Real.pi : ℂ))⁻¹ *
      (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) *
      Complex.exp (Complex.exp η * v) * Complex.exp (η / 2)) * h1

/-- **Proposition 7.3 (monodromy Eq. (7.53))**:
`ds_{-p}(e^{η - 2πi}) = ds_{-p}(e^η) - 2 ds_p(e^η)`. -/
theorem weakSolDsUniv_monodromy_sub (v u : ℂ) (θ_p : ℝ) (η : ℂ) :
    weakSolDsUniv v u (θ_p - Real.pi) (η - 2 * (Real.pi : ℂ) * Complex.I) =
      weakSolDsUniv v u (θ_p - Real.pi) η - (2 : ℂ) • weakSolDsUniv v u θ_p η := by
  let w : ℂ := η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)
  have he_sub : Complex.exp (η - 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp η := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
      mul_one]
  have he_half : Complex.exp ((η - 2 * (Real.pi : ℂ) * Complex.I) / 2) = -Complex.exp (η / 2) := by
    rw [show (η - 2 * (Real.pi : ℂ) * Complex.I) / 2 = η / 2 + -((Real.pi : ℂ) * Complex.I) by
        ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have hw_minus : (η - 2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I + u -
      ((θ_p - Real.pi : ℝ) : ℂ) * Complex.I + (Real.log 2 : ℂ) = w - (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]; push_cast; ring
  have hw_plus : η + (Real.pi : ℂ) * Complex.I + u - ((θ_p - Real.pi : ℝ) : ℂ) * Complex.I +
      (Real.log 2 : ℂ) = w + (Real.pi : ℂ) * Complex.I := by dsimp only [w]; push_cast; ring
  refine weakCotangent_ext (fun m ↦ ?_) ?_ ?_
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, weakSolDsUniv_testBasisZ,
      he_sub, he_half, hw_minus, hw_plus, exp_sub_pi_mul_I, neg_sq]
    rw [show (-Complex.exp ((θ_p : ℂ) * Complex.I)) ^ m =
      (-1 : ℂ) ^ m * Complex.exp ((θ_p : ℂ) * Complex.I) ^ m by rw [neg_eq_neg_one_mul, mul_zpow]]
    linear_combination ((Complex.I * (Real.pi : ℂ))⁻¹ *
      (if 1 ≤ m then Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2 + 1
       else Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) ^ 2) *
      Complex.exp ((θ_p : ℂ) * Complex.I) ^ m *
      Complex.exp (Complex.exp η * v) * Complex.exp (η / 2)) * besselKUniv_monodromy_sub_two_pi m w
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, weakSolDsUniv_testBasisV,
      he_sub, he_half, hw_minus, hw_plus]
    have h0 := besselKUniv_monodromy_sub_two_pi 0 w; rw [zpow_zero, one_mul, one_mul] at h0
    linear_combination
      ((Complex.I * (Real.pi : ℂ))⁻¹ * Complex.exp (Complex.exp η * v) * Complex.exp (η / 2)) * h0
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, weakSolDsUniv_testBasisU,
      he_sub, he_half, hw_minus, hw_plus, exp_sub_pi_mul_I, div_neg]
    have h1 := besselKUniv_monodromy_sub_two_pi 1 w; rw [zpow_one] at h1
    linear_combination ((Complex.I * (Real.pi : ℂ))⁻¹ *
      (Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) *
      Complex.exp (Complex.exp η * v) * Complex.exp (η / 2)) * h1

end Papers.arxiv_2203_13142

end
