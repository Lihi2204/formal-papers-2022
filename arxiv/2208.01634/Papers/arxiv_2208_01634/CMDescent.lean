module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Abhishek, E. George Dharma Prakash
   Raj, "Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for
   Cryptography", arXiv:2208.01634, https://arxiv.org/abs/2208.01634, DOI:
   https://doi.org/10.2478/cait-2021-0045. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Modular
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_01634.ComplexCM
import Papers.arxiv_2208_01634.Defs
import Papers.arxiv_2208_01634.EndomorphismRational
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Algebraicity of CM `j`-Invariants and Descent to Number Fields

Proves that any complex elliptic curve `E / ℂ` admitting an endomorphism `φ` with
`φ² - t φ + p = 0` (`t² < 4p`) has `j`-invariant algebraic over `ℚ`, and descends `(E, φ)` to a
number field `M ⊂ ℚ̄`.

These results form Steps 2–3 of the unconditional proof of Theorem 2 (Atkin–Morain / Deuring) in
`Papers/arxiv_2208_01634/AtkinMorain.lean`.
-/

public section

namespace Papers.arxiv_2208_01634

open Complex Filter PeriodPair Polynomial Topology WeierstrassCurve TauCeti
open scoped ModularGroup WithZero

/-! ### Section 1: Analytic Complex Multiplication Representation of Endomorphisms -/

section AnalyticCM

private lemma j_congr {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  subst h; rfl

private lemma quad_conj_variableChange {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] {C : VariableChange F}
    (hC : C • W₁.toAffine = W₂.toAffine) (hCinv : C⁻¹ • W₂.toAffine = W₁.toAffine)
    {p : ℕ} {t : ℤ} (ψ : Isogeny W₂.toAffine W₂.toAffine)
    (hψ : (Isogeny.Hom.ofIsogeny ψ) ^ 2 - t • Isogeny.Hom.ofIsogeny ψ + (p : ℤ) • 1 = 0) :
    let e := Isogeny.variableChangeIsogeny C hC
    let einv := Isogeny.variableChangeIsogeny C⁻¹ hCinv
    let ψ' := einv.comp (ψ.comp e)
    (Isogeny.Hom.ofIsogeny ψ') ^ 2 - t • Isogeny.Hom.ofIsogeny ψ' + (p : ℤ) • 1 = 0 := by
  intro e einv ψ'
  let α : Isogeny.Hom W₂.toAffine W₁.toAffine := Isogeny.Hom.ofIsogeny einv
  let β : Isogeny.Hom W₁.toAffine W₂.toAffine := Isogeny.Hom.ofIsogeny e
  have hαβ : α.comp β = 1 := by
    dsimp only [α, β, e, einv]
    rw [Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.variableChangeIsogeny_comp]
    have hmul : C⁻¹ * C = 1 := inv_mul_cancel C
    rw [show Isogeny.variableChangeIsogeny (C⁻¹ * C) (by rw [mul_smul, hC, hCinv]) =
        Isogeny.id W₁.toAffine by
      rw [← Isogeny.variableChangeIsogeny_one (one_smul _ W₁.toAffine)]
      exact (Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr hmul,
      ← Isogeny.Hom.id_def, ← Isogeny.Hom.one_def]
  have hβα : β.comp α = 1 := by
    dsimp only [α, β, e, einv]
    rw [Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.variableChangeIsogeny_comp]
    have hmul : C * C⁻¹ = 1 := mul_inv_cancel C
    rw [show Isogeny.variableChangeIsogeny (C * C⁻¹) (by rw [mul_smul, hCinv, hC]) =
        Isogeny.id W₂.toAffine by
      rw [← Isogeny.variableChangeIsogeny_one (one_smul _ W₂.toAffine)]
      exact (Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr hmul,
      ← Isogeny.Hom.id_def, ← Isogeny.Hom.one_def]
  have hconj : Isogeny.Hom.ofIsogeny ψ' = (α.comp (Isogeny.Hom.ofIsogeny ψ)).comp β := by
    dsimp only [α, β, ψ']
    rw [Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      Isogeny.comp_assoc]
  have hsq : (Isogeny.Hom.ofIsogeny ψ') ^ 2 =
      (α.comp ((Isogeny.Hom.ofIsogeny ψ) ^ 2)).comp β := by
    rw [sq, sq, Isogeny.Hom.mul_def, Isogeny.Hom.mul_def, hconj]
    simp only [Isogeny.Hom.comp_assoc]
    rw [← Isogeny.Hom.comp_assoc β α, hβα, Isogeny.Hom.one_def, Isogeny.Hom.id_comp]
  have hall : (α.comp ((Isogeny.Hom.ofIsogeny ψ) ^ 2 - t • Isogeny.Hom.ofIsogeny ψ +
      (p : ℤ) • 1)).comp β =
      (Isogeny.Hom.ofIsogeny ψ') ^ 2 - t • Isogeny.Hom.ofIsogeny ψ' + (p : ℤ) • 1 := by
    rw [Isogeny.Hom.comp_add, Isogeny.Hom.comp_sub, Isogeny.Hom.add_comp, Isogeny.Hom.sub_comp,
      Isogeny.Hom.comp_zsmul, Isogeny.Hom.zsmul_comp,
      Isogeny.Hom.comp_zsmul, Isogeny.Hom.zsmul_comp,
      ← hsq, ← hconj, Isogeny.Hom.one_def, Isogeny.Hom.comp_id, hαβ]
  rw [← hall, hψ, Isogeny.Hom.comp_zero, Isogeny.Hom.zero_comp]

/-- Pole factorization of `A(℘[L] z)` at `z = 0` for any complex polynomial `A`. -/
private lemma exists_analyticAt_poly_weierstrassP (L : PeriodPair) (A : ℂ[X]) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = A.leadingCoeff ∧
      ∀ z : ℂ, z ≠ 0 → z ∉ L.lattice →
        A.eval (℘[L] z) = z⁻¹ ^ (2 * A.natDegree) * H z := by
  let u : ℂ → ℂ := fun z => 1 + z ^ 2 * L.weierstrassPExcept 0 z
  have hu_an : AnalyticAt ℂ u 0 := by
    have h1 := L.analyticAt_weierstrassPExcept 0
    fun_prop
  have hu0 : u 0 = 1 := by simp [u]
  let d := A.natDegree
  let H : ℂ → ℂ := fun z =>
    ∑ i ∈ Finset.range (d + 1), A.coeff i * z ^ (2 * (d - i)) * u z ^ i
  refine ⟨H, ?_, ?_, ?_⟩
  · refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact ((analyticAt_const.mul (analyticAt_id.pow _)).mul (hu_an.pow _))
  · dsimp only [H]
    rw [Finset.sum_range_succ]
    have hsum0 : ∑ x ∈ Finset.range d, A.coeff x * (0 : ℂ) ^ (2 * (d - x)) * u 0 ^ x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxlt : x < d := Finset.mem_range.mp hx
      have hne : 2 * (d - x) ≠ 0 := by omega
      simp [zero_pow hne]
    rw [hsum0, zero_add, Nat.sub_self, mul_zero, pow_zero, mul_one, hu0, one_pow, mul_one]
    exact Polynomial.coeff_natDegree
  · intro z hz0 _
    have h℘ : ℘[L] z = z⁻¹ ^ 2 * u z := by
      have h1 : L.weierstrassPExcept 0 z + 1 / z ^ 2 = ℘[L] z := by
        simpa using L.weierstrassPExcept_add ⟨0, zero_mem _⟩ z
      dsimp only [u]
      rw [← h1]
      field_simp
      ring
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [h℘, mul_pow]
    have hpow : z⁻¹ ^ (2 * d) * z ^ (2 * (d - i)) = (z⁻¹ ^ 2) ^ i := by
      have hsub : 2 * d = 2 * i + 2 * (d - i) := by omega
      rw [← pow_mul, hsub, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one]
    calc A.coeff i * ((z⁻¹ ^ 2) ^ i * u z ^ i)
        = A.coeff i * ((z⁻¹ ^ (2 * d) * z ^ (2 * (d - i))) * u z ^ i) := by rw [hpow]
      _ = z⁻¹ ^ (2 * d) * (A.coeff i * z ^ (2 * (d - i)) * u z ^ i) := by ring

/-- Every endomorphism `φ` of the lattice elliptic curve `E_τ` satisfying `φ² - t φ + p = 0`
(`t² < 4p`) acts on `ℂ / (ℤ τ + ℤ)` as multiplication by a complex number `c` with
`c² - t c + p = 0` and `c · Λ ⊆ Λ`. -/
private lemma exists_complex_mul_of_cm_end (τ : UpperHalfPlane) {p : ℕ} {t : ℤ}
    (φ : Isogeny τ.periodPair.weierstrassCurve.toAffine τ.periodPair.weierstrassCurve.toAffine)
    (hφ : (Isogeny.Hom.ofIsogeny φ) ^ 2 - t • Isogeny.Hom.ofIsogeny φ + (p : ℤ) • 1 = 0) :
    ∃ c : ℂ, c ^ 2 - (t : ℂ) * c + (p : ℂ) = 0 ∧
      ∀ w ∈ τ.periodPair.lattice, c * w ∈ τ.periodPair.lattice := by
  classical
  let L : PeriodPair := τ.periodPair
  let E : WeierstrassCurve ℂ := L.weierstrassCurve
  have hshort : E.IsShortNF := L.isShortNF_weierstrassCurve
  obtain ⟨P, Q, R, U, hQ, hU, hXeq, hYeq⟩ :=
    exists_ratFunc_pullback_shortNF (F := ℂ) two_ne_zero E hshort φ
  have hP : P ≠ 0 := by
    intro hP0
    rw [hP0, map_zero, zero_div] at hXeq
    have h0 : E.toAffine.genericX = 0 := φ.fieldPullback.injective (hXeq.trans (map_zero _).symm)
    have hinf := E.toAffine.infinityPlace_genericX
    rw [h0, map_zero] at hinf
    exact WithZero.exp_ne_zero hinf.symm
  have hR : R ≠ 0 := by
    intro hR0
    rw [hR0, map_zero, zero_div, zero_mul] at hYeq
    have h0 : E.toAffine.genericY = 0 := φ.fieldPullback.injective (hYeq.trans (map_zero _).symm)
    exact E.toAffine.genericY_ne_zero h0
  have hvX : E.toAffine.infinityPlace (φ.fieldPullback E.toAffine.genericX) =
      WithZero.exp (2 * ((P.natDegree : ℤ) - (Q.natDegree : ℤ))) := by
    rw [hXeq, map_div₀, Affine.infinityPlace_algebraMap_polynomial E.toAffine hP,
      Affine.infinityPlace_algebraMap_polynomial E.toAffine hQ, ← WithZero.exp_sub]
    congr 1; ring
  have hvY : E.toAffine.infinityPlace (φ.fieldPullback E.toAffine.genericY) =
      WithZero.exp (2 * ((R.natDegree : ℤ) - (U.natDegree : ℤ)) + 3) := by
    rw [hYeq, map_mul, map_div₀, Affine.infinityPlace_algebraMap_polynomial E.toAffine hR,
      Affine.infinityPlace_algebraMap_polynomial E.toAffine hU, Affine.infinityPlace_genericY,
      ← WithZero.exp_sub, ← WithZero.exp_add]
    congr 1; ring
  have hlt_deg : Q.natDegree < P.natDegree := by
    have h1 : (1 : ℤᵐ⁰) < E.toAffine.infinityPlace (φ.fieldPullback E.toAffine.genericX) := by
      have hgx : (1 : ℤᵐ⁰) < E.toAffine.infinityPlace E.toAffine.genericX := by
        rw [Affine.infinityPlace_genericX, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        norm_num
      have heqv := φ.isEquiv_comap_infinityPlace
      have hnotle : ¬ E.toAffine.infinityPlace E.toAffine.genericX ≤ 1 := not_le.mpr hgx
      rw [← Valuation.isEquiv_iff_val_le_one.mp heqv, Valuation.comap_apply] at hnotle
      exact not_le.mp hnotle
    rw [hvX, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
    omega
  let d : ℕ := P.natDegree - Q.natDegree
  have hd_pos : 1 ≤ d := by omega
  have hdeg_rel : 2 * ((R.natDegree : ℤ) - (U.natDegree : ℤ)) + 3 = 3 * (d : ℤ) := by
    have heq :=
      (Affine.equation_baseChange_iff ..).mp (Affine.equation_genericX_genericY E.toAffine)
    have ha1 : E.toAffine.a₁ = 0 := hshort.a₁
    have ha2 : E.toAffine.a₂ = 0 := hshort.a₂
    have ha3 : E.toAffine.a₃ = 0 := hshort.a₃
    rw [ha1, ha2, ha3] at heq
    simp only [map_zero, zero_mul, add_zero] at heq
    have hpb := congrArg φ.fieldPullback heq
    simp only [map_add, map_mul, map_pow] at hpb
    rw [φ.fieldPullback.commutes, φ.fieldPullback.commutes] at hpb
    have hval_lhs : E.toAffine.infinityPlace (φ.fieldPullback E.toAffine.genericY ^ 2) =
        WithZero.exp (2 * (2 * ((R.natDegree : ℤ) - (U.natDegree : ℤ)) + 3)) := by
      rw [map_pow, hvY, ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    have hval_x3 : E.toAffine.infinityPlace (φ.fieldPullback E.toAffine.genericX ^ 3) =
        WithZero.exp (6 * (d : ℤ)) := by
      rw [map_pow, hvX, ← WithZero.exp_nsmul, nsmul_eq_mul]
      congr 1; omega
    have hval_a4 : E.toAffine.infinityPlace
        (algebraMap ℂ _ E.toAffine.a₄ * φ.fieldPullback E.toAffine.genericX) <
        WithZero.exp (6 * (d : ℤ)) := by
      rw [map_mul, hvX]
      refine (mul_le_of_le_one_left'
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans_lt ?_
      rw [WithZero.exp_lt_exp]; omega
    have hval_a6 : E.toAffine.infinityPlace (algebraMap ℂ _ E.toAffine.a₆) <
        WithZero.exp (6 * (d : ℤ)) := by
      refine (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hval_rhs : E.toAffine.infinityPlace
        (φ.fieldPullback E.toAffine.genericX ^ 3 +
          algebraMap ℂ _ E.toAffine.a₄ * φ.fieldPullback E.toAffine.genericX +
          algebraMap ℂ _ E.toAffine.a₆) = WithZero.exp (6 * (d : ℤ)) := by
      have h12 : E.toAffine.infinityPlace
          (φ.fieldPullback E.toAffine.genericX ^ 3 +
            algebraMap ℂ _ E.toAffine.a₄ * φ.fieldPullback E.toAffine.genericX) =
          WithZero.exp (6 * (d : ℤ)) := by
        rw [Valuation.map_add_eq_of_lt_left _ (hval_x3 ▸ hval_a4), hval_x3]
      rw [Valuation.map_add_eq_of_lt_left _ (h12 ▸ hval_a6), h12]
    have hv_eq := congrArg E.toAffine.infinityPlace hpb
    rw [hval_lhs, hval_rhs, WithZero.exp_inj] at hv_eq
    omega
  obtain ⟨HP, hHP_an, hHP0, hHP_eq⟩ := exists_analyticAt_poly_weierstrassP L P
  obtain ⟨HQ, hHQ_an, hHQ0, hHQ_eq⟩ := exists_analyticAt_poly_weierstrassP L Q
  obtain ⟨HR, hHR_an, hHR0, hHR_eq⟩ := exists_analyticAt_poly_weierstrassP L R
  obtain ⟨HU, hHU_an, hHU0, hHU_eq⟩ := exists_analyticAt_poly_weierstrassP L U
  let v : ℂ → ℂ := fun z => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2
  have hv_an : AnalyticAt ℂ v 0 := by
    have := L.analyticAt_derivWeierstrassPExcept 0
    fun_prop
  have hv0 : v 0 = -2 := by simp [v]
  have hv_eq : ∀ z : ℂ, z ≠ 0 → ℘'[L] z = z⁻¹ ^ 3 * v z := by
    intro z hz0
    have h1 : L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 = ℘'[L] z := by
      simpa using L.derivWeierstrassPExcept_sub ⟨0, zero_mem _⟩ z
    dsimp only [v]
    rw [← h1]
    field_simp
  have hHP0_ne : HP 0 ≠ 0 := hHP0 ▸ Polynomial.leadingCoeff_ne_zero.mpr hP
  have hHQ0_ne : HQ 0 ≠ 0 := hHQ0 ▸ Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hHR0_ne : HR 0 ≠ 0 := hHR0 ▸ Polynomial.leadingCoeff_ne_zero.mpr hR
  have hHU0_ne : HU 0 ≠ 0 := hHU0 ▸ Polynomial.leadingCoeff_ne_zero.mpr hU
  have hv0_ne : v 0 ≠ 0 := by rw [hv0]; norm_num
  let F : ℂ → ℂ := fun z => z ^ d * ((HP z * HU z) / (HQ z * HR z * v z))
  let K : ℂ → ℂ := fun z => z ^ (3 * d) * (HU z / (HR z * v z))
  have hF_an : AnalyticAt ℂ F 0 :=
    (analyticAt_id.pow d).mul
      ((hHP_an.mul hHU_an).div ((hHQ_an.mul hHR_an).mul hv_an)
        (mul_ne_zero (mul_ne_zero hHQ0_ne hHR0_ne) hv0_ne))
  have hK_an : AnalyticAt ℂ K 0 :=
    (analyticAt_id.pow (3 * d)).mul
      (hHU_an.div (hHR_an.mul hv_an) (mul_ne_zero hHR0_ne hv0_ne))
  have hF0 : F 0 = 0 := by simp [F, zero_pow (by omega : d ≠ 0)]
  have hK0 : K 0 = 0 := by simp [K, zero_pow (by omega : 3 * d ≠ 0)]
  -- Local inverse of `f(w) = ℘[L] w / ℘'[L] w` near `0`.
  let f : ℂ → ℂ := fun w => ℘[L] w / ℘'[L] w
  have hf_strict : HasStrictDerivAt f (-1 / 2) 0 := by
    have h1 :=
      (L.analyticAt_weierstrassP_div_derivWeierstrassP (.inr (zero_mem _))).hasStrictDerivAt
    rwa [(L.hasDerivAt_weierstrassP_div_derivWeierstrassP (zero_mem _)).deriv] at h1
  have hf0 : f 0 = 0 := by simp [f, L.weierstrassP_coe ⟨0, zero_mem _⟩]
  have hf'_ne : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  let finv : ℂ → ℂ := hf_strict.localInverse f (-1 / 2) 0 hf'_ne
  have hfinv_strict : HasStrictDerivAt finv (-1 / 2)⁻¹ 0 := by
    simpa [hf0] using hf_strict.to_localInverse hf'_ne
  have hfinv0 : finv 0 = 0 := by
    simpa [finv, hf0] using (hf_strict.eventually_left_inverse hf'_ne).self_of_nhds
  obtain ⟨r₁, hr₁, hleft⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hf_strict.eventually_left_inverse hf'_ne)
  obtain ⟨r₂, hr₂, hdisc⟩ := Metric.eventually_nhds_iff_ball.mp
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  let r : ℝ := min r₁ (r₂ / 3)
  have hr : 0 < r := lt_min hr₁ (by positivity)
  have hleft_r : ∀ w ∈ Metric.ball (0 : ℂ) r, finv (f w) = w :=
    fun w hw => hleft w (Metric.ball_subset_ball (min_le_left _ _) hw)
  have hdisc_3r : ∀ w ∈ Metric.ball (0 : ℂ) (3 * r), w ∈ L.lattice → w = 0 := by
    intro w hw hwl
    by_contra hw0
    have hlt : 3 * r ≤ r₂ := by
      have : r ≤ r₂ / 3 := min_le_right _ _
      linarith
    exact hdisc w (Metric.ball_subset_ball hlt hw) ⟨hwl, hw0⟩
  -- Compact fundamental parallelogram `S = [-1/2, 1/2] τ + [-1/2, 1/2]` meeting `L` only at `0`.
  let S : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)) ''
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hS_lat : ∀ w ∈ S, w ∈ L.lattice → w = 0 := by
    rintro w ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩ hwl
    obtain ⟨⟨m, n⟩, hmn⟩ := L.latticeEquivProd.symm.surjective ⟨_, hwl⟩
    have hval : (m : ℂ) * (τ : ℂ) + (n : ℂ) = (a : ℂ) * (τ : ℂ) + (b : ℂ) := by
      simpa [L, PeriodPair.latticeEquiv_symm_apply] using congrArg Subtype.val hmn
    have him := congrArg Complex.im hval
    simp only [add_im, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      at him
    have ham : (m : ℝ) = a := mul_right_cancel₀ τ.im_pos.ne' him
    have hm0 : m = 0 := by
      have hm1 : (-1 / 2 : ℝ) ≤ (m : ℝ) := ham.symm ▸ ha1
      have hm2 : (m : ℝ) ≤ 1 / 2 := ham.symm ▸ ha2
      have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
      have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < (1 : ℝ))
      omega
    have ha0 : a = 0 := by rw [← ham, hm0, Int.cast_zero]
    have hre := congrArg Complex.re hval
    rw [hm0, ha0] at hre
    simp only [Int.cast_zero, ofReal_zero, zero_mul, zero_add, intCast_re, ofReal_re] at hre
    have hn0 : n = 0 := by
      have hn1 : (-1 / 2 : ℝ) ≤ (n : ℝ) := hre.symm ▸ hb1
      have hn2 : (n : ℝ) ≤ 1 / 2 := hre.symm ▸ hb2
      have h1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
      have h2 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < (1 : ℝ))
      omega
    have hb0 : b = 0 := by rw [← hre, hn0, Int.cast_zero]
    simp [ha0, hb0]
  have hS_rep : ∀ w : ℂ, ∃ w' ∈ S, w - w' ∈ L.lattice := by
    intro w
    let α : ℝ := w.im / τ.im
    let β : ℝ := w.re - α * τ.re
    let m : ℤ := round α
    let n : ℤ := round β
    let w' : ℂ := ((α - m : ℝ) : ℂ) * (τ : ℂ) + ((β - n : ℝ) : ℂ)
    have hm : |α - m| ≤ 1 / 2 := abs_sub_round α
    have hn : |β - n| ≤ 1 / 2 := abs_sub_round β
    refine ⟨w', ⟨(α - m, β - n),
      ⟨⟨by linarith [(abs_le.mp hm).1], (abs_le.mp hm).2⟩,
       ⟨by linarith [(abs_le.mp hn).1], (abs_le.mp hn).2⟩⟩, rfl⟩, ?_⟩
    have hw_eq : w = (α : ℂ) * (τ : ℂ) + (β : ℂ) := by
      apply Complex.ext
      · simp [β]
      · simp [α, div_mul_cancel₀ _ τ.im_pos.ne']
    have hsub : w - w' = (m : ℂ) * (τ : ℂ) + (n : ℂ) := by
      rw [hw_eq]; dsimp only [w']; push_cast; ring
    rw [hsub]
    simpa [L, PeriodPair.latticeEquiv_symm_apply] using (L.latticeEquivProd.symm (m, n)).2
  have hS_diff_compact : IsCompact (S \ Metric.ball (0 : ℂ) r) :=
    hS_compact.diff Metric.isOpen_ball
  have h℘'_cont : ContinuousOn ℘'[L] (S \ Metric.ball (0 : ℂ) r) := by
    intro w hw
    have hwl : w ∉ L.lattice := by
      intro hmem
      have hw0 := hS_lat w hw.1 hmem
      exact hw.2 (by rw [hw0]; exact Metric.mem_ball_self hr)
    exact (L.analyticOnNhd_derivWeierstrassP w hwl).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hS_diff_compact.exists_bound_of_continuousOn h℘'_cont
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ w ∈ S \ Metric.ball (0 : ℂ) r, ‖℘'[L] w‖ ≤ M :=
    fun w hw => (hM₀ w hw).trans (le_max_left _ _)
  -- Local analytic lift `g = finv ∘ F` near `0`.
  let g : ℂ → ℂ := fun z => finv (F z)
  have hg_diff : DifferentiableAt ℂ g 0 := by
    have h1 : DifferentiableAt ℂ finv (F 0) := by
      rw [hF0]
      exact hfinv_strict.hasDerivAt.differentiableAt
    exact DifferentiableAt.comp (g := finv) (f := F) 0 h1 hF_an.differentiableAt
  have hg0 : g 0 = 0 := by simp [g, hF0, hfinv0]
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ),
      g z ∈ Metric.ball (0 : ℂ) r ∧
      ‖K z‖ < M⁻¹ ∧
      HQ z ≠ 0 ∧ HU z ≠ 0 ∧ HR z ≠ 0 ∧ v z ≠ 0 ∧
      (z ≠ 0 → z ∉ L.lattice) := by
    refine (hg_diff.continuousAt.eventually (Metric.isOpen_ball.mem_nhds
      (by rw [hg0]; exact Metric.mem_ball_self hr))).and ?_
    refine (hK_an.continuousAt.norm.eventually (isOpen_gt' M⁻¹ |>.mem_nhds
      (by simp [hK0, inv_pos.mpr hM_pos]))).and ?_
    refine (hHQ_an.continuousAt.eventually_ne hHQ0_ne).and ?_
    refine (hHU_an.continuousAt.eventually_ne hHU0_ne).and ?_
    refine (hHR_an.continuousAt.eventually_ne hHR0_ne).and ?_
    refine (hv_an.continuousAt.eventually_ne hv0_ne).and ?_
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz hz0 hzl
    exact hz ⟨hzl, hz0⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hlift : ∀ z ∈ Metric.ball (0 : ℂ) δ,
      (Isogeny.Hom.ofIsogeny φ).pointMap (L.weierstrassPoint z) = L.weierstrassPoint (g z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hg0]
    obtain ⟨hgr, hKM, hHQz, hHUz, hHRz, hvz, hzl⟩ := hδ z hz
    have hz_notMem : z ∉ L.lattice := hzl hz0
    have hQz : Q.eval (℘[L] z) ≠ 0 := by
      rw [hHQ_eq z hz0 hz_notMem]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz0)) hHQz
    have hUz : U.eval (℘[L] z) ≠ 0 := by
      rw [hHU_eq z hz0 hz_notMem]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz0)) hHUz
    have hRz : R.eval (℘[L] z) ≠ 0 := by
      rw [hHR_eq z hz0 hz_notMem]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz0)) hHRz
    have h℘'z : ℘'[L] z ≠ 0 := by
      rw [hv_eq z hz0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz0)) hvz
    obtain ⟨himg, hpm⟩ := pointMap_some_of_ratFunc φ hXeq hYeq
      (L.nonsingular_weierstrassP hz_notMem) hQz hUz
    rw [L.weierstrassPoint_of_notMem hz_notMem, hpm]
    obtain ⟨w₀, hw₀⟩ := L.weierstrassPoint_surjective (.some _ _ himg)
    obtain ⟨w, hwS, hww₀⟩ := hS_rep w₀
    have hw_pt : L.weierstrassPoint w = .some
        (P.eval (℘[L] z) / Q.eval (℘[L] z))
        (R.eval (℘[L] z) / U.eval (℘[L] z) * (℘'[L] z / 2)) himg := by
      rw [← hw₀]
      have h1 : w₀ = w + (w₀ - w) := by ring
      conv_rhs => rw [h1, L.weierstrassPoint_add_coe _ ⟨_, hww₀⟩]
    have hw_notMem : w ∉ L.lattice := by
      intro hmem
      rw [L.weierstrassPoint_of_mem hmem] at hw_pt
      exact Affine.Point.some_ne_zero _ hw_pt.symm
    rw [L.weierstrassPoint_of_notMem hw_notMem, Affine.Point.some.injEq] at hw_pt
    have h℘w : ℘[L] w = P.eval (℘[L] z) / Q.eval (℘[L] z) := hw_pt.1
    have h℘'w : ℘'[L] w = R.eval (℘[L] z) / U.eval (℘[L] z) * ℘'[L] z := by
      linear_combination 2 * hw_pt.2
    have hKz : (℘'[L] w)⁻¹ = K z := by
      rw [h℘'w, hHR_eq z hz0 hz_notMem, hHU_eq z hz0 hz_notMem, hv_eq z hz0]
      dsimp only [K]
      have hpow_z : z ^ (2 * R.natDegree + 3) = z ^ (2 * U.natDegree + 3 * d) := by
        congr 1; omega
      have h1 : (z⁻¹ ^ (2 * R.natDegree) * HR z / (z⁻¹ ^ (2 * U.natDegree) * HU z) *
          (z⁻¹ ^ 3 * v z))⁻¹ =
          z ^ (2 * R.natDegree + 3) / z ^ (2 * U.natDegree) * (HU z / (HR z * v z)) := by
        rw [pow_add, inv_pow, inv_pow, inv_pow]
        field_simp
      rw [h1, hpow_z, pow_add]
      field_simp
    have hFz : f w = F z := by
      dsimp only [f, F]
      rw [h℘w, h℘'w, hHP_eq z hz0 hz_notMem, hHQ_eq z hz0 hz_notMem,
        hHR_eq z hz0 hz_notMem, hHU_eq z hz0 hz_notMem, hv_eq z hz0]
      have hpow_z : z ^ (2 * Q.natDegree + 2 * R.natDegree + 3) =
          z ^ (2 * P.natDegree + 2 * U.natDegree + d) := by
        congr 1; omega
      have h1 : (z⁻¹ ^ (2 * P.natDegree) * HP z / (z⁻¹ ^ (2 * Q.natDegree) * HQ z)) /
          (z⁻¹ ^ (2 * R.natDegree) * HR z / (z⁻¹ ^ (2 * U.natDegree) * HU z) *
            (z⁻¹ ^ 3 * v z)) =
          z ^ (2 * Q.natDegree + 2 * R.natDegree + 3) / z ^ (2 * P.natDegree + 2 * U.natDegree) *
            ((HP z * HU z) / (HQ z * HR z * v z)) := by
        rw [pow_add, pow_add, pow_add, inv_pow, inv_pow, inv_pow, inv_pow, inv_pow]
        field_simp
      rw [h1, hpow_z, pow_add]
      field_simp
    have hw_ball : w ∈ Metric.ball (0 : ℂ) r := by
      by_contra hnot
      have hle : ‖℘'[L] w‖ ≤ M := hM_bound w ⟨hwS, hnot⟩
      have h℘'w_ne : ℘'[L] w ≠ 0 := by
        rw [h℘'w]; exact mul_ne_zero (div_ne_zero hRz hUz) h℘'z
      have hgt : M < ‖℘'[L] w‖ := by
        have hpos : 0 < ‖℘'[L] w‖ := norm_pos_iff.mpr h℘'w_ne
        have hinv_lt : ‖℘'[L] w‖⁻¹ < M⁻¹ := by simpa [← hKz] using hKM
        exact (inv_lt_inv₀ hpos hM_pos).mp hinv_lt
      linarith
    have hgw : g z = w := by
      dsimp only [g]
      rw [← hFz, hleft_r w hw_ball]
    rw [hgw, L.weierstrassPoint_of_notMem hw_notMem]
    simp only [hw_pt.1, hw_pt.2]
  -- Local additivity of `g` on `Metric.ball 0 (δ / 2)`.
  have hg_add : ∀ z₁ ∈ Metric.ball (0 : ℂ) (δ / 2), ∀ z₂ ∈ Metric.ball (0 : ℂ) (δ / 2),
      g (z₁ + z₂) = g z₁ + g z₂ := by
    intro z₁ hz₁ z₂ hz₂
    have hz₁' : z₁ ∈ Metric.ball (0 : ℂ) δ :=
      Metric.ball_subset_ball (by linarith) hz₁
    have hz₂' : z₂ ∈ Metric.ball (0 : ℂ) δ :=
      Metric.ball_subset_ball (by linarith) hz₂
    have hz12 : z₁ + z₂ ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right] at hz₁ hz₂ ⊢
      calc ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
        _ < δ / 2 + δ / 2 := add_lt_add hz₁ hz₂
        _ = δ := add_halves δ
    have hpt_eq : L.weierstrassPoint (g (z₁ + z₂)) = L.weierstrassPoint (g z₁ + g z₂) := by
      rw [← hlift _ hz12, L.weierstrassPoint_add, Isogeny.Hom.pointMap_add,
        hlift _ hz₁', hlift _ hz₂', ← L.weierstrassPoint_add]
    have hmem_lat : g (z₁ + z₂) - (g z₁ + g z₂) ∈ L.lattice := by
      rw [← L.weierstrassPoint_eq_zero_iff, sub_eq_add_neg, L.weierstrassPoint_add,
        L.weierstrassPoint_neg, hpt_eq, add_neg_cancel]
    have hnorm_lt : g (z₁ + z₂) - (g z₁ + g z₂) ∈ Metric.ball (0 : ℂ) (3 * r) := by
      have h1 : ‖g (z₁ + z₂)‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using (hδ _ hz12).1
      have h2 : ‖g z₁‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using (hδ _ hz₁').1
      have h3 : ‖g z₂‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using (hδ _ hz₂').1
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖g (z₁ + z₂) - (g z₁ + g z₂)‖
          ≤ ‖g (z₁ + z₂)‖ + ‖g z₁ + g z₂‖ := norm_sub_le _ _
        _ ≤ ‖g (z₁ + z₂)‖ + (‖g z₁‖ + ‖g z₂‖) := by linarith [norm_add_le (g z₁) (g z₂)]
        _ < 3 * r := by linarith
    exact sub_eq_zero.mp (hdisc_3r _ hnorm_lt hmem_lat)
  -- `g(z) = c * z` on `Metric.ball 0 (δ / 2)` where `c = deriv g 0`.
  let c : ℂ := deriv g 0
  have hg_linear : ∀ z ∈ Metric.ball (0 : ℂ) (δ / 2), g z = c * z := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hg0]
    have hnsmul : ∀ (n : ℕ), 0 < n → g z = (n : ℂ) * g (z / (n : ℂ)) := by
      intro n hn
      have hstep : ∀ k : ℕ, k ≤ n → g ((k : ℂ) * (z / (n : ℂ))) = (k : ℂ) * g (z / (n : ℂ)) := by
        intro k hk
        induction k with
        | zero => simp [hg0]
        | succ m ih =>
          have hball_m : (m : ℂ) * (z / (n : ℂ)) ∈ Metric.ball (0 : ℂ) (δ / 2) := by
            rw [Metric.mem_ball, dist_zero_right] at hz ⊢
            rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
            have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hk)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hfrac : (m : ℝ) * (‖z‖ / (n : ℝ)) ≤ ‖z‖ := by
              rw [mul_div_assoc', div_le_iff₀ hn_pos]
              nlinarith [norm_nonneg z]
            linarith
          have hball_1 : z / (n : ℂ) ∈ Metric.ball (0 : ℂ) (δ / 2) := by
            rw [Metric.mem_ball, dist_zero_right] at hz ⊢
            rw [norm_div, Complex.norm_natCast]
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hle : ‖z‖ / (n : ℝ) ≤ ‖z‖ := div_le_self (norm_nonneg z) hn1
            linarith
          have hsplit : ((m + 1 : ℕ) : ℂ) * (z / (n : ℂ)) =
              (m : ℂ) * (z / (n : ℂ)) + z / (n : ℂ) := by push_cast; ring
          rw [hsplit, hg_add _ hball_m _ hball_1, ih (Nat.le_of_succ_le hk)]
          push_cast; ring
      have := hstep n le_rfl
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rwa [mul_div_cancel₀ _ hne] at this
    have hslope : Tendsto (fun n : ℕ => (z / ((n + 1 : ℕ) : ℂ))⁻¹ * g (z / ((n + 1 : ℕ) : ℂ)))
        atTop (𝓝 c) := by
      have hd0 : HasDerivAt g c 0 := hg_diff.hasDerivAt
      have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hd0
      have htend : Tendsto (fun n : ℕ => z / ((n + 1 : ℕ) : ℂ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n =>
          div_ne_zero hz0 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩
        have h1R : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
          simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h1R
        simpa [div_eq_mul_inv] using h1.const_mul z
      refine (hlim.comp htend).congr fun n => ?_
      simp [hg0, smul_eq_mul]
    have hconst_tend : Tendsto (fun n : ℕ => z⁻¹ * g z) atTop (𝓝 c) := by
      refine hslope.congr fun n => ?_
      have hn : 0 < n + 1 := Nat.succ_pos n
      have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [hnsmul (n + 1) hn]
      field_simp
    have heq : z⁻¹ * g z = c := tendsto_nhds_unique tendsto_const_nhds hconst_tend
    calc g z = z * (z⁻¹ * g z) := by rw [mul_inv_cancel_left₀ hz0]
      _ = z * c := by rw [heq]
      _ = c * z := mul_comm z c
  -- Extend `φ(P(z)) = P(c * z)` to all `z : ℂ`.
  have hact_all : ∀ z : ℂ,
      (Isogeny.Hom.ofIsogeny φ).pointMap (L.weierstrassPoint z) = L.weierstrassPoint (c * z) := by
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖ / (δ / 2))
    let m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hzm : z / (m : ℂ) ∈ Metric.ball (0 : ℂ) (δ / 2) := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_natCast,
        div_lt_iff₀ hm_pos]
      have hδ2 : 0 < δ / 2 := half_pos hδ_pos
      have hn' : ‖z‖ < (n : ℝ) * (δ / 2) := (div_lt_iff₀ hδ2).mp hn
      have hmn : (n : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      nlinarith
    have hzm' : z / (m : ℂ) ∈ Metric.ball (0 : ℂ) δ :=
      Metric.ball_subset_ball (by linarith) hzm
    have hz_eq : z = m • (z / (m : ℂ)) := by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hm_ne]
    have hcz_eq : c * z = m • (c * (z / (m : ℂ))) := by
      rw [nsmul_eq_mul]; field_simp
    conv_lhs => rw [hz_eq]
    rw [← PeriodPair.weierstrassPointHom_apply, map_nsmul, PeriodPair.weierstrassPointHom_apply,
      Isogeny.Hom.pointMap_nsmul, hlift _ hzm', hg_linear _ hzm,
      ← PeriodPair.weierstrassPointHom_apply, ← map_nsmul, PeriodPair.weierstrassPointHom_apply,
      ← hcz_eq]
  refine ⟨c, ?_, ?_⟩
  · by_contra hne
    have hlat_all : ∀ z : ℂ, (c ^ 2 - (t : ℂ) * c + (p : ℂ)) * z ∈ L.lattice := by
      intro z
      rw [← L.weierstrassPoint_eq_zero_iff]
      have h0 := congrArg (fun f : Isogeny.Hom E.toAffine E.toAffine =>
        f.pointMap (L.weierstrassPoint z)) hφ
      simp only [Isogeny.Hom.add_pointMap, Isogeny.Hom.sub_pointMap, Isogeny.Hom.zsmul_pointMap,
        Isogeny.Hom.pow_pointMap, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        id_eq, Isogeny.Hom.zero_pointMap] at h0
      have hid : (1 : Isogeny.Hom E.toAffine E.toAffine).pointMap (L.weierstrassPoint z) =
          L.weierstrassPoint z := by
        rw [Isogeny.Hom.one_def, Isogeny.Hom.id_pointMap]
      rw [hid, hact_all, hact_all] at h0
      have hmul : (c ^ 2 - (t : ℂ) * c + (p : ℂ)) * z =
          c * (c * z) - t • (c * z) + (p : ℤ) • z := by
        simp only [zsmul_eq_mul, Int.cast_natCast]; ring
      rw [hmul, ← PeriodPair.weierstrassPointHom_apply, map_add, map_sub, map_zsmul, map_zsmul]
      simpa only [PeriodPair.weierstrassPointHom_apply] using h0
    have hmem := hlat_all ((c ^ 2 - (t : ℂ) * c + (p : ℂ))⁻¹ * (L.ω₁ / 2))
    rw [mul_inv_cancel_left₀ hne] at hmem
    exact L.ω₁_div_two_notMem_lattice hmem
  · intro w hw
    rw [← L.weierstrassPoint_eq_zero_iff, ← hact_all, L.weierstrassPoint_of_mem hw,
      Isogeny.Hom.pointMap_zero]

/-- **Step 2 (Algebraicity of CM `j`-invariant)**: Every complex elliptic curve `E / ℂ` admitting an
endomorphism `φ` satisfying `φ² - t φ + p = 0` (`t² < 4p`) has `j`-invariant algebraic over `ℚ`. -/
theorem isAlgebraic_j_of_cm_end {E : WeierstrassCurve ℂ} [E.IsElliptic]
    {p : ℕ} {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ))
    (φ : Isogeny E.toAffine E.toAffine)
    (hφ : (Isogeny.Hom.ofIsogeny φ) ^ 2 - t • Isogeny.Hom.ofIsogeny φ + (p : ℤ) • 1 = 0) :
    IsAlgebraic ℚ E.j := by
  classical
  let Sj : Set ℂ :=
    { j : ℂ | ∃ (V : WeierstrassCurve ℂ) (_ : V.IsElliptic)
        (ψ : Isogeny V.toAffine V.toAffine),
        V.j = j ∧ (Isogeny.Hom.ofIsogeny ψ) ^ 2 - t • Isogeny.Hom.ofIsogeny ψ + (p : ℤ) • 1 = 0 }
  have hSj_fin : Sj.Finite := by
    let B_a : ℤ := 4 * (p : ℤ) + 1
    let B_b : ℤ := |t| + 4 * (p : ℤ) + 1
    let rootsC : Finset ℂ :=
      { ((t : ℂ) + Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2,
        ((t : ℂ) - Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2 }
    let idxSet : Finset (ℂ × ℤ × ℤ) :=
      rootsC ×ˢ (Finset.Icc (-B_a) B_a ×ˢ Finset.Icc (-B_b) B_b)
    let jOf : ℂ × ℤ × ℤ → ℂ := fun q =>
      if h : 0 < ((q.1 - (q.2.2 : ℂ)) / (q.2.1 : ℂ)).im then
        TauCeti.ModularForm.j ⟨(q.1 - (q.2.2 : ℂ)) / (q.2.1 : ℂ), h⟩
      else 0
    refine (idxSet.finite_toSet.image jOf).subset ?_
    rintro j ⟨V, hV, ψ, rfl, hψ⟩
    obtain ⟨τ₀, C₀, hC₀⟩ := V.exists_variableChange_smul_weierstrassCurve_periodPair_eq
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ₀
    set τ : UpperHalfPlane := γ • τ₀
    have hj_eq : τ.periodPair.weierstrassCurve.j = V.j := by
      have hlat := UpperHalfPlane.lattice_periodPair_smul γ τ₀
      have h1 := PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul hlat
      rw [j_congr hC₀.symm, WeierstrassCurve.variableChange_j]
      exact h1
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
      τ.periodPair.weierstrassCurve V hj_eq
    have hC_aff : C • τ.periodPair.weierstrassCurve.toAffine = V.toAffine :=
      congrArg WeierstrassCurve.toAffine hC
    have hCinv_aff : C⁻¹ • V.toAffine = τ.periodPair.weierstrassCurve.toAffine := by
      rw [← hC_aff, inv_smul_smul]
    let eC : Isogeny τ.periodPair.weierstrassCurve.toAffine V.toAffine :=
      Isogeny.variableChangeIsogeny C hC_aff
    let eCinv : Isogeny V.toAffine τ.periodPair.weierstrassCurve.toAffine :=
      Isogeny.variableChangeIsogeny C⁻¹ hCinv_aff
    let ψ' : Isogeny τ.periodPair.weierstrassCurve.toAffine
        τ.periodPair.weierstrassCurve.toAffine :=
      eCinv.comp (ψ.comp eC)
    have hψ'_quad : (Isogeny.Hom.ofIsogeny ψ') ^ 2 - t • Isogeny.Hom.ofIsogeny ψ' +
        (p : ℤ) • 1 = 0 :=
      quad_conj_variableChange hC_aff hCinv_aff ψ hψ
    obtain ⟨c, hc_quad, hc_lat⟩ := exists_complex_mul_of_cm_end τ ψ' hψ'_quad
    have h1_mem : (1 : ℂ) ∈ τ.periodPair.lattice := by
      simpa [PeriodPair.latticeEquiv_symm_apply] using (τ.periodPair.latticeEquivProd.symm (0, 1)).2
    have hc_mem : c ∈ τ.periodPair.lattice := by simpa using hc_lat 1 h1_mem
    obtain ⟨⟨a, b⟩, hab⟩ := τ.periodPair.latticeEquivProd.symm.surjective ⟨c, hc_mem⟩
    have hc_eq : c = (a : ℂ) * (τ : ℂ) + (b : ℂ) := by
      simpa [PeriodPair.latticeEquiv_symm_apply] using (congrArg Subtype.val hab).symm
    have hc_im_ne : c.im ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re hc_quad
      simp only [add_re, sub_re, sq, mul_re, intCast_re, intCast_im, natCast_re,
        sub_zero, h0, mul_zero, zero_re] at hre
      have hht : ((t : ℝ)) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast ht
      nlinarith [sq_nonneg (2 * c.re - (t : ℝ))]
    have hc_re : 2 * c.re = (t : ℝ) := by
      have him := congrArg Complex.im hc_quad
      simp only [add_im, sub_im, sq, mul_im, intCast_re, intCast_im, natCast_im, zero_mul,
        add_zero, zero_im] at him
      have h1 : (2 * c.re - (t : ℝ)) * c.im = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hc_im_ne)
    have hc_im_sq : 4 * c.im ^ 2 = (4 * (p : ℤ) - t ^ 2 : ℤ) := by
      have hre := congrArg Complex.re hc_quad
      simp only [add_re, sub_re, sq, mul_re, intCast_re, intCast_im, natCast_re, zero_mul,
        sub_zero, zero_re] at hre
      push_cast
      nlinarith
    have hc_mem_roots : c ∈ rootsC := by
      have hnn : (0 : ℝ) ≤ ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast (sub_nonneg.mpr ht.le)
      have hsq : (2 * c.im) ^ 2 = (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hnn]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · have : c = ((t : ℂ) + Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2 := by
          apply Complex.ext
          · simp; linarith
          · simp; push_cast at hpos; linarith
        rw [this]; exact Finset.mem_insert_self _ _
      · have : c = ((t : ℂ) - Complex.I * (Real.sqrt ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) : ℂ)) / 2 := by
          apply Complex.ext
          · simp; linarith
          · simp; push_cast at hneg; linarith
        rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have him_eq : c.im = (a : ℝ) * τ.im := by
      have := congrArg Complex.im hc_eq
      simpa using this
    have hre_eq : c.re = (a : ℝ) * τ.re + (b : ℝ) := by
      have := congrArg Complex.re hc_eq
      simpa using this
    have ha_ne : a ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero, zero_mul] at him_eq; exact hc_im_ne him_eq
    have h3im : 3 ≤ 4 * τ.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ
    have ha_sq : 3 * (a : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
      have h1 : 3 * (a : ℝ) ^ 2 ≤ 4 * (a : ℝ) ^ 2 * τ.im ^ 2 := by nlinarith [sq_nonneg (a : ℝ)]
      have h2 : 4 * (a : ℝ) ^ 2 * τ.im ^ 2 = 4 * c.im ^ 2 := by rw [him_eq]; ring
      have h3 : (4 * (p : ℤ) - t ^ 2 : ℤ) ≤ 4 * (p : ℤ) := by nlinarith [sq_nonneg t]
      have h3' : ((4 * (p : ℤ) - t ^ 2 : ℤ) : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast h3
      linarith
    have ha_bound : -B_a ≤ a ∧ a ≤ B_a := by
      have h1 : (a : ℝ) ^ 2 ≤ (4 * (p : ℝ)) := by nlinarith [sq_nonneg (a : ℝ)]
      have h2 : |a| ≤ B_a := by
        have hlt : (|a| : ℝ) ≤ (B_a : ℝ) := by
          have : (|a| : ℝ) ^ 2 ≤ (B_a : ℝ) ^ 2 := by
            rw [sq_abs]
            have hBa : (B_a : ℝ) = 4 * (p : ℝ) + 1 := by dsimp [B_a]; push_cast; ring
            nlinarith [Nat.cast_nonneg (α := ℝ) p]
          have hBa_nn : (0 : ℝ) ≤ (B_a : ℝ) := by dsimp [B_a]; positivity
          nlinarith [abs_nonneg (a : ℝ)]
        exact_mod_cast hlt
      exact abs_le.mp h2
    have hb_bound : -B_b ≤ b ∧ b ≤ B_b := by
      have hτre : |τ.re| ≤ 1 / 2 := hγ.2
      have h1 : |(b : ℝ)| ≤ |(t : ℝ)| / 2 + |(a : ℝ)| / 2 := by
        have hb_eq : (b : ℝ) = c.re - (a : ℝ) * τ.re := by linarith
        rw [hb_eq]
        calc |c.re - (a : ℝ) * τ.re| ≤ |c.re| + |(a : ℝ) * τ.re| := abs_sub _ _
          _ = |(t : ℝ) / 2| + |(a : ℝ)| * |τ.re| := by
            rw [show c.re = (t : ℝ) / 2 by linarith, abs_mul]
          _ ≤ |(t : ℝ)| / 2 + |(a : ℝ)| * (1 / 2) := by
            rw [abs_div, abs_two]
            gcongr
          _ = |(t : ℝ)| / 2 + |(a : ℝ)| / 2 := by ring
      have h2 : |(b : ℝ)| ≤ (B_b : ℝ) := by
        have ha_r : |(a : ℝ)| ≤ (B_a : ℝ) := by
          have : |a| ≤ B_a := abs_le.mpr ha_bound
          exact_mod_cast this
        have hBa : (B_a : ℝ) = 4 * (p : ℝ) + 1 := by dsimp [B_a]; push_cast; ring
        have hBb : (B_b : ℝ) = |(t : ℝ)| + 4 * (p : ℝ) + 1 := by
          dsimp [B_b]; push_cast; rfl
        linarith [abs_nonneg (t : ℝ)]
      have h3 : |b| ≤ B_b := by exact_mod_cast h2
      exact abs_le.mp h3
    refine ⟨(c, a, b), ?_, ?_⟩
    · simp only [Finset.mem_coe, idxSet, Finset.mem_product, Finset.mem_Icc]
      exact ⟨hc_mem_roots, ha_bound, hb_bound⟩
    · have hτ_eq : (c - (b : ℂ)) / (a : ℂ) = (τ : ℂ) := by
        have ha0' : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
        rw [hc_eq]
        field_simp; ring
      dsimp only [jOf]
      split_ifs with h
      · have hsub : (⟨(c - (b : ℂ)) / (a : ℂ), h⟩ : UpperHalfPlane) = τ := UpperHalfPlane.ext hτ_eq
        rw [hsub, ← UpperHalfPlane.weierstrassCurve_j_periodPair, hj_eq]
      · exact (h (by rw [hτ_eq]; exact τ.im_pos)).elim
  apply isAlgebraic_of_finite_aut_orbit
  refine hSj_fin.subset ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨E.map σ.toRingHom, inferInstance, φ.map σ.toRingHom, ?_, ?_⟩
  · exact (WeierstrassCurve.map_j E σ.toRingHom).trans rfl
  · have h1 := congrArg (Isogeny.Hom.mapRingHom (W₁ := E.toAffine) σ.toRingHom) hφ
    rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero,
      Isogeny.Hom.mapRingHom_apply, Isogeny.Hom.ofIsogeny_map] at h1
    exact h1

end AnalyticCM

/-! ### Section 2: Descent to `AlgebraicClosure ℚ` and a Number Field `M` -/

section NumberFieldDescent

/-- Every complex number algebraic over `ℚ` lies in the image of any `ℚ`-embedding
`ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ`. -/
private lemma mem_range_of_isAlgebraic (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) {x : ℂ}
    (hx : IsAlgebraic ℚ x) : ∃ x₀ : AlgebraicClosure ℚ, ι x₀ = x := by
  let μ : ℚ[X] := minpoly ℚ x
  have hμ_monic : μ.Monic := minpoly.monic hx.isIntegral
  let μ₀ : (AlgebraicClosure ℚ)[X] := μ.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hμ₀_monic : μ₀.Monic := hμ_monic.map _
  have hsplit : μ₀.Splits := IsAlgClosed.splits μ₀
  have hfac := hsplit.eq_prod_roots_of_monic hμ₀_monic
  have hmap : μ.map (algebraMap ℚ ℂ) = μ₀.map ι.toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext q
    exact (ι.commutes q).symm
  have hroot : (μ.map (algebraMap ℚ ℂ)).eval x = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ x
  rw [hmap, hfac, Polynomial.map_multiset_prod, Multiset.map_map,
    Polynomial.eval_multiset_prod, Multiset.map_map] at hroot
  obtain ⟨r, -, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hroot)
  refine ⟨r, ?_⟩
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr0
  exact (sub_eq_zero.mp hr0).symm

/-- Build a short Weierstrass elliptic curve over any field `K` of characteristic `≠ 2, 3` with
prescribed `j`-invariant `j₀`. -/
private lemma exists_shortNF_curve_of_j {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (j₀ : K) :
    ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic), E.IsShortNF ∧ E.j = j₀ := by
  by_cases hj0 : j₀ = 0
  · refine ⟨shortWeierstrass 0 1, ?_, inferInstance, ?_⟩
    · rw [isElliptic_shortWeierstrass_iff h2]
      have h27 : (27 : K) ≠ 0 := by
        rw [show (27 : K) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
      simpa using h27
    · rw [hj0, WeierstrassCurve.j_eq]
      simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  · by_cases hj1728 : j₀ = 1728
    · refine ⟨shortWeierstrass 1 0, ?_, inferInstance, ?_⟩
      · rw [isElliptic_shortWeierstrass_iff h2]
        have h4 : (4 : K) ≠ 0 := by
          rw [show (4 : K) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
        simpa using h4
      · rw [hj1728, WeierstrassCurve.j_eq]
        have h64 : (64 : K) ≠ 0 := by
          rw [show (64 : K) = 2 ^ 6 by ring]; exact pow_ne_zero 6 h2
        simp only [shortWeierstrass_a₁, shortWeierstrass_a₂, shortWeierstrass_a₃,
          shortWeierstrass_a₄, shortWeierstrass_a₆, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        have hcalc : -((-64 : K)⁻¹ * 110592) = 1728 := by
          rw [← neg_mul, ← inv_neg, neg_neg]
          field_simp [h64]
          ring
        simpa [← hcalc] using (by ring :
          (-(0 ^ 2 + 4 * 0) * (0 ^ 2 + 4 * 0) * ((0 ^ 2 + 4 * 0) * 0 - 0 ^ 2 + 4 * 0 * 1 -
              0 * 0 * 1 - 1 ^ 2) - 8 * (2 * 1 + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 +
            9 * (0 ^ 2 + 4 * 0) * (2 * 1 + 0 * 0) * (0 ^ 2 + 4 * 0))⁻¹ *
            ((0 ^ 2 + 4 * 0) ^ 2 - 24 * (2 * 1 + 0 * 0)) ^ 3 = -((-64 : K)⁻¹ * 110592))
    · obtain ⟨hEll, hj⟩ := isElliptic_and_j_curveOfJInvariant h2 h3 hj0 hj1728
      exact ⟨curveOfJInvariant j₀, hEll, inferInstance, hj⟩

private lemma descent_isogeny_from_poly
    {M L : Type*} [Field M] [Field L] [Algebra M L]
    (E_M : WeierstrassCurve M) [E_M.IsElliptic]
    (E₀ : WeierstrassCurve L) [E₀.IsElliptic]
    (hE : E_M.map (algebraMap M L) = E₀)
    (φ₀ : Isogeny E₀.toAffine E₀.toAffine)
    (p : ℕ) (t : ℤ)
    (hφ₀_deg : φ₀.degree = p)
    (hφ₀_quad : (Isogeny.Hom.ofIsogeny φ₀) ^ 2 - t • Isogeny.Hom.ofIsogeny φ₀ +
      (p : ℤ) • 1 = 0)
    (P_M Q_M R_M U_M : M[X]) (hQM_ne : Q_M ≠ 0)
    (hX₀ : φ₀.fieldPullback E₀.toAffine.genericX =
      algebraMap L[X] E₀.toAffine.FunctionField (P_M.map (algebraMap M L)) /
        algebraMap L[X] E₀.toAffine.FunctionField (Q_M.map (algebraMap M L)))
    (hY₀ : φ₀.fieldPullback E₀.toAffine.genericY =
      (algebraMap L[X] E₀.toAffine.FunctionField (R_M.map (algebraMap M L)) /
        algebraMap L[X] E₀.toAffine.FunctionField (U_M.map (algebraMap M L))) *
        E₀.toAffine.genericY) :
    ∃ φ_M : Isogeny E_M.toAffine E_M.toAffine,
      φ_M.degree = p ∧
      (Isogeny.Hom.ofIsogeny φ_M) ^ 2 - t • Isogeny.Hom.ofIsogeny φ_M + (p : ℤ) • 1 = 0 := by
  subst hE
  let E_L : WeierstrassCurve L := E_M.map (algebraMap M L)
  let jFF : E_M.toAffine.FunctionField →+* E_L.toAffine.FunctionField :=
    Affine.FunctionField.map E_M.toAffine (algebraMap M L)
  have hjFF_inj : Function.Injective jFF := jFF.injective
  have hjFF_poly : ∀ A : M[X],
      jFF (algebraMap M[X] E_M.toAffine.FunctionField A) =
        algebraMap L[X] E_L.toAffine.FunctionField (A.map (algebraMap M L)) := by
    intro A
    induction A using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      simp only [map_mul, map_pow, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply M M[X] E_M.toAffine.FunctionField,
        ← IsScalarTower.algebraMap_apply L L[X] E_L.toAffine.FunctionField]
      have hX_map : jFF (algebraMap M[X] E_M.toAffine.FunctionField X) =
          algebraMap L[X] E_L.toAffine.FunctionField X := by
        rw [← Affine.genericX_eq_algebraMap, Affine.FunctionField.map_genericX,
          Affine.genericX_eq_algebraMap]
      have hc_map : jFF (algebraMap M E_M.toAffine.FunctionField c) =
          algebraMap L E_L.toAffine.FunctionField (algebraMap M L c) :=
        Affine.FunctionField.map_algebraMap E_M.toAffine (algebraMap M L) c
      rw [hX_map, hc_map]
  have hjFF_Y : jFF E_M.toAffine.genericY = E_L.toAffine.genericY :=
    Affine.FunctionField.map_genericY E_M.toAffine (algebraMap M L)
  let xM : E_M.toAffine.FunctionField :=
    algebraMap M[X] E_M.toAffine.FunctionField P_M /
      algebraMap M[X] E_M.toAffine.FunctionField Q_M
  let yM : E_M.toAffine.FunctionField :=
    (algebraMap M[X] E_M.toAffine.FunctionField R_M /
      algebraMap M[X] E_M.toAffine.FunctionField U_M) * E_M.toAffine.genericY
  have hjFF_xM : jFF xM = φ₀.fieldPullback E_L.toAffine.genericX := by
    dsimp only [xM]
    rw [map_div₀, hjFF_poly, hjFF_poly, hX₀]
  have hjFF_yM : jFF yM = φ₀.fieldPullback E_L.toAffine.genericY := by
    dsimp only [yM]
    rw [map_mul, map_div₀, hjFF_poly, hjFF_poly, hjFF_Y, hY₀]
  have heqM : (E_M.toAffine⁄E_M.toAffine.FunctionField).toAffine.Equation xM yM := by
    rw [Affine.equation_baseChange_iff]
    apply hjFF_inj
    have h0 := (Affine.equation_baseChange_iff ..).mp
      (Affine.equation_genericX_genericY E_L.toAffine)
    have hpb := congrArg φ₀.fieldPullback h0
    dsimp only [E_L] at hpb ⊢
    simp only [map_add, map_mul, map_pow, φ₀.fieldPullback.commutes] at hpb
    have hc_map : ∀ c : M, jFF (algebraMap M E_M.toAffine.FunctionField c) =
        algebraMap L (E_M.map (algebraMap M L)).toAffine.FunctionField (algebraMap M L c) :=
      fun c => Affine.FunctionField.map_algebraMap E_M.toAffine (algebraMap M L) c
    simp only [map_add, map_mul, map_pow, hc_map, hjFF_xM, hjFF_yM]
    exact hpb
  have hQ₀ : Q_M.map (algebraMap M L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap M L).injective).mpr hQM_ne
  have hdeg_lt : Q_M.natDegree < P_M.natDegree := by
    have hP₀ : P_M.map (algebraMap M L) ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_div] at hX₀
      have hgx0 := φ₀.fieldPullback.injective (hX₀.trans (map_zero _).symm)
      have hinf := E_L.toAffine.infinityPlace_genericX
      rw [hgx0, map_zero] at hinf
      exact WithZero.exp_ne_zero hinf.symm
    have h1 : (1 : ℤᵐ⁰) < E_L.toAffine.infinityPlace (φ₀.fieldPullback E_L.toAffine.genericX) := by
      have hgx : (1 : ℤᵐ⁰) < E_L.toAffine.infinityPlace E_L.toAffine.genericX := by
        rw [Affine.infinityPlace_genericX, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        norm_num
      have heqv := φ₀.isEquiv_comap_infinityPlace
      have hnotle : ¬ E_L.toAffine.infinityPlace E_L.toAffine.genericX ≤ 1 := not_le.mpr hgx
      rw [← Valuation.isEquiv_iff_val_le_one.mp heqv, Valuation.comap_apply] at hnotle
      exact not_le.mp hnotle
    rw [hX₀, map_div₀, Affine.infinityPlace_algebraMap_polynomial E_L.toAffine hP₀,
      Affine.infinityPlace_algebraMap_polynomial E_L.toAffine hQ₀, ← WithZero.exp_sub,
      ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
    have hdegP : (P_M.map (algebraMap M L)).natDegree = P_M.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap M L).injective P_M
    have hdegQ : (Q_M.map (algebraMap M L)).natDegree = Q_M.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap M L).injective Q_M
    omega
  have hPM_ne : P_M ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_lt; omega
  let pbM : CoordinatePullback E_M.toAffine E_M.toAffine :=
    Affine.CoordinateRing.evalAlgHom heqM
  have hmapsInf : CoordinatePullback.MapsInfinity pbM := by
    refine CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace pbM
      (AdjoinRoot.of E_M.toAffine.polynomial X) ?_
    have hval : pbM (AdjoinRoot.of E_M.toAffine.polynomial X) = xM :=
      Affine.CoordinateRing.evalAlgHom_of_X heqM
    rw [hval]
    dsimp only [xM]
    rw [map_div₀, Affine.infinityPlace_algebraMap_polynomial E_M.toAffine hPM_ne,
      Affine.infinityPlace_algebraMap_polynomial E_M.toAffine hQM_ne, ← WithZero.exp_sub,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  let φ_M : Isogeny E_M.toAffine E_M.toAffine := ⟨pbM, hmapsInf⟩
  have hmap_eq : φ_M.map (algebraMap M L) = φ₀ := by
    apply Isogeny.ext
    apply Affine.CoordinateRing.algHom_ext
    · rw [Isogeny.map_pullback, CoordinatePullback.map_of_X]
      change jFF (pbM (AdjoinRoot.of E_M.toAffine.polynomial X)) = φ₀.pullback _
      rw [Affine.CoordinateRing.evalAlgHom_of_X heqM]
      have hx0' : φ₀.pullback (AdjoinRoot.of _ X) = φ₀.fieldPullback E_L.toAffine.genericX := by
        rw [Affine.genericX_def, Isogeny.fieldPullback_algebraMap, Affine.CoordinateRing.mk,
          AdjoinRoot.mk_C]
      rw [hx0', hjFF_xM]
    · rw [Isogeny.map_pullback, CoordinatePullback.map_root]
      change jFF (pbM (AdjoinRoot.root E_M.toAffine.polynomial)) = φ₀.pullback _
      rw [Affine.CoordinateRing.evalAlgHom_root heqM]
      have hy0' : φ₀.pullback (AdjoinRoot.root _) = φ₀.fieldPullback E_L.toAffine.genericY := by
        rw [Affine.genericY_def, Isogeny.fieldPullback_algebraMap, Affine.CoordinateRing.mk,
          AdjoinRoot.mk_X]
      rw [hy0', hjFF_yM]
  have hdeg : φ_M.degree = p := by
    have hdeg_map : (φ_M.map (algebraMap M L)).degree = φ_M.degree := by
      rw [← Isogeny.Hom.degree_ofIsogeny, ← Isogeny.Hom.ofIsogeny_map,
        Isogeny.Hom.degree_map, Isogeny.Hom.degree_ofIsogeny]
    rw [← hdeg_map, hmap_eq, hφ₀_deg]
  have hquad : (Isogeny.Hom.ofIsogeny φ_M) ^ 2 - t • Isogeny.Hom.ofIsogeny φ_M +
      (p : ℤ) • 1 = 0 := by
    apply Isogeny.Hom.map_injective (algebraMap M L)
    have hring : (Isogeny.Hom.mapRingHom (W₁ := E_M.toAffine) (algebraMap M L))
        ((Isogeny.Hom.ofIsogeny φ_M) ^ 2 - t • Isogeny.Hom.ofIsogeny φ_M + (p : ℤ) • 1) =
        (Isogeny.Hom.mapRingHom (W₁ := E_M.toAffine) (algebraMap M L)) 0 := by
      rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero,
        Isogeny.Hom.mapRingHom_apply, Isogeny.Hom.ofIsogeny_map, hmap_eq]
      exact hφ₀_quad
    simpa only [Isogeny.Hom.mapRingHom_apply] using hring
  exact ⟨φ_M, hdeg, hquad⟩

/-- **Step 3 (Descent of CM curve and endomorphism to a number field)**: For every prime `p`
and integer `t` with `t² < 4p`, there exist a finite extension `M / ℚ` inside `AlgebraicClosure ℚ`,
an elliptic curve `E / M` in short normal form, and an endomorphism `φ : Isogeny E E` of degree `p`
satisfying `φ² - t φ + p = 0`. -/
theorem exists_numberField_cm_curve {p : ℕ} (hp : p.Prime)
    {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ)) :
    ∃ (M : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ M)
      (E : WeierstrassCurve M) (_ : E.IsElliptic) (_ : E.IsShortNF)
      (φ : Isogeny E.toAffine E.toAffine),
      φ.degree = p ∧
      (Isogeny.Hom.ofIsogeny φ) ^ 2 - t • Isogeny.Hom.ofIsogeny φ + (p : ℤ) • 1 = 0 := by
  classical
  -- Step 3a–3b: Construct complex CM curve `(E_ℂ, φ_ℂ)` and deduce `E_ℂ.j` is algebraic over `ℚ`.
  obtain ⟨E_ℂ, _, φ_ℂ, hdeg_ℂ, hquad_ℂ⟩ := exists_complex_cm_curve hp ht
  have halg_j : IsAlgebraic ℚ E_ℂ.j := isAlgebraic_j_of_cm_end ht φ_ℂ hquad_ℂ
  -- Step 3c–3d: Lift `j` to `ℚ̄` and build short-NF curve `E₀ / ℚ̄` with `E₀.j = j₀`.
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨j₀, hj₀⟩ := mem_range_of_isAlgebraic ι halg_j
  obtain ⟨E₀, _, hshort₀, hE₀_j⟩ :=
    exists_shortNF_curve_of_j (K := AlgebraicClosure ℚ) two_ne_zero three_ne_zero j₀
  -- Step 3e: Transport `φ_ℂ` to `E₀.map ι`.
  let E₀_ℂ : WeierstrassCurve ℂ := E₀.map ι.toRingHom
  have hE₀ℂ_j : E₀_ℂ.j = E_ℂ.j := by
    rw [WeierstrassCurve.map_j, hE₀_j]
    exact hj₀
  obtain ⟨C₀, hC₀⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E₀_ℂ E_ℂ hE₀ℂ_j
  have hC₀_aff : C₀ • E₀_ℂ.toAffine = E_ℂ.toAffine := congrArg WeierstrassCurve.toAffine hC₀
  have hC₀inv_aff : C₀⁻¹ • E_ℂ.toAffine = E₀_ℂ.toAffine := by rw [← hC₀_aff, inv_smul_smul]
  let e₀ := Isogeny.variableChangeIsogeny C₀ hC₀_aff
  let e₀inv := Isogeny.variableChangeIsogeny C₀⁻¹ hC₀inv_aff
  let ψ_ℂ : Isogeny E₀_ℂ.toAffine E₀_ℂ.toAffine := e₀inv.comp (φ_ℂ.comp e₀)
  have hψℂ_deg : ψ_ℂ.degree = p := by
    simp [ψ_ℂ, e₀, e₀inv, hdeg_ℂ]
  have hψℂ_quad : (Isogeny.Hom.ofIsogeny ψ_ℂ) ^ 2 - t • Isogeny.Hom.ofIsogeny ψ_ℂ +
      (p : ℤ) • 1 = 0 :=
    quad_conj_variableChange hC₀_aff hC₀inv_aff φ_ℂ hquad_ℂ
  -- Step 3f: Pull `ψ_ℂ` down to `E₀ / ℚ̄` via its `p`-torsion kernel and Vélu's isogeny.
  have hker_card : Nat.card ψ_ℂ.ker = p := by
    rw [ψ_ℂ.card_ker_eq_degree, hψℂ_deg]
  let eSelf₀ : E₀.toAffine.Point ≃+ (E₀.toAffine⁄(AlgebraicClosure ℚ)).toAffine.Point :=
    Affine.Point.equivBaseChangeSelf E₀.toAffine
  let eSelfℂ : E₀_ℂ.toAffine.Point ≃+ (E₀_ℂ.toAffine⁄ℂ).toAffine.Point :=
    Affine.Point.equivBaseChangeSelf E₀_ℂ.toAffine
  let mapAlongHom : E₀.toAffine.Point →+ E₀_ℂ.toAffine.Point :=
    AddMonoidHom.mk' (Affine.Point.mapAlong ι.toRingHom ι.injective)
      (Affine.Point.mapAlong_add ι.toRingHom ι.injective)
  let mapPt : (E₀.toAffine⁄(AlgebraicClosure ℚ)).toAffine.Point →+
      (E₀_ℂ.toAffine⁄ℂ).toAffine.Point :=
    eSelfℂ.toAddMonoidHom.comp (mapAlongHom.comp eSelf₀.symm.toAddMonoidHom)
  have hmapPt_inj : Function.Injective mapPt :=
    eSelfℂ.injective.comp ((Affine.Point.mapAlong_injective ι.toRingHom ι.injective).comp
      eSelf₀.symm.injective)
  let K₀ : AddSubgroup (E₀.toAffine⁄(AlgebraicClosure ℚ)).toAffine.Point := ψ_ℂ.ker.comap mapPt
  have hmapPt_surj_ker : ∀ P ∈ ψ_ℂ.ker, ∃ Q ∈ K₀, mapPt Q = P := by
    intro P hP
    have hp_kill : (p : ℤ) • (eSelfℂ.symm P) = 0 := by
      have h1 : (Nat.card ψ_ℂ.ker : ℕ) • (⟨P, hP⟩ : ψ_ℂ.ker) = 0 := card_nsmul_eq_zero'
      have h2 : p • P = 0 := by
        simpa [hker_card, hψℂ_deg] using congrArg Subtype.val h1
      rw [natCast_zsmul]
      apply eSelfℂ.injective
      rw [map_nsmul, map_zero, eSelfℂ.apply_symm_apply, h2]
    have hp_ne : ((p : ℤ) : AlgebraicClosure ℚ) ≠ 0 := by
      exact_mod_cast hp.ne_zero
    obtain ⟨⟨Q₀, hQ₀⟩, hQ_map⟩ :=
      (E₀.torsionMapAlong_bijective ι.toRingHom hp_ne).2 ⟨eSelfℂ.symm P, hp_kill⟩
    have hval : Affine.Point.mapAlong ι.toRingHom ι.injective Q₀ = eSelfℂ.symm P := by
      have h1 := congrArg Subtype.val hQ_map
      rw [WeierstrassCurve.coe_torsionMapAlong_apply] at h1
      exact h1
    have heq : mapPt (eSelf₀ Q₀) = P := by
      change eSelfℂ (Affine.Point.mapAlong ι.toRingHom ι.injective (eSelf₀.symm (eSelf₀ Q₀))) = P
      rw [eSelf₀.symm_apply_apply, hval, eSelfℂ.apply_symm_apply]
    refine ⟨eSelf₀ Q₀, ?_, heq⟩
    change mapPt (eSelf₀ Q₀) ∈ ψ_ℂ.ker
    rwa [heq]
  let eK : K₀ ≃+ ψ_ℂ.ker :=
    AddEquiv.ofBijective
      ({ toFun := fun Q => ⟨mapPt Q.1, Q.2⟩
         map_zero' := Subtype.ext (map_zero mapPt)
         map_add' := fun a b => Subtype.ext (map_add mapPt a.1 b.1) } : K₀ →+ ψ_ℂ.ker)
      ⟨fun a b h => Subtype.ext (hmapPt_inj (congrArg Subtype.val h)),
       fun ⟨P, hP⟩ => by
         obtain ⟨Q, hQ, hQP⟩ := hmapPt_surj_ker P hP
         exact ⟨⟨Q, hQ⟩, Subtype.ext hQP⟩⟩
  have hK₀_fin : Finite K₀ := Finite.of_equiv ψ_ℂ.ker eK.symm.toEquiv
  have hK₀_card : Nat.card K₀ = p := by
    rw [Nat.card_congr eK.toEquiv, hker_card]
  let v₀ : Isogeny E₀.toAffine (Affine.veluCurve E₀.toAffine K₀).toAffine :=
    Affine.veluIsogeny E₀.toAffine K₀
  let v₀_ℂ : Isogeny E₀_ℂ.toAffine ((Affine.veluCurve E₀.toAffine K₀).map ι.toRingHom).toAffine :=
    v₀.map ι.toRingHom
  have hv₀ℂ_deg : v₀_ℂ.degree = p := by
    have hdeg_map : v₀_ℂ.degree = v₀.degree := by
      rw [← Isogeny.Hom.degree_ofIsogeny, ← Isogeny.Hom.ofIsogeny_map,
        Isogeny.Hom.degree_map, Isogeny.Hom.degree_ofIsogeny]
    rw [hdeg_map, Affine.degree_veluIsogeny, hK₀_card]
  have hv₀ℂ_ker : v₀_ℂ.ker = ψ_ℂ.ker := by
    have hle : ψ_ℂ.ker ≤ v₀_ℂ.ker := by
      intro P hP
      obtain ⟨Q, hQ, rfl⟩ := hmapPt_surj_ker P hP
      have hQ_ker : Q ∈ v₀.ker := by rwa [Affine.ker_veluIsogeny]
      have hv0_pt : (Isogeny.Hom.ofIsogeny v₀).pointMap (eSelf₀.symm Q) = 0 := by
        rw [Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero]
        simpa [eSelf₀] using hQ_ker
      have hvℂ_pt : (Isogeny.Hom.ofIsogeny v₀_ℂ).pointMap
          (Affine.Point.mapAlong ι.toRingHom ι.injective (eSelf₀.symm Q)) = 0 := by
        have hcomm := Isogeny.Hom.pointMap_map (Isogeny.Hom.ofIsogeny v₀) ι.toRingHom
          (eSelf₀.symm Q)
        rw [hv0_pt] at hcomm
        have h0 : Affine.Point.mapAlong (W := (Affine.veluCurve E₀.toAffine K₀).toAffine)
            ι.toRingHom ι.injective 0 = 0 :=
          map_zero (AddMonoidHom.mk'
            (Affine.Point.mapAlong (W := (Affine.veluCurve E₀.toAffine K₀).toAffine)
              ι.toRingHom ι.injective)
            (Affine.Point.mapAlong_add ι.toRingHom ι.injective))
        rw [h0, Isogeny.Hom.ofIsogeny_map] at hcomm
        exact hcomm
      have hvℂ_toPt : v₀_ℂ.toPointHom (Affine.Point.mapAlong ι.toRingHom ι.injective
          (eSelf₀.symm Q)) = 0 := by
        rwa [← Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
      have hmem := (Isogeny.mem_ker_iff_toPointHom_eq_zero v₀_ℂ _).mpr hvℂ_toPt
      exact hmem
    have hcard_eq : Nat.card ψ_ℂ.ker = Nat.card v₀_ℂ.ker := by
      rw [hker_card, v₀_ℂ.card_ker_eq_degree, hv₀ℂ_deg]
    exact (AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard_eq])).symm
  obtain ⟨C_ℂ, ⟨hC_ℂ_smul, hC_ℂ_comp⟩, -⟩ :=
    Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
      (by rw [v₀_ℂ.card_ker_eq_degree]) (by rw [ψ_ℂ.card_ker_eq_degree]) hv₀ℂ_ker
  have hvelu_j : (Affine.veluCurve E₀.toAffine K₀).j = E₀.j := by
    apply ι.injective
    change ι.toRingHom (Affine.veluCurve E₀.toAffine K₀).j = ι.toRingHom E₀.j
    rw [← WeierstrassCurve.map_j, ← WeierstrassCurve.map_j]
    have hC_ℂ_curve : C_ℂ • (Affine.veluCurve E₀.toAffine K₀).map ι.toRingHom = E₀_ℂ :=
      WeierstrassCurve.ext
        (congrArg WeierstrassCurve.a₁ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₂ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₃ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₄ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₆ hC_ℂ_smul)
    change ((Affine.veluCurve E₀.toAffine K₀).map ι.toRingHom).j = E₀_ℂ.j
    rw [j_congr hC_ℂ_curve.symm, WeierstrassCurve.variableChange_j]
  obtain ⟨C₁, hC₁⟩ :=
    WeierstrassCurve.exists_variableChange_of_j_eq (Affine.veluCurve E₀.toAffine K₀) E₀ hvelu_j
  let A_ℂ : VariableChange ℂ := C_ℂ * (C₁.map ι.toRingHom)⁻¹
  have hA_self : A_ℂ • E₀_ℂ = E₀_ℂ := by
    have hC₁_map : C₁.map ι.toRingHom • (Affine.veluCurve E₀.toAffine K₀).map ι.toRingHom =
        E₀_ℂ := by
      rw [WeierstrassCurve.map_variableChange, hC₁]
    have hC_ℂ_curve : C_ℂ • (Affine.veluCurve E₀.toAffine K₀).map ι.toRingHom = E₀_ℂ :=
      WeierstrassCurve.ext
        (congrArg WeierstrassCurve.a₁ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₂ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₃ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₄ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₆ hC_ℂ_smul)
    calc A_ℂ • E₀_ℂ
        = C_ℂ • ((C₁.map ι.toRingHom)⁻¹ •
            (C₁.map ι.toRingHom • (Affine.veluCurve E₀.toAffine K₀).map ι.toRingHom)) := by
          rw [hC₁_map, mul_smul]
      _ = C_ℂ • (Affine.veluCurve E₀.toAffine K₀).map ι.toRingHom := by rw [inv_smul_smul]
      _ = E₀_ℂ := hC_ℂ_curve
  have hshort_E₀ℂ : E₀_ℂ.IsShortNF :=
    ⟨by simp [E₀_ℂ], by simp [E₀_ℂ], by simp [E₀_ℂ]⟩
  have _ : (A_ℂ • E₀_ℂ).IsShortNF := by rwa [hA_self]
  have hA_mk : A_ℂ = ⟨A_ℂ.u, 0, 0, 0⟩ :=
    A_ℂ.eq_mk_u_of_isShortNF E₀_ℂ (.of_ne_zero two_ne_zero) (.of_ne_zero three_ne_zero)
  have hAu_alg : IsAlgebraic ℚ (A_ℂ.u : ℂ) := by
    have ha4 := WeierstrassCurve.variableChange_a₄_of_isShortNF E₀_ℂ A_ℂ (.of_ne_zero two_ne_zero)
    have ha6 := WeierstrassCurve.variableChange_a₆_of_isShortNF E₀_ℂ A_ℂ
      (.of_ne_zero two_ne_zero) (.of_ne_zero three_ne_zero)
    rw [hA_self] at ha4 ha6
    by_cases h4 : E₀_ℂ.a₄ ≠ 0
    · have hu4 : (A_ℂ.u : ℂ) ^ 4 = 1 := by
        have h1 : (A_ℂ.u : ℂ) ^ 4 * E₀_ℂ.a₄ = E₀_ℂ.a₄ := by
          have h2' := congrArg (fun x => (A_ℂ.u : ℂ) ^ 4 * x) ha4
          simp only [Units.val_inv_eq_inv_val, inv_pow] at h2'
          rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 A_ℂ.u.ne_zero), one_mul] at h2'
        exact mul_right_cancel₀ h4 (by simpa using h1)
      refine ⟨X ^ 4 - 1, fun h => by
        have := congrArg (Polynomial.eval 0) h; norm_num at this, ?_⟩
      simp [hu4]
    · push Not at h4
      have h6 : E₀_ℂ.a₆ ≠ 0 := by
        intro h6
        apply E₀_ℂ.isUnit_Δ.ne_zero
        rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈, hshort_E₀ℂ.a₁, hshort_E₀ℂ.a₂,
          hshort_E₀ℂ.a₃, h4, h6]
        ring
      have hu6 : (A_ℂ.u : ℂ) ^ 6 = 1 := by
        have h1 : (A_ℂ.u : ℂ) ^ 6 * E₀_ℂ.a₆ = E₀_ℂ.a₆ := by
          have h2' := congrArg (fun x => (A_ℂ.u : ℂ) ^ 6 * x) ha6
          simp only [Units.val_inv_eq_inv_val, inv_pow] at h2'
          rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 6 A_ℂ.u.ne_zero), one_mul] at h2'
        exact mul_right_cancel₀ h6 (by simpa using h1)
      refine ⟨X ^ 6 - 1, fun h => by
        have := congrArg (Polynomial.eval 0) h; norm_num at this, ?_⟩
      simp [hu6]
  obtain ⟨u₀, hu₀⟩ := mem_range_of_isAlgebraic ι hAu_alg
  have hu₀_ne : u₀ ≠ 0 := fun h0 => A_ℂ.u.ne_zero (by rw [← hu₀, h0, map_zero])
  let A₀ : VariableChange (AlgebraicClosure ℚ) := ⟨Units.mk0 u₀ hu₀_ne, 0, 0, 0⟩
  have hA₀_map : A₀.map ι.toRingHom = A_ℂ := by
    rw [hA_mk]
    ext
    · simpa [A₀] using hu₀
    · simp [A₀]
    · simp [A₀]
    · simp [A₀]
  let C₂ : VariableChange (AlgebraicClosure ℚ) := A₀ * C₁
  have hC₂_map : C₂.map ι.toRingHom = C_ℂ := by
    dsimp only [C₂]
    rw [VariableChange.map_mul, hA₀_map]
    simp [A_ℂ]
  have hC₂_curve : C₂ • Affine.veluCurve E₀.toAffine K₀ = E₀ := by
    have hmap_eq : (C₂ • Affine.veluCurve E₀.toAffine K₀).map ι.toRingHom = E₀.map ι.toRingHom := by
      rw [← WeierstrassCurve.map_variableChange, hC₂_map]
      exact WeierstrassCurve.ext
        (congrArg WeierstrassCurve.a₁ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₂ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₃ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₄ hC_ℂ_smul)
        (congrArg WeierstrassCurve.a₆ hC_ℂ_smul)
    exact WeierstrassCurve.ext
      (ι.injective (congrArg WeierstrassCurve.a₁ hmap_eq))
      (ι.injective (congrArg WeierstrassCurve.a₂ hmap_eq))
      (ι.injective (congrArg WeierstrassCurve.a₃ hmap_eq))
      (ι.injective (congrArg WeierstrassCurve.a₄ hmap_eq))
      (ι.injective (congrArg WeierstrassCurve.a₆ hmap_eq))
  have hC₂_aff : C₂ • (Affine.veluCurve E₀.toAffine K₀).toAffine = E₀.toAffine :=
    congrArg WeierstrassCurve.toAffine hC₂_curve
  let φ₀ : Isogeny E₀.toAffine E₀.toAffine :=
    (Isogeny.variableChangeIsogeny C₂ hC₂_aff).comp v₀
  have hφ₀_map : φ₀.map ι.toRingHom = ψ_ℂ := by
    rw [Isogeny.comp_map]
    have hvc : (Isogeny.variableChangeIsogeny C₂ hC₂_aff).map ι.toRingHom =
        Isogeny.variableChangeIsogeny C_ℂ hC_ℂ_smul := by
      have hu_coe : (((Units.map (ι.toRingHom : AlgebraicClosure ℚ →* ℂ) C₂.u) : ℂˣ) : ℂ) =
          ι.toRingHom (C₂.u : AlgebraicClosure ℚ) := rfl
      apply Isogeny.ext
      apply Affine.CoordinateRing.algHom_ext
      · rw [Isogeny.map_pullback, CoordinatePullback.map_of_X,
          Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangeIsogeny_pullback,
          Isogeny.variableChangePullback_apply, Isogeny.variableChangePullback_apply,
          Affine.CoordinateRing.variableChangeEquiv_symm_of_X,
          Affine.CoordinateRing.variableChangeEquiv_symm_of_X]
        simp only [← hC₂_map, VariableChange.inv_def, VariableChange.map_u, VariableChange.map_r,
          map_add, map_mul, map_neg, map_pow, Units.val_inv_eq_inv_val, hu_coe,
          Affine.FunctionField.map_algebraMap_coordinateRing,
          Affine.CoordinateRing.map_algebraMap, Affine.CoordinateRing.map_of_X, map_inv₀]
      · rw [Isogeny.map_pullback, CoordinatePullback.map_root,
          Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangeIsogeny_pullback,
          Isogeny.variableChangePullback_apply, Isogeny.variableChangePullback_apply,
          Affine.CoordinateRing.variableChangeEquiv_symm_root,
          Affine.CoordinateRing.variableChangeEquiv_symm_root]
        simp only [← hC₂_map, VariableChange.inv_def, VariableChange.map_u, VariableChange.map_r,
          VariableChange.map_s, VariableChange.map_t, map_add, map_sub, map_mul, map_neg, map_pow,
          Units.val_inv_eq_inv_val, hu_coe,
          Affine.FunctionField.map_algebraMap_coordinateRing,
          Affine.CoordinateRing.map_algebraMap, Affine.CoordinateRing.map_of_X,
          Affine.CoordinateRing.map_root, map_inv₀]
    rw [hvc, hC_ℂ_comp]
  have hφ₀_deg : φ₀.degree = p := by
    have hdeg_map : (φ₀.map ι.toRingHom).degree = φ₀.degree := by
      rw [← Isogeny.Hom.degree_ofIsogeny, ← Isogeny.Hom.ofIsogeny_map,
        Isogeny.Hom.degree_map, Isogeny.Hom.degree_ofIsogeny]
    rw [← hdeg_map, hφ₀_map, hψℂ_deg]
  have hφ₀_quad : (Isogeny.Hom.ofIsogeny φ₀) ^ 2 - t • Isogeny.Hom.ofIsogeny φ₀ +
      (p : ℤ) • 1 = 0 := by
    apply Isogeny.Hom.map_injective ι.toRingHom
    have hring : (Isogeny.Hom.mapRingHom (W₁ := E₀.toAffine) ι.toRingHom)
        ((Isogeny.Hom.ofIsogeny φ₀) ^ 2 - t • Isogeny.Hom.ofIsogeny φ₀ + (p : ℤ) • 1) =
        (Isogeny.Hom.mapRingHom (W₁ := E₀.toAffine) ι.toRingHom) 0 := by
      rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero,
        Isogeny.Hom.mapRingHom_apply, Isogeny.Hom.ofIsogeny_map, hφ₀_map]
      exact hψℂ_quad
    simpa only [Isogeny.Hom.mapRingHom_apply] using hring
  -- Step 3g: Collect coefficients of `E₀` and rational-function pullback of `φ₀` into a finite
  -- extension `M / ℚ` inside `AlgebraicClosure ℚ`.
  obtain ⟨P₀, Q₀, R₀, U₀, hQ₀, hU₀, hX₀, hY₀⟩ :=
    exists_ratFunc_pullback_shortNF two_ne_zero E₀ hshort₀ φ₀
  let coeffs (A : (AlgebraicClosure ℚ)[X]) : Finset (AlgebraicClosure ℚ) :=
    A.support.image A.coeff
  let S : Finset (AlgebraicClosure ℚ) :=
    {E₀.a₄, E₀.a₆} ∪ coeffs P₀ ∪ coeffs Q₀ ∪ coeffs R₀ ∪ coeffs U₀
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ (S : Set _)
  have hM_fin : FiniteDimensional ℚ M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => IsAlgebraic.isIntegral
      (Algebra.IsAlgebraic.isAlgebraic x)
  have hmem_S : ∀ x ∈ S, x ∈ M := fun x hx => IntermediateField.subset_adjoin ℚ _ hx
  have ha4_mem : E₀.a₄ ∈ M := hmem_S _ (by simp [S])
  have ha6_mem : E₀.a₆ ∈ M := hmem_S _ (by simp [S])
  let E_M : WeierstrassCurve M := shortWeierstrass ⟨E₀.a₄, ha4_mem⟩ ⟨E₀.a₆, ha6_mem⟩
  have hE_M_short : E_M.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hE_M_map : E_M.map (algebraMap M (AlgebraicClosure ℚ)) = E₀ := by
    apply WeierstrassCurve.ext
    · simp [E_M]
    · simp [E_M]
    · simp [E_M]
    · rfl
    · rfl
  have hE_M_ell : E_M.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr fun h0 => E₀.isUnit_Δ.ne_zero ?_⟩
    rw [← hE_M_map, WeierstrassCurve.map_Δ, h0, map_zero]
  let liftPoly (A : (AlgebraicClosure ℚ)[X]) (hA : ∀ n, A.coeff n ∈ M) : M[X] :=
    ∑ n ∈ A.support, Polynomial.monomial n ⟨A.coeff n, hA n⟩
  have hlift_map : ∀ (A : (AlgebraicClosure ℚ)[X]) (hA : ∀ n, A.coeff n ∈ M),
      (liftPoly A hA).map (algebraMap M (AlgebraicClosure ℚ)) = A := by
    intro A hA
    dsimp only [liftPoly]
    rw [Polynomial.map_sum]
    conv_rhs => rw [A.as_sum_support]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.map_monomial]
    rfl
  have hcoeff_mem : ∀ (A : (AlgebraicClosure ℚ)[X]), coeffs A ⊆ S → ∀ n, A.coeff n ∈ M := by
    intro A hsub n
    by_cases hn : A.coeff n = 0
    · rw [hn]; exact M.zero_mem
    · exact hmem_S _ (hsub (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hn)))
  let P_M : M[X] := liftPoly P₀ (hcoeff_mem P₀ (by intro x hx; simp [S, hx]))
  let Q_M : M[X] := liftPoly Q₀ (hcoeff_mem Q₀ (by intro x hx; simp [S, hx]))
  let R_M : M[X] := liftPoly R₀ (hcoeff_mem R₀ (by intro x hx; simp [S, hx]))
  let U_M : M[X] := liftPoly U₀ (hcoeff_mem U₀ (by intro x hx; simp [S, hx]))
  have hPM_map : P_M.map (algebraMap M (AlgebraicClosure ℚ)) = P₀ := hlift_map P₀ _
  have hQM_map : Q_M.map (algebraMap M (AlgebraicClosure ℚ)) = Q₀ := hlift_map Q₀ _
  have hRM_map : R_M.map (algebraMap M (AlgebraicClosure ℚ)) = R₀ := hlift_map R₀ _
  have hUM_map : U_M.map (algebraMap M (AlgebraicClosure ℚ)) = U₀ := hlift_map U₀ _
  have hQM_ne : Q_M ≠ 0 := fun h0 => hQ₀ (by rw [← hQM_map, h0, Polynomial.map_zero])
  obtain ⟨φ_M, hφM_deg, hφM_quad⟩ := descent_isogeny_from_poly E_M E₀ hE_M_map φ₀ p t
    hφ₀_deg hφ₀_quad P_M Q_M R_M U_M hQM_ne
    (by rwa [hPM_map, hQM_map]) (by rwa [hRM_map, hUM_map])
  exact ⟨M, hM_fin, E_M, hE_M_ell, hE_M_short, φ_M, hφM_deg, hφM_quad⟩

end NumberFieldDescent

end Papers.arxiv_2208_01634
