module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Finitely Repeated
   Adversarial Quantum Hypothesis Testing", arXiv:2212.02314 (v1),
   https://arxiv.org/abs/2212.02314. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02314.LocalRobustness

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Analysis.Matrix.TransientGrowth.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef

/-!
# Error Bounds Under Separable Locally Robust Attacks

Finite-sample noncommuting quantum Chernoff bounds (Audenaert et al. 2007) and the repaired
commuting asymptotic distributionally robust Sanov error exponent for Section 3 of Yinan Hu and
Quanyan Zhu, *Finitely Repeated Adversarial Quantum Hypothesis Testing* (`arXiv:2212.02314v1`),
proved under standard Lean axioms.

## Main declarations

- `re_trace_helstrom_error_le_rpow_mul_rpow`, `weighted_helstrom_error_le_rpow`: Audenaert's
  operator-monotone trace inequality bounding weighted Helstrom error by `Tr(A^{1 - s} B^s)`.
- `falseAlarmRate_helstromProj_le_rpow`, `untainted_missRate_helstromProj_le_rpow`,
  `missRate_piKronecker_le_of_smul_le`, `le_one_add_div_smul_of_isLocallyRobust`: finite-`n`
  exponential error bounds for arbitrary (possibly noncommuting) states.
- `sanovMissRegion`, `adversarialSanovEReal`, `adversarialSanovExponent`: single-letter Sanov
  miss-decision region `{ν : S(ν ‖ ρ₀) ≤ S(ν ‖ ρ₁)}` and Wasserstein-ball distributionally robust
  Sanov exponent `inf_{W₁(ρ₁', ρ₁) ≤ ε, ν ∈ sanovMissRegion ρ₁ ρ₀} S(ν ‖ ρ₁')`.
- `eventually_missRate_piKronecker_le_exp_of_wasserstein_le`,
  `eventually_missRate_piKronecker_le_exp_adversarialSanov`,
  `eventually_missRate_le_exp_adversarialSanov`, `eventually_inv_mul_log_missRate_le`: uniform
  asymptotic worst-case miss-rate bound under commuting `ρ₁, ρ₀` and `(1 / n) * log (τ n) → 0`.

## Source correspondence

- Section 3, Theorem 1 (`MAIN_IFAC_draft.tex`, lines 448–493): Audenaert quantum Chernoff bounds
  and commuting distributionally robust Sanov bounds.

## Formalization Notes

- In `arXiv:2212.02314v1` (`MAIN_IFAC_draft.tex`, lines 448–493), the literal set
  `R = {ρ̂^{(n)} ∈ S^{⊗ n} : ρ̂^{(n)} - τ(n) ρ₀^{⊗ n} = Π₁^{n*}}` in Eq. (20) (line 451) conflates
  an operator identity with the miss-decision region, and Eq. (24) (lines 485–491) treats
  independent site distortions `⨂_{i=1}^n α_{(i)}` as i.i.d. `ρ₁'^{* ⊗ n}` without commuting
  pinching. Here `sanovMissRegion` and `adversarialSanovExponent` formulate the single-letter
  Sanov miss region, and `eventually_missRate_le_exp_adversarialSanov` proves the uniform bound
  across arbitrary locally robust channel sequences `(E_i)` under `Commute ρ₁ ρ₀` and
  `(1 / n) * log (τ n) → 0` (see `README.md#formalization-notes` and `Errata.lean`).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder Kronecker InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_02314

section FunctionalCalculusHelpers

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
private lemma unitary_conj_sub (U X Y : Matrix m m 𝕜) :
    U * X * Uᴴ - U * Y * Uᴴ = U * (X - Y) * Uᴴ := by rw [← sub_mul, ← mul_sub]

private lemma unitary_conj_mul (U : Matrix.unitaryGroup m 𝕜) (X Y : Matrix m m 𝕜) :
    (U.1 * X * U.1ᴴ) * (U.1 * Y * U.1ᴴ) = U.1 * (X * Y) * U.1ᴴ := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  calc (U.1 * X * U.1ᴴ) * (U.1 * Y * U.1ᴴ)
      = U.1 * X * (U.1ᴴ * U.1) * Y * U.1ᴴ := by simp only [Matrix.mul_assoc]
    _ = U.1 * (X * Y) * U.1ᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

omit [Fintype m] in
private lemma isHermitian_diagonal_real (d : m → ℝ) :
    (Matrix.diagonal fun j ↦ (d j : 𝕜)).IsHermitian := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

private lemma aeval_diagonal_real (d : m → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (Matrix.diagonal fun j ↦ (d j : 𝕜)) p =
      Matrix.diagonal fun j ↦ ((p.eval (d j) : ℝ) : 𝕜) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, ihp, ihq]; ext i j; by_cases h : i = j <;> simp [h]
  | monomial k a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.diagonal_pow]
      ext i j; by_cases h : i = j <;> simp [h, RCLike.real_smul_eq_coe_mul]

private lemma cfc_eq_aeval_interpolate {A : Matrix m m 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (s : Finset ℝ) (hs : ∀ t ∈ spectrum ℝ A, t ∈ s) :
    cfc f A = Polynomial.aeval A (Lagrange.interpolate s id f) := by
  rw [← cfc_polynomial _ A hA.isSelfAdjoint]
  exact cfc_congr fun t ht ↦
    (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hs t ht)).symm

private lemma cfc_diagonal_real (d : m → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun j ↦ (d j : 𝕜)) = Matrix.diagonal fun j ↦ (f (d j) : 𝕜) := by
  classical
  let D : Matrix m m 𝕜 := Matrix.diagonal fun j ↦ (d j : 𝕜)
  set s : Finset ℝ := Finset.univ.image d ∪ D.finite_real_spectrum.toFinset
  have hq : ∀ t ∈ s, (Lagrange.interpolate s id f).eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  change cfc f D = _
  rw [cfc_eq_aeval_interpolate (isHermitian_diagonal_real d) f s fun t ht ↦
      Finset.mem_union_right _ (D.finite_real_spectrum.mem_toFinset.mpr ht),
    aeval_diagonal_real d]
  exact congrArg Matrix.diagonal (funext fun j ↦ by rw [hq (d j) (by simp [s])])

private lemma cfc_unitary_conj (U : Matrix.unitaryGroup m 𝕜) {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) : cfc f (U.1 * A * U.1ᴴ) = U.1 * cfc f A * U.1ᴴ := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hUU' : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hB : (U.1 * A * U.1ᴴ).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hinter : (U.1 * A * U.1ᴴ) * U.1 = U.1 * A := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]
  calc cfc f (U.1 * A * U.1ᴴ)
      = cfc f (U.1 * A * U.1ᴴ) * (U.1 * U.1ᴴ) := by rw [hUU', Matrix.mul_one]
    _ = (cfc f (U.1 * A * U.1ᴴ) * U.1) * U.1ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = U.1 * cfc f A * U.1ᴴ := by rw [hB.cfc_mul_eq_mul_cfc hA hinter f]

private lemma toComplex_cfc {A : Matrix m m 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).toComplex = cfc f A.toComplex := by
  classical
  have hAc : A.toComplex.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.toComplex_conjTranspose, hA.eq]
  set s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ A.toComplex.finite_real_spectrum.toFinset
  rw [cfc_eq_aeval_interpolate hA f s fun t ht ↦ by simp [s, ht],
    cfc_eq_aeval_interpolate hAc f s fun t ht ↦ by simp [s, ht]]
  induction Lagrange.interpolate s id f using Polynomial.induction_on' with
  | add p r ihp ihr => rw [map_add, map_add, Matrix.toComplex_add, ihp, ihr]
  | monomial k a =>
      have hpow : ∀ r : ℕ, (A ^ r).toComplex = A.toComplex ^ r := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ihr => rw [pow_succ, Matrix.toComplex_mul, ihr, pow_succ]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := ℂ),
        Matrix.toComplex_smul_real, hpow k]
      rfl

omit [Fintype m] [DecidableEq m] in
private lemma posSemidef_toComplex [Finite m] {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    A.toComplex.PosSemidef := by
  have : Fintype m := Fintype.ofFinite m; classical
  set S : Matrix m m 𝕜 := cfc Real.sqrt A
  have hS : S.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hSS : Sᴴ * S = A := by
    rw [hS.eq, ← cfc_mul Real.sqrt Real.sqrt A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
      show cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) A = cfc (fun t : ℝ ↦ t) A from
        cfc_congr fun t ht ↦ Real.mul_self_sqrt
          ((StarOrderedRing.nonneg_iff_spectrum_nonneg _ hA.isHermitian.isSelfAdjoint).mp
            hA.nonneg t ht), cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  rw [show A.toComplex = S.toComplexᴴ * S.toComplex by
    rw [← hSS, Matrix.toComplex_mul, Matrix.toComplex_conjTranspose]]
  exact Matrix.posSemidef_conjTranspose_mul_self S.toComplex

omit [Fintype m] [DecidableEq m] in
private lemma posSemidef_of_toComplex [Finite m] {A : Matrix m m 𝕜} (hAherm : A.IsHermitian)
    (hAc : A.toComplex.PosSemidef) : A.PosSemidef := by
  have : Fintype m := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hAherm fun x ↦ ?_
  let xc : m → ℂ := fun i ↦ (RCLike.re (x i) : ℂ) + (RCLike.im (x i) : ℂ) * Complex.I
  have h0 := (Complex.nonneg_iff.mp (hAc.dotProduct_mulVec_nonneg xc)).1
  have hre_eq : (star xc ⬝ᵥ A.toComplex *ᵥ xc).re = RCLike.re (star x ⬝ᵥ A *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, map_sum, Matrix.toComplex_apply,
      Pi.star_apply, xc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs1 : (∑ j : m, ((RCLike.re (A i j) : ℂ) + (RCLike.im (A i j) : ℂ) * Complex.I) *
        ((RCLike.re (x j) : ℂ) + (RCLike.im (x j) : ℂ) * Complex.I)).re =
        ∑ j : m, RCLike.re (A i j * x j) := by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.mul_re]
    have hs2 : (∑ j : m, ((RCLike.re (A i j) : ℂ) + (RCLike.im (A i j) : ℂ) * Complex.I) *
        ((RCLike.re (x j) : ℂ) + (RCLike.im (x j) : ℂ) * Complex.I)).im =
        ∑ j : m, RCLike.im (A i j * x j) := by
      rw [Complex.im_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.mul_im]
    rw [Complex.mul_re, RCLike.mul_re, hs1, hs2,
      show (star ((RCLike.re (x i) : ℂ) + (RCLike.im (x i) : ℂ) * Complex.I)).re =
        RCLike.re (star (x i)) by simp [RCLike.star_def],
      show (star ((RCLike.re (x i) : ℂ) + (RCLike.im (x i) : ℂ) * Complex.I)).im =
        RCLike.im (star (x i)) by simp [RCLike.star_def], map_sum, map_sum]
  rw [hre_eq] at h0
  exact RCLike.nonneg_iff.mpr ⟨h0, hAherm.im_star_dotProduct_mulVec_self x⟩

private lemma posSemidef_cfc_rpow {A : Matrix m m 𝕜} (hA : A.PosSemidef) (r : ℝ) :
    (cfc (fun t : ℝ ↦ t ^ r) A).PosSemidef :=
  Matrix.posSemidef_cfc_of_nonneg fun t ht ↦ Real.rpow_nonneg
    ((StarOrderedRing.nonneg_iff_spectrum_nonneg _ hA.isHermitian.isSelfAdjoint).mp
      hA.nonneg t ht) r

private lemma cfc_rpow_le_cfc_rpow {A C : Matrix m m 𝕜} (hA : A.PosSemidef) (hAC : A ≤ C)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    cfc (fun t : ℝ ↦ t ^ r) A ≤ cfc (fun t : ℝ ↦ t ^ r) C := by
  have hCA : (C - A).PosSemidef := Matrix.le_iff.mp hAC
  have hC : C.PosSemidef := by simpa only [add_sub_cancel] using hA.add hCA
  have hAc : (0 : Matrix m m ℂ) ≤ A.toComplex :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_toComplex hA)
  have hCc : (0 : Matrix m m ℂ) ≤ C.toComplex :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_toComplex hC)
  have hAC_c : A.toComplex ≤ C.toComplex := by
    rw [Matrix.le_iff, ← Matrix.toComplex_sub]; exact posSemidef_toComplex hCA
  have hrpow := CFC.rpow_le_rpow (A := Matrix m m ℂ) hr hAC_c
  rw [CFC.rpow_eq_cfc_real hAc, CFC.rpow_eq_cfc_real hCc, ← toComplex_cfc hA.isHermitian,
    ← toComplex_cfc hC.isHermitian, Matrix.le_iff, ← Matrix.toComplex_sub] at hrpow
  exact Matrix.le_iff.mpr (posSemidef_of_toComplex
    ((posSemidef_cfc_rpow hC r).isHermitian.sub (posSemidef_cfc_rpow hA r).isHermitian) hrpow)

private lemma cfc_rpow_one_sub_mul_cfc_rpow {A : Matrix m m 𝕜} (hA : A.PosSemidef)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    cfc (fun t : ℝ ↦ t ^ (1 - s)) A * cfc (fun t : ℝ ↦ t ^ s) A = A := by
  rw [← cfc_mul (fun t : ℝ ↦ t ^ (1 - s)) (fun t : ℝ ↦ t ^ s) A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  have heq : cfc (fun t : ℝ ↦ t ^ (1 - s) * t ^ s) A = cfc (fun t : ℝ ↦ t) A :=
    cfc_congr fun t ht ↦ by
      rcases eq_or_lt_of_le ((StarOrderedRing.nonneg_iff_spectrum_nonneg _
          hA.isHermitian.isSelfAdjoint).mp hA.nonneg t ht) with rfl | ht_pos
      · rw [Real.zero_rpow (by linarith [hs.2]), zero_mul]
      · rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
  rw [heq, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]

end FunctionalCalculusHelpers

section AudenaertChernoff

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Audenaert's quantum Chernoff trace inequality: for positive semidefinite matrices `A, B` and
`s ∈ (0, 1)`, `Re Tr((1 - helstromProj 1 A B) * A) + Re Tr(helstromProj 1 A B * B) ≤
Re Tr(cfc (fun t ↦ t ^ (1 - s)) A * cfc (fun t ↦ t ^ s) B)`. -/
theorem re_trace_helstrom_error_le_rpow_mul_rpow {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    RCLike.re ((1 - helstromProj 1 A B) * A).trace +
      RCLike.re (helstromProj 1 A B * B).trace ≤
        RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 - s)) A * cfc (fun t : ℝ ↦ t ^ s) B).trace := by
  set P : Matrix m m 𝕜 := helstromProj 1 A B; set Δ : Matrix m m 𝕜 := A - B
  have hΔ : Δ.IsHermitian := hA.isHermitian.sub hB.isHermitian
  set Tpos : Matrix m m 𝕜 := cfc (fun t : ℝ ↦ max t 0) Δ
  set Tneg : Matrix m m 𝕜 := cfc (fun t : ℝ ↦ max (-t) 0) Δ
  have hTpos : Tpos.PosSemidef := Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right t 0
  have hTneg : Tneg.PosSemidef := Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right (-t) 0
  have hPΔ : P * Δ = Tpos := by
    dsimp only [P, Tpos]
    rw [helstromProj_def, show A - (1 : ℝ) • B = Δ by simp [Δ], hΔ.cfc_mul]
    exact cfc_congr fun t _ ↦ by
      by_cases ht : 0 < t
      · simp [ht, max_eq_left ht.le]
      · simp [ht, max_eq_right (le_of_not_gt ht)]
  have hΔ_split : Δ = Tpos - Tneg := by
    dsimp only [Tpos, Tneg]
    rw [← cfc_sub _ _ Δ (Δ.finite_real_spectrum.continuousOn _)
      (Δ.finite_real_spectrum.continuousOn _),
      show cfc (fun t : ℝ ↦ max t 0 - max (-t) 0) Δ = cfc (fun t : ℝ ↦ t) Δ from
        cfc_congr fun t _ ↦ by
          by_cases ht : 0 ≤ t
          · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
          · have hlt := lt_of_not_ge ht
            rw [max_eq_right hlt.le, max_eq_left (neg_nonneg.mpr hlt.le), zero_sub, neg_neg],
      cfc_id' ℝ Δ hΔ.isSelfAdjoint]
  have herr_eq : (1 - P) * A + P * B = A - Tpos := by
    calc (1 - P) * A + P * B = A - P * Δ := by dsimp only [Δ]; noncomm_ring
      _ = A - Tpos := by rw [hPΔ]
  set C : Matrix m m 𝕜 := B + Tpos; have hC : C.PosSemidef := hB.add hTpos
  have hAC : A ≤ C := Matrix.le_iff.mpr (by
    rw [show C - A = Tneg by
      calc C - A = B + Tpos - (Δ + B) := by dsimp only [C, Δ]; abel
        _ = Tneg := by rw [hΔ_split]; abel]; exact hTneg)
  have hBC : B ≤ C := Matrix.le_iff.mpr (by simpa [C] using hTpos)
  have hs1 : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hs0 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have htr1 := (posSemidef_cfc_rpow hA (1 - s)).re_trace_mul_nonneg
    (Matrix.le_iff.mp (cfc_rpow_le_cfc_rpow hA hAC hs0))
  have htr2 := (Matrix.le_iff.mp (cfc_rpow_le_cfc_rpow hA hAC hs1)).re_trace_mul_nonneg
    (Matrix.le_iff.mp (cfc_rpow_le_cfc_rpow hB hBC hs0))
  have htr3 := (Matrix.le_iff.mp (cfc_rpow_le_cfc_rpow hB hBC hs1)).re_trace_mul_nonneg
    (posSemidef_cfc_rpow hB s)
  let f1 : ℝ → ℝ := fun t ↦ t ^ (1 - s); let f2 : ℝ → ℝ := fun t ↦ t ^ s
  have htele : cfc f1 A * cfc f2 B - ((1 - P) * A + P * B) =
      cfc f1 A * (cfc f2 C - cfc f2 A) + (cfc f1 C - cfc f1 A) * (cfc f2 C - cfc f2 B) +
        (cfc f1 C - cfc f1 B) * cfc f2 B := by
    rw [herr_eq]
    calc cfc f1 A * cfc f2 B - (A - Tpos)
        = cfc f1 A * cfc f2 B -
            (cfc f1 A * cfc f2 A - (cfc f1 C * cfc f2 C - cfc f1 B * cfc f2 B)) := by
          dsimp only [f1, f2]
          rw [cfc_rpow_one_sub_mul_cfc_rpow hA hs, cfc_rpow_one_sub_mul_cfc_rpow hB hs,
            cfc_rpow_one_sub_mul_cfc_rpow hC hs]
          dsimp only [C]; abel
      _ = _ := by noncomm_ring
  have hdiff : 0 ≤ RCLike.re (cfc f1 A * cfc f2 B - ((1 - P) * A + P * B)).trace := by
    rw [htele, Matrix.trace_add, Matrix.trace_add, map_add, map_add]; linarith
  rw [Matrix.trace_sub, Matrix.trace_add, map_sub, map_add] at hdiff; linarith

private lemma cfc_rpow_smul_pos {τ : ℝ} (hτ : 0 < τ) {B : Matrix m m 𝕜} (hB : B.PosSemidef)
    (s : ℝ) : cfc (fun t : ℝ ↦ t ^ s) (τ • B) = (τ ^ s) • cfc (fun t : ℝ ↦ t ^ s) B := by
  let U := hB.isHermitian.eigenvectorUnitary; let d := hB.isHermitian.eigenvalues
  have hspec : B = U.1 * Matrix.diagonal (fun j ↦ (d j : 𝕜)) * U.1ᴴ :=
    hB.isHermitian.spectral_theorem
  have hτB : τ • B = U.1 * Matrix.diagonal (fun j ↦ ((τ * d j : ℝ) : 𝕜)) * U.1ᴴ := by
    rw [hspec, ← smul_mul_assoc, ← mul_smul_comm]; congr 2
    ext i j; by_cases h : i = j <;> simp [h, RCLike.real_smul_eq_coe_mul]
  rw [hτB, cfc_unitary_conj U (isHermitian_diagonal_real _), cfc_diagonal_real]
  conv_rhs => rw [hspec, cfc_unitary_conj U (isHermitian_diagonal_real _), cfc_diagonal_real,
    ← smul_mul_assoc, ← mul_smul_comm]
  congr 2; ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    rw [Real.mul_rpow hτ.le (hB.eigenvalues_nonneg i), RCLike.ofReal_mul]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Weighted Helstrom–Audenaert error bound: for `τ > 0`, positive semidefinite `σ₁, σ₀`, and
`s ∈ (0, 1)`, `Re Tr((1 - helstromProj τ σ₁ σ₀) * σ₁) + τ * Re Tr(helstromProj τ σ₁ σ₀ * σ₀) ≤
τ ^ s * Re Tr(cfc (fun t ↦ t ^ (1 - s)) σ₁ * cfc (fun t ↦ t ^ s) σ₀)`. -/
theorem weighted_helstrom_error_le_rpow {τ : ℝ} (hτ : 0 < τ) {σ₁ σ₀ : Matrix m m 𝕜}
    (hσ₁ : σ₁.PosSemidef) (hσ₀ : σ₀.PosSemidef) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    RCLike.re ((1 - helstromProj τ σ₁ σ₀) * σ₁).trace +
      τ * RCLike.re (helstromProj τ σ₁ σ₀ * σ₀).trace ≤
        τ ^ s *
          RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 - s)) σ₁ * cfc (fun t : ℝ ↦ t ^ s) σ₀).trace := by
  have h := re_trace_helstrom_error_le_rpow_mul_rpow hσ₁ (hσ₀.smul hτ.le) hs
  have hproj : helstromProj 1 σ₁ (τ • σ₀) = helstromProj τ σ₁ σ₀ := by simp [helstromProj_def]
  rwa [hproj, mul_smul_comm, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    cfc_rpow_smul_pos hτ hσ₀ s, mul_smul_comm, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul] at h

omit [Fintype m] in
private lemma piKronecker_diagonal_real {n : ℕ} (d : Fin n → m → ℝ) :
    Matrix.piKronecker (fun i : Fin n ↦ Matrix.diagonal fun j : m ↦ (d i j : 𝕜)) =
      Matrix.diagonal fun ω : Fin n → m ↦ ((∏ i : Fin n, d i (ω i) : ℝ) : 𝕜) := by
  classical
  ext σ τ; by_cases h : σ = τ
  · subst h; simp [Matrix.piKronecker_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h, Matrix.piKronecker_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

private lemma unitaryGroup_piKronecker {n : ℕ} (U : Fin n → Matrix.unitaryGroup m 𝕜) :
    Matrix.piKronecker (fun i : Fin n ↦ (U i).1) ∈ Matrix.unitaryGroup (Fin n → m) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul, show (fun i : Fin n ↦ (U i).1 * (U i).1ᴴ) = fun _ ↦ 1 from funext
      fun i ↦ by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self (U i),
    Matrix.piKronecker_one]

private lemma cfc_rpow_piKronecker {n : ℕ} {M : Fin n → Matrix m m 𝕜}
    (hM : ∀ i, (M i).PosSemidef) (r : ℝ) :
    cfc (fun t : ℝ ↦ t ^ r) (Matrix.piKronecker M) =
      Matrix.piKronecker fun i ↦ cfc (fun t : ℝ ↦ t ^ r) (M i) := by
  let U : Fin n → Matrix.unitaryGroup m 𝕜 := fun i ↦ (hM i).isHermitian.eigenvectorUnitary
  let d : Fin n → m → ℝ := fun i ↦ (hM i).isHermitian.eigenvalues
  have hspec (i : Fin n) : M i = (U i).1 * Matrix.diagonal (fun j ↦ (d i j : 𝕜)) * (U i).1ᴴ :=
    (hM i).isHermitian.spectral_theorem
  let Un : Matrix.unitaryGroup (Fin n → m) 𝕜 :=
    ⟨Matrix.piKronecker fun i ↦ (U i).1, unitaryGroup_piKronecker U⟩
  have hM_prod : Matrix.piKronecker M =
      Un.1 * Matrix.diagonal (fun ω : Fin n → m ↦ ((∏ i, d i (ω i) : ℝ) : 𝕜)) * Un.1ᴴ := by
    rw [congrArg Matrix.piKronecker (funext hspec), ← Matrix.piKronecker_mul,
      ← Matrix.piKronecker_mul, ← Matrix.piKronecker_conjTranspose, piKronecker_diagonal_real]
  rw [hM_prod, cfc_unitary_conj Un (isHermitian_diagonal_real _) (fun t : ℝ ↦ t ^ r),
    cfc_diagonal_real, show (fun ω : Fin n → m ↦ (((∏ i, d i (ω i)) ^ r : ℝ) : 𝕜)) =
      fun ω : Fin n → m ↦ ((∏ i, d i (ω i) ^ r : ℝ) : 𝕜) from funext fun ω ↦ by
        rw [← Real.finsetProd_rpow _ _ fun i _ ↦ (hM i).eigenvalues_nonneg (ω i)],
    ← piKronecker_diagonal_real (fun i j ↦ d i j ^ r)]
  change (Matrix.piKronecker fun i ↦ (U i).1) *
      (Matrix.piKronecker fun i ↦ Matrix.diagonal fun j ↦ ((d i j ^ r : ℝ) : 𝕜)) *
      (Matrix.piKronecker fun i ↦ (U i).1)ᴴ = _
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  exact congrArg Matrix.piKronecker (funext fun i ↦ by
    rw [hspec i, cfc_unitary_conj (U i) (isHermitian_diagonal_real _) (fun t : ℝ ↦ t ^ r),
      cfc_diagonal_real])

private lemma re_trace_cfc_rpow_tensorState (n : ℕ) {ρ₁ ρ₀ : Matrix m m 𝕜}
    (hρ₁ : ρ₁.PosSemidef) (hρ₀ : ρ₀.PosSemidef) (s : ℝ) :
    RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 - s)) (tensorState n ρ₁) *
      cfc (fun t : ℝ ↦ t ^ s) (tensorState n ρ₀)).trace =
      (RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 - s)) ρ₁ *
        cfc (fun t : ℝ ↦ t ^ s) ρ₀).trace) ^ n := by
  rw [tensorState_def, tensorState_def, cfc_rpow_piKronecker (fun _ ↦ hρ₁) (1 - s),
    cfc_rpow_piKronecker (fun _ ↦ hρ₀) s, Matrix.piKronecker_mul, Matrix.trace_piKronecker,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let t : 𝕜 := (cfc (fun x : ℝ ↦ x ^ (1 - s)) ρ₁ * cfc (fun x : ℝ ↦ x ^ s) ρ₀).trace
  have hreal : t = ((RCLike.re t : ℝ) : 𝕜) := by
    dsimp only [t]; rw [hρ₁.isHermitian.trace_cfc_mul_cfc hρ₀.isHermitian]; simp
  calc RCLike.re (t ^ n) = RCLike.re (((RCLike.re t : ℝ) : 𝕜) ^ n) := by conv_lhs => rw [hreal]
    _ = (RCLike.re t) ^ n := by rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

omit [DecidableEq m] in
private lemma isDensityMatrix_piKronecker {n : ℕ} {α : Fin n → Matrix m m 𝕜}
    (hα : ∀ i, (α i).IsDensityMatrix) : (Matrix.piKronecker α).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.piKronecker fun i ↦ (hα i).posSemidef, by
    rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun i _ ↦ (hα i).trace⟩

/-- Multi-copy false-alarm exponential upper bound for the Helstrom projector (valid for
arbitrary, possibly noncommuting density matrices `ρ₁, ρ₀`). -/
theorem falseAlarmRate_helstromProj_le_rpow (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hρ₁ : ρ₁.IsDensityMatrix) (hρ₀ : ρ₀.IsDensityMatrix)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    falseAlarmRate (helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)) (tensorState n ρ₀) ≤
      τ ^ (s - 1) * (RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 - s)) ρ₁ *
        cfc (fun t : ℝ ↦ t ^ s) ρ₀).trace) ^ n := by
  set P := helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)
  have h1P : (1 - P).PosSemidef := (Matrix.isEffect_iff.mp (isEffect_helstromProj _ _ _)).2
  have hmiss := h1P.re_trace_mul_nonneg (IsDensityMatrix.tensorState n hρ₁).posSemidef
  have hw := weighted_helstrom_error_le_rpow hτ (IsDensityMatrix.tensorState n hρ₁).posSemidef
    (IsDensityMatrix.tensorState n hρ₀).posSemidef hs
  rw [re_trace_cfc_rpow_tensorState n hρ₁.posSemidef hρ₀.posSemidef s] at hw
  have hmul : τ * falseAlarmRate P (tensorState n ρ₀) ≤
      τ ^ s * (RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 - s)) ρ₁ *
        cfc (fun t : ℝ ↦ t ^ s) ρ₀).trace) ^ n := by rw [falseAlarmRate_def]; linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hτ.le)
  rw [inv_mul_cancel_left₀ hτ.ne', ← mul_assoc,
    show τ⁻¹ * τ ^ s = τ ^ (s - 1) by
      rw [Real.rpow_sub hτ, Real.rpow_one, div_eq_inv_mul]] at hdiv
  exact hdiv

/-- Untainted multi-copy miss-rate exponential upper bound for the Helstrom projector (valid for
arbitrary, possibly noncommuting density matrices `ρ₁, ρ₀`). -/
theorem untainted_missRate_helstromProj_le_rpow (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hρ₁ : ρ₁.IsDensityMatrix) (hρ₀ : ρ₀.IsDensityMatrix)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 - detectionRate (helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)) (tensorState n ρ₁) ≤
      τ ^ s * (RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 - s)) ρ₁ *
        cfc (fun t : ℝ ↦ t ^ s) ρ₀).trace) ^ n := by
  set P := helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)
  have hP : P.PosSemidef := (Matrix.isEffect_iff.mp (isEffect_helstromProj _ _ _)).1
  have hfa := mul_nonneg hτ.le
    (hP.re_trace_mul_nonneg (IsDensityMatrix.tensorState n hρ₀).posSemidef)
  have hw := weighted_helstrom_error_le_rpow hτ (IsDensityMatrix.tensorState n hρ₁).posSemidef
    (IsDensityMatrix.tensorState n hρ₀).posSemidef hs
  rw [re_trace_cfc_rpow_tensorState n hρ₁.posSemidef hρ₀.posSemidef s] at hw
  rw [one_sub_detectionRate_eq (IsDensityMatrix.tensorState n hρ₁)]; linarith

omit [Fintype m] [DecidableEq m] in
private lemma piKronecker_le_piKronecker [Finite m] {ι : Type*} [Fintype ι]
    {M N : ι → Matrix m m 𝕜} (hM : ∀ i, (M i).PosSemidef) (hMN : ∀ i, M i ≤ N i) :
    Matrix.piKronecker M ≤ Matrix.piKronecker N := by
  classical
  have hN : ∀ i, (N i).PosSemidef := fun i ↦ by
    simpa only [add_sub_cancel] using (hM i).add (Matrix.le_iff.mp (hMN i))
  rw [Matrix.le_iff]
  induction hk : Fintype.card ι generalizing ι with
  | zero =>
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
      rw [show Matrix.piKronecker N = Matrix.piKronecker M by
        ext σ τ; simp [Matrix.piKronecker_apply], sub_self]
      exact Matrix.PosSemidef.zero
  | succ k ih =>
      obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      rw [← Matrix.posSemidef_sitePerm_iff i₀, Matrix.sitePerm_sub,
        Matrix.sitePerm_piKronecker, Matrix.sitePerm_piKronecker]
      set M' := Matrix.piKronecker fun j : {j : ι // j ≠ i₀} ↦ M j.1
      set N' := Matrix.piKronecker fun j : {j : ι // j ≠ i₀} ↦ N j.1
      rw [show N' ⊗ₖ N i₀ - M' ⊗ₖ M i₀ = (N' - M') ⊗ₖ N i₀ + M' ⊗ₖ (N i₀ - M i₀) by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring]
      have hih : (N' - M').PosSemidef := ih (fun j ↦ hM j.1) (fun j ↦ hMN j.1)
        (fun j ↦ hN j.1) (by rw [Fintype.card_subtype_compl, hk]; simp)
      exact (hih.kronecker (hN i₀)).add
        ((Matrix.PosSemidef.piKronecker fun j : {j : ι // j ≠ i₀} ↦ hM j.1).kronecker
          (Matrix.le_iff.mp (hMN i₀)))

/-- Noncommuting multi-copy adversarial miss-rate bound under sitewise Loewner domination
`α i ≤ μ • ρ₁`. -/
theorem missRate_piKronecker_le_of_smul_le {n : ℕ} {τ μ : ℝ} (hτ : 0 < τ) (hμ : 0 ≤ μ)
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hρ₁ : ρ₁.IsDensityMatrix) (hρ₀ : ρ₀.IsDensityMatrix)
    {α : Fin n → Matrix m m 𝕜} (hα : ∀ i, (α i).IsDensityMatrix)
    (hdom : ∀ i, α i ≤ μ • ρ₁) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 - detectionRate (helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀))
      (Matrix.piKronecker α) ≤
      μ ^ n * τ ^ s * (RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 - s)) ρ₁ *
        cfc (fun t : ℝ ↦ t ^ s) ρ₀).trace) ^ n := by
  set P := helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)
  have h1P : (1 - P).PosSemidef := (Matrix.isEffect_iff.mp (isEffect_helstromProj _ _ _)).2
  have hprod_le : Matrix.piKronecker α ≤ (μ ^ n) • tensorState n ρ₁ := by
    rw [show (μ ^ n) • tensorState n ρ₁ = Matrix.piKronecker (fun _ : Fin n ↦ μ • ρ₁) by
      ext σ τ'
      simp [tensorState_def, Matrix.piKronecker_apply, RCLike.real_smul_eq_coe_mul,
        Finset.prod_mul_distrib]]
    exact piKronecker_le_piKronecker (fun i ↦ (hα i).posSemidef) hdom
  have htr_mono := h1P.re_trace_mul_nonneg (Matrix.le_iff.mp hprod_le)
  rw [mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, map_sub,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul] at htr_mono
  have hunt := untainted_missRate_helstromProj_le_rpow n hτ hρ₁ hρ₀ hs
  rw [one_sub_detectionRate_eq (IsDensityMatrix.tensorState n hρ₁)] at hunt
  rw [one_sub_detectionRate_eq (isDensityMatrix_piKronecker hα)]
  linarith [mul_le_mul_of_nonneg_left hunt (pow_nonneg hμ n)]

/-- Concrete Loewner domination from diamond-norm local robustness: if `c • 1 ≤ ρ₁` (`0 < c`) and
`IsLocallyRobust ε E` (`0 ≤ ε`), then `E ρ₁ ≤ (1 + ε / c) • ρ₁`. -/
theorem le_one_add_div_smul_of_isLocallyRobust {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    {ρ₁ : Matrix m m 𝕜} (hρ₁ : ρ₁.IsDensityMatrix) (hcρ₁ : c • (1 : Matrix m m 𝕜) ≤ ρ₁)
    {E : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hE : IsLocallyRobust ε E)
    (hEρ₁ : (E ρ₁).IsDensityMatrix) : E ρ₁ ≤ (1 + ε / c) • ρ₁ := by
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal (n := m) (𝕜 := 𝕜)
  have _ : Nonempty m := hρ₁.nonempty
  have hsch : Matrix.schattenNorm 1 (E ρ₁ - ρ₁) ≤ ε := by
    simpa using (schattenNorm_one_sub_le_diamondNorm E LinearMap.id hρ₁).trans
      ((isLocallyRobust_def ε E).mp hE)
  have hop : ‖E ρ₁ - ρ₁‖ ≤ ε := (Matrix.l2_opNorm_le_schattenNorm zero_lt_one _).trans hsch
  have hΔ_herm : (E ρ₁ - ρ₁).IsHermitian := hEρ₁.isHermitian.sub hρ₁.isHermitian
  have hΔ_le_eps : E ρ₁ - ρ₁ ≤ ε • (1 : Matrix m m 𝕜) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    refine (le_algebraMap_iff_spectrum_le (ha := hΔ_herm.isSelfAdjoint)).mpr fun t ht ↦ ?_
    have hsp : |t| ≤ ‖E ρ₁ - ρ₁‖ := by
      simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht
    exact (le_abs_self t).trans (hsp.trans hop)
  have heps_le : ε • (1 : Matrix m m 𝕜) ≤ (ε / c) • ρ₁ := by
    have h1 : (ε / c) • (c • (1 : Matrix m m 𝕜)) ≤ (ε / c) • ρ₁ := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hcρ₁).smul (div_nonneg hε hc.le)
    rwa [smul_smul, div_mul_cancel₀ _ hc.ne'] at h1
  have hsum := Matrix.le_iff.mp (hΔ_le_eps.trans heps_le)
  rwa [Matrix.le_iff, show (1 + ε / c) • ρ₁ - E ρ₁ = (ε / c) • ρ₁ - (E ρ₁ - ρ₁) by
    rw [add_smul, one_smul]; abel]

end AudenaertChernoff

section SimultaneousDiagonalization

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma exists_unitary_conj_diagonal_of_commute {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : Commute A B) :
    ∃ (U : Matrix.unitaryGroup m 𝕜) (r₁ r₀ : m → ℝ),
      A = U.1 * Matrix.diagonal (fun j ↦ (r₁ j : 𝕜)) * U.1ᴴ ∧
      B = U.1 * Matrix.diagonal (fun j ↦ (r₀ j : 𝕜)) * U.1ᴴ := by
  classical
  let S : Finset ℝ := Finset.univ.image hA.eigenvalues
  let G : Finset ℝ := ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |p.1 - p.2|
  let δ : ℝ := if hG : G.Nonempty then G.min' hG else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hG
    · obtain ⟨p, hp_mem, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem G hG)
      rw [← hp_eq]; exact abs_sub_pos.mpr (Finset.mem_filter.mp hp_mem).2
    · exact zero_lt_one
  have hδ_le : ∀ {x y : ℝ}, x ∈ S → y ∈ S → x ≠ y → δ ≤ |x - y| := by
    intro x y hx hy hne
    have hmem : |x - y| ∈ G := Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩
    dsimp only [δ]; split_ifs with hG
    · exact Finset.min'_le G _ hmem
    · exact False.elim (hG ⟨|x - y|, hmem⟩)
  let c : ℝ := (2 * ‖B‖ + 1) / δ; let M : Matrix m m 𝕜 := c • A + B
  have hM : M.IsHermitian := (hA.smul (IsSelfAdjoint.all c)).add hB
  let P : ℝ → Matrix m m 𝕜 := fun x ↦ cfc (({x} : Set ℝ).indicator (1 : ℝ → ℝ)) A
  have hAP (x : ℝ) : A * P x = x • P x := by
    dsimp only [P]; rw [hA.mul_cfc, ← cfc_const_mul x _ A (A.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun t _ ↦ by by_cases ht : t = x <;> simp [ht]
  have hPM (x : ℝ) : P x * M = M * P x := by
    dsimp only [M, P]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hA.cfc_mul_eq_mul_cfc hA rfl _,
      hA.cfc_mul_eq_mul_cfc hA hcomm.eq _]
  have hsumP : ∑ x ∈ S, P x = 1 := by
    have hsum_cfc : ∀ s : Finset ℝ,
        ∑ x ∈ s, P x = cfc (fun t : ℝ ↦ ∑ x ∈ s, ({x} : Set ℝ).indicator (1 : ℝ → ℝ) t) A := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact (cfc_zero ℝ A).symm
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih, ← cfc_add (hf := A.finite_real_spectrum.continuousOn _)
            (hg := A.finite_real_spectrum.continuousOn _)]
          exact cfc_congr fun t _ ↦ by simp [Finset.sum_insert ha]
    rw [hsum_cfc S, show cfc (fun t : ℝ ↦ ∑ x ∈ S, ({x} : Set ℝ).indicator (1 : ℝ → ℝ) t) A =
        cfc (fun _ : ℝ ↦ (1 : ℝ)) A from cfc_congr fun t ht ↦ by
      rw [hA.spectrum_real_eq_range_eigenvalues] at ht; obtain ⟨i, rfl⟩ := ht
      rw [Finset.sum_eq_single (hA.eigenvalues i) (fun b _ hb ↦ by simp [hb.symm])
        fun h ↦ False.elim (h (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]; simp,
      cfc_const_one ℝ A hA.isSelfAdjoint]
  have hbound (k : m) (x : ℝ) (hw0 : P x *ᵥ (hM.eigenvectorBasis k).ofLp ≠ 0) :
      |hM.eigenvalues k - c * x| ≤ ‖B‖ := by
    set v : m → 𝕜 := (hM.eigenvectorBasis k).ofLp; set w : m → 𝕜 := P x *ᵥ v
    have hMw : M *ᵥ w = hM.eigenvalues k • w := by
      calc M *ᵥ (P x *ᵥ v) = (M * P x) *ᵥ v := Matrix.mulVec_mulVec v M (P x)
        _ = P x *ᵥ (M *ᵥ v) := by rw [← hPM x, ← Matrix.mulVec_mulVec]
        _ = hM.eigenvalues k • w := by rw [hM.mulVec_eigenvectorBasis k, Matrix.mulVec_smul]
    have hAw : A *ᵥ w = x • w := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, hAP x, Matrix.smul_mulVec]
    have hBw : B *ᵥ w = ((hM.eigenvalues k - c * x : ℝ) : 𝕜) • w := by
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), show B = M - c • A by dsimp only [M]; abel,
        Matrix.sub_mulVec, Matrix.smul_mulVec, hMw, hAw, smul_smul, sub_smul]
    let wE : EuclideanSpace 𝕜 m := (EuclideanSpace.equiv m 𝕜).symm w
    have hwE_ne : wE ≠ 0 := fun h0 ↦ hw0 (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
    have hnormB : ‖(EuclideanSpace.equiv m 𝕜).symm (B *ᵥ wE.ofLp)‖ ≤ ‖B‖ * ‖wE‖ :=
      B.l2_opNorm_mulVec wE
    change ‖(EuclideanSpace.equiv m 𝕜).symm (B *ᵥ w)‖ ≤ ‖B‖ * ‖wE‖ at hnormB
    rw [hBw, map_smul, norm_smul, RCLike.norm_ofReal] at hnormB
    change |hM.eigenvalues k - c * x| * ‖wE‖ ≤ ‖B‖ * ‖wE‖ at hnormB
    exact le_of_mul_le_mul_right hnormB (norm_pos_iff.mpr hwE_ne)
  have heig (k : m) : ∃ a : ℝ,
      A *ᵥ (hM.eigenvectorBasis k).ofLp = a • (hM.eigenvectorBasis k).ofLp := by
    set v : m → 𝕜 := (hM.eigenvectorBasis k).ofLp
    have hv_ne : v ≠ 0 := fun h0 ↦
      hM.eigenvectorBasis.orthonormal.ne_zero k (by ext i; exact congrFun h0 i)
    have hv_sum : ∑ x ∈ S, (P x *ᵥ v) = v := by
      simpa [Matrix.sum_mulVec] using
        (show (∑ x ∈ S, P x) *ᵥ v = v by rw [hsumP, Matrix.one_mulVec])
    have hex : ∃ x ∈ S, P x *ᵥ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (Finset.sum_eq_zero hall ▸ hv_sum).symm
    obtain ⟨a, haS, ha_ne⟩ := hex
    have huniq (x : ℝ) (hxS : x ∈ S) (hxa : x ≠ a) : P x *ᵥ v = 0 := by
      by_contra hx_ne
      have hc_pos : 0 < c := by dsimp only [c]; positivity
      have hmul : 2 * ‖B‖ + 1 ≤ c * |x - a| := by
        rw [← div_mul_cancel₀ (2 * ‖B‖ + 1) hδ_pos.ne']
        exact mul_le_mul_of_nonneg_left (hδ_le hxS haS hxa) hc_pos.le
      have h1 : |c * (x - a)| ≤ |hM.eigenvalues k - c * a| + |hM.eigenvalues k - c * x| := by
        rw [show c * (x - a) = (hM.eigenvalues k - c * a) - (hM.eigenvalues k - c * x) by ring]
        exact abs_sub _ _
      rw [abs_mul, abs_of_pos hc_pos] at h1
      linarith [hbound k a ha_ne, hbound k x hx_ne]
    have hv_eq : P a *ᵥ v = v :=
      (Finset.sum_eq_single a (fun x hx hxa ↦ huniq x hx hxa)
        fun h ↦ False.elim (h haS)).symm.trans hv_sum
    exact ⟨a, by
      calc A *ᵥ v = A *ᵥ (P a *ᵥ v) := by rw [hv_eq]
        _ = (A * P a) *ᵥ v := Matrix.mulVec_mulVec v A (P a)
        _ = a • v := by rw [hAP a, Matrix.smul_mulVec, hv_eq]⟩
  choose r₁ hr₁ using heig
  let r₀ : m → ℝ := fun k ↦ hM.eigenvalues k - c * r₁ k
  have hr₀ (k : m) : B *ᵥ (hM.eigenvectorBasis k).ofLp = r₀ k • (hM.eigenvectorBasis k).ofLp := by
    rw [show B = M - c • A by dsimp only [M]; abel, Matrix.sub_mulVec, Matrix.smul_mulVec,
      hM.mulVec_eigenvectorBasis k, hr₁ k, smul_smul, sub_smul]
  let U : Matrix.unitaryGroup m 𝕜 := hM.eigenvectorUnitary
  have hUU' : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hdiag_eq {Q : Matrix m m 𝕜} {d : m → ℝ}
      (hQd : ∀ k, Q *ᵥ (hM.eigenvectorBasis k).ofLp = d k • (hM.eigenvectorBasis k).ofLp) :
      Q = U.1 * Matrix.diagonal (fun j ↦ (d j : 𝕜)) * U.1ᴴ := by
    have hQU : Q * U.1 = U.1 * Matrix.diagonal (fun j ↦ (d j : 𝕜)) := by
      ext i k; have hk := congrFun (hQd k) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, RCLike.real_smul_eq_coe_mul] at hk
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      simp_rw [show ∀ j : m, U.1 j k = (hM.eigenvectorBasis k).ofLp j from
        fun j ↦ hM.eigenvectorUnitary_apply j k]
      rw [hk, mul_comm]
    calc Q = Q * (U.1 * U.1ᴴ) := by rw [hUU', Matrix.mul_one]
      _ = (Q * U.1) * U.1ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hQU]
  exact ⟨U, r₁, r₀, hdiag_eq hr₁, hdiag_eq hr₀⟩

end SimultaneousDiagonalization

section SanovDefinitions

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Single-letter Sanov miss-decision region `{ν : ν.IsDensityMatrix ∧ S(ν ‖ ρ₀) ≤ S(ν ‖ ρ₁)}`
of density matrices at least as close in quantum relative entropy to `ρ₀` as to `ρ₁`. -/
def sanovMissRegion (ρ₁ ρ₀ : Matrix m m 𝕜) : Set (Matrix m m 𝕜) :=
  {ν | ν.IsDensityMatrix ∧ Matrix.relativeEntropy ν ρ₀ ≤ Matrix.relativeEntropy ν ρ₁}

/-- Definitional unfolding of `sanovMissRegion`. -/
theorem sanovMissRegion_def (ρ₁ ρ₀ : Matrix m m 𝕜) :
    sanovMissRegion ρ₁ ρ₀ =
      {ν | ν.IsDensityMatrix ∧ Matrix.relativeEntropy ν ρ₀ ≤ Matrix.relativeEntropy ν ρ₁} := by
  rfl

/-- Membership characterization for `sanovMissRegion`. -/
@[simp]
theorem mem_sanovMissRegion_iff {ρ₁ ρ₀ ν : Matrix m m 𝕜} :
    ν ∈ sanovMissRegion ρ₁ ρ₀ ↔
      ν.IsDensityMatrix ∧ Matrix.relativeEntropy ν ρ₀ ≤ Matrix.relativeEntropy ν ρ₁ := by
  rw [sanovMissRegion_def]
  exact Iff.rfl

/-- The null state `ρ₀` belongs to `sanovMissRegion ρ₁ ρ₀` for any density matrices `ρ₁, ρ₀`. -/
theorem self_mem_sanovMissRegion {ρ₁ ρ₀ : Matrix m m 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₀ : ρ₀.IsDensityMatrix) : ρ₀ ∈ sanovMissRegion ρ₁ ρ₀ := by
  refine ⟨hρ₀, ?_⟩; rw [Matrix.relativeEntropy_self]
  exact hρ₀.posSemidef.relativeEntropy_nonneg hρ₁.posSemidef (hρ₀.trace.trans hρ₁.trace.symm)

/-- When both `ρ₁` and `ρ₀` are positive definite, `sanovMissRegion ρ₁ ρ₀` coincides with the
log-likelihood halfspace `{ν : ν.IsDensityMatrix ∧ Re Tr(ν * (log ρ₁ - log ρ₀)) ≤ 0}`. -/
theorem mem_sanovMissRegion_iff_re_trace_nonpos
    {ρ₁ ρ₀ ν : Matrix m m 𝕜} (hρ₁ : ρ₁.PosDef) (hρ₀ : ρ₀.PosDef) :
    ν ∈ sanovMissRegion ρ₁ ρ₀ ↔
      ν.IsDensityMatrix ∧ RCLike.re (ν * (cfc Real.log ρ₁ - cfc Real.log ρ₀)).trace ≤ 0 := by
  rw [mem_sanovMissRegion_iff, Matrix.relativeEntropy_of_posDef hρ₀,
    Matrix.relativeEntropy_of_posDef hρ₁, EReal.coe_le_coe_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [show ν * (cfc Real.log ρ₁ - cfc Real.log ρ₀) =
      ν * (cfc Real.log ν - cfc Real.log ρ₀) - ν * (cfc Real.log ν - cfc Real.log ρ₁) by
    noncomm_ring, Matrix.trace_sub, map_sub]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `EReal`-valued adversarial distributionally robust Sanov infimum over single-copy Wasserstein
perturbations `W₁(ρ₁', ρ₁) ≤ ε` and empirical states `ν ∈ sanovMissRegion ρ₁ ρ₀`. -/
def adversarialSanovEReal (ε : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜) : EReal :=
  sInf {x : EReal | ∃ (ρ₁' ν : Matrix m m 𝕜), ρ₁'.IsDensityMatrix ∧
    quantumWassersteinOne (tensorState 1 ρ₁') (tensorState 1 ρ₁) ≤ ε ∧
    ν ∈ sanovMissRegion ρ₁ ρ₀ ∧ x = Matrix.relativeEntropy ν ρ₁'}

/-- Definitional unfolding of `adversarialSanovEReal`. -/
theorem adversarialSanovEReal_def (ε : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜) :
    adversarialSanovEReal ε ρ₁ ρ₀ =
      sInf {x : EReal | ∃ (ρ₁' ν : Matrix m m 𝕜), ρ₁'.IsDensityMatrix ∧
        quantumWassersteinOne (tensorState 1 ρ₁') (tensorState 1 ρ₁) ≤ ε ∧
        ν ∈ sanovMissRegion ρ₁ ρ₀ ∧ x = Matrix.relativeEntropy ν ρ₁'} := by rfl

/-- Real-valued adversarial distributionally robust Sanov error exponent
`(adversarialSanovEReal ε ρ₁ ρ₀).toReal`. -/
def adversarialSanovExponent (ε : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜) : ℝ :=
  (adversarialSanovEReal ε ρ₁ ρ₀).toReal

/-- Definitional unfolding of `adversarialSanovExponent`. -/
theorem adversarialSanovExponent_def (ε : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜) :
    adversarialSanovExponent ε ρ₁ ρ₀ = (adversarialSanovEReal ε ρ₁ ρ₀).toReal := by rfl

/-- Nonnegativity of `adversarialSanovEReal ε ρ₁ ρ₀`. -/
theorem adversarialSanovEReal_nonneg (ε : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜) :
    0 ≤ adversarialSanovEReal ε ρ₁ ρ₀ := by
  refine le_sInf ?_; rintro x ⟨ρ₁', ν, hρ₁', _, hν, rfl⟩
  exact hν.1.posSemidef.relativeEntropy_nonneg hρ₁'.posSemidef (hν.1.trace.trans hρ₁'.trace.symm)

/-- Finiteness (`< ⊤`) of `adversarialSanovEReal ε ρ₁ ρ₀` when `0 ≤ ε`, `ρ₁` is a positive
definite density matrix, and `ρ₀` is a density matrix. -/
theorem adversarialSanovEReal_lt_top {ε : ℝ} (hε : 0 ≤ ε) {ρ₁ ρ₀ : Matrix m m 𝕜}
    (hρ₁_dens : ρ₁.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix) :
    adversarialSanovEReal ε ρ₁ ρ₀ < ⊤ := by
  refine lt_of_le_of_lt (sInf_le ⟨ρ₁, ρ₀, hρ₁_dens, by rw [quantumWassersteinOne_self]; exact hε,
    self_mem_sanovMissRegion hρ₁_dens hρ₀, rfl⟩) ?_
  rw [Matrix.relativeEntropy_of_posDef hρ₁_pd]; exact EReal.coe_lt_top _

/-- Exact coercion identity `((adversarialSanovExponent ε ρ₁ ρ₀ : ℝ) : EReal) =
adversarialSanovEReal ε ρ₁ ρ₀` when `0 ≤ ε`, `ρ₁` is a positive definite density matrix, and `ρ₀`
is a density matrix. -/
theorem adversarialSanovEReal_coe_exponent {ε : ℝ} (hε : 0 ≤ ε) {ρ₁ ρ₀ : Matrix m m 𝕜}
    (hρ₁_dens : ρ₁.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix) :
    ((adversarialSanovExponent ε ρ₁ ρ₀ : ℝ) : EReal) = adversarialSanovEReal ε ρ₁ ρ₀ := by
  rw [adversarialSanovExponent_def]
  exact EReal.coe_toReal (adversarialSanovEReal_lt_top hε hρ₁_dens hρ₁_pd hρ₀).ne
    (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (adversarialSanovEReal_nonneg ε ρ₁ ρ₀)))

/-- Nonnegativity of `adversarialSanovExponent ε ρ₁ ρ₀`. -/
theorem adversarialSanovExponent_nonneg (ε : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜) :
    0 ≤ adversarialSanovExponent ε ρ₁ ρ₀ := by
  rw [adversarialSanovExponent_def]
  exact EReal.toReal_nonneg (adversarialSanovEReal_nonneg ε ρ₁ ρ₀)

/-- Concrete real upper bound on `adversarialSanovExponent`: for any feasible `ρ₁'` and
`ν ∈ sanovMissRegion ρ₁ ρ₀` with `Matrix.relativeEntropy ν ρ₁' = (r : EReal)`,
`adversarialSanovExponent ε ρ₁ ρ₀ ≤ r`. -/
theorem adversarialSanovExponent_le_of_eq_coe {ε r : ℝ} {ρ₁ ρ₀ ρ₁' ν : Matrix m m 𝕜}
    (hρ₁' : ρ₁'.IsDensityMatrix)
    (hw : quantumWassersteinOne (tensorState 1 ρ₁') (tensorState 1 ρ₁) ≤ ε)
    (hν : ν ∈ sanovMissRegion ρ₁ ρ₀) (hent : Matrix.relativeEntropy ν ρ₁' = (r : EReal)) :
    adversarialSanovExponent ε ρ₁ ρ₀ ≤ r := by
  have hle : adversarialSanovEReal ε ρ₁ ρ₀ ≤ (r : EReal) :=
    sInf_le ⟨ρ₁', ν, hρ₁', hw, hν, hent.symm⟩
  exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (lt_of_le_of_lt hle (EReal.coe_lt_top r)).ne
    (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (adversarialSanovEReal_nonneg ε ρ₁ ρ₀)))).trans_le
    hle)

/-- `adversarialSanovExponent` is antitone in the perturbation tolerance `ε` (`0 ≤ ε₁ ≤ ε₂`). -/
theorem adversarialSanovExponent_antitone {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂)
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hρ₁_dens : ρ₁.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef)
    (hρ₀ : ρ₀.IsDensityMatrix) :
    adversarialSanovExponent ε₂ ρ₁ ρ₀ ≤ adversarialSanovExponent ε₁ ρ₁ ρ₀ := by
  rw [← EReal.coe_le_coe_iff,
    adversarialSanovEReal_coe_exponent (hε₁.trans hε₁₂) hρ₁_dens hρ₁_pd hρ₀,
    adversarialSanovEReal_coe_exponent hε₁ hρ₁_dens hρ₁_pd hρ₀]
  refine sInf_le_sInf ?_; rintro x ⟨ρ₁', ν, hρ₁', hw, hν, rfl⟩
  exact ⟨ρ₁', ν, hρ₁', hw.trans hε₁₂, hν, rfl⟩

/-- At zero tolerance `ε = 0`, `adversarialSanovExponent 0 ρ₁ ρ₀` equals the untainted
single-letter Sanov exponent over `sanovMissRegion ρ₁ ρ₀`. -/
theorem adversarialSanovExponent_zero_eq {ρ₁ ρ₀ : Matrix m m 𝕜}
    (hρ₁_dens : ρ₁.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix) :
    adversarialSanovExponent 0 ρ₁ ρ₀ =
      sInf {r : ℝ | ∃ ν ∈ sanovMissRegion ρ₁ ρ₀, r = (Matrix.relativeEntropy ν ρ₁).toReal} := by
  have hset_eq : {x : EReal | ∃ (ρ₁' ν : Matrix m m 𝕜),
        ρ₁'.IsDensityMatrix ∧ quantumWassersteinOne (tensorState 1 ρ₁') (tensorState 1 ρ₁) ≤ 0 ∧
        ν ∈ sanovMissRegion ρ₁ ρ₀ ∧ x = Matrix.relativeEntropy ν ρ₁'} =
      {x : EReal | ∃ ν ∈ sanovMissRegion ρ₁ ρ₀, x = Matrix.relativeEntropy ν ρ₁} := by
    ext x; constructor
    · rintro ⟨ρ₁', ν, hρ₁', hw, hν, rfl⟩
      have h1_eq := (quantumWassersteinOne_eq_zero_iff (IsDensityMatrix.tensorState 1 hρ₁')
        (IsDensityMatrix.tensorState 1 hρ₁_dens)).mp
        (le_antisymm hw (quantumWassersteinOne_nonneg _ _))
      have hρ_eq : ρ₁' = ρ₁ := by
        ext i j; simpa [tensorState_def, Matrix.piKronecker_apply] using
          congr_fun₂ h1_eq (fun _ ↦ i) (fun _ ↦ j)
      subst hρ_eq; exact ⟨ν, hν, rfl⟩
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨ρ₁, ν, hρ₁_dens, by rw [quantumWassersteinOne_self], hν, rfl⟩
  let T : Set ℝ := {r : ℝ | ∃ ν ∈ sanovMissRegion ρ₁ ρ₀, r = (Matrix.relativeEntropy ν ρ₁).toReal}
  have hT_bdd : BddBelow T := ⟨0, by
    rintro r ⟨ν, hν, rfl⟩
    exact EReal.toReal_nonneg (hν.1.posSemidef.relativeEntropy_nonneg hρ₁_dens.posSemidef
      (hν.1.trace.trans hρ₁_dens.trace.symm))⟩
  refine le_antisymm (le_csInf ⟨_, ρ₀, self_mem_sanovMissRegion hρ₁_dens hρ₀, rfl⟩ ?_) ?_
  · rintro r ⟨ν, hν, rfl⟩
    rw [Matrix.relativeEntropy_of_posDef hρ₁_pd, EReal.toReal_coe]
    exact adversarialSanovExponent_le_of_eq_coe hρ₁_dens (by rw [quantumWassersteinOne_self])
      hν (Matrix.relativeEntropy_of_posDef hρ₁_pd)
  · rw [← EReal.coe_le_coe_iff, adversarialSanovEReal_coe_exponent le_rfl hρ₁_dens hρ₁_pd hρ₀]
    refine le_sInf ?_; rw [hset_eq]; rintro x ⟨ν, hν, rfl⟩
    rw [Matrix.relativeEntropy_of_posDef hρ₁_pd, EReal.coe_le_coe_iff]
    exact csInf_le hT_bdd
      ⟨ν, hν, by rw [Matrix.relativeEntropy_of_posDef hρ₁_pd, EReal.toReal_coe]⟩

end SanovDefinitions

section CommutingSanovDRO

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma single_dotProduct_mulVec_single (M : Matrix m m 𝕜) (j : m) :
    star (Pi.single j (1 : 𝕜)) ⬝ᵥ (M *ᵥ Pi.single j (1 : 𝕜)) = M j j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp only [Pi.single_eq_same, star_one, one_mul]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]; simp

private lemma isDensityMatrix_unitary_conj_diagonal (U : Matrix.unitaryGroup m 𝕜)
    {q : m → ℝ} (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    (U.1 * Matrix.diagonal (fun j ↦ (q j : 𝕜)) * U.1ᴴ).IsDensityMatrix := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hpsd : (Matrix.diagonal fun j ↦ (q j : 𝕜)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ RCLike.nonneg_iff.mpr ⟨by simp [hq_nonneg j], by simp⟩
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨by simpa [Matrix.mul_assoc] using hpsd.mul_mul_conjTranspose_same U.1, ?_⟩
  rw [Matrix.trace_mul_cycle, hUU, one_mul, Matrix.trace_diagonal,
    ← RCLike.ofReal_sum, hq_sum, RCLike.ofReal_one]

private lemma relativeEntropy_unitary_conj_diagonal (U : Matrix.unitaryGroup m 𝕜)
    {q w : m → ℝ} (hsupp : ∀ j, w j = 0 → q j = 0) :
    Matrix.relativeEntropy (U.1 * Matrix.diagonal (fun j ↦ (q j : 𝕜)) * U.1ᴴ)
      (U.1 * Matrix.diagonal (fun j ↦ (w j : 𝕜)) * U.1ᴴ) =
      ((∑ j : m, q j * (Real.log (q j) - Real.log (w j)) : ℝ) : EReal) := by
  set DQ : Matrix m m 𝕜 := Matrix.diagonal fun j ↦ (q j : 𝕜)
  set DW : Matrix m m 𝕜 := Matrix.diagonal fun j ↦ (w j : 𝕜)
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hker : LinearMap.ker (U.1 * DW * U.1ᴴ).mulVecLin ≤
      LinearMap.ker (U.1 * DQ * U.1ᴴ).mulVecLin := by
    intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hv1 : DW *ᵥ (U.1ᴴ *ᵥ v) = 0 := by
      calc DW *ᵥ (U.1ᴴ *ᵥ v) = ((U.1ᴴ * U.1) * DW) *ᵥ (U.1ᴴ *ᵥ v) := by rw [hUU, one_mul]
        _ = (U.1ᴴ * (U.1 * DW * U.1ᴴ)) *ᵥ v := by
            rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = U.1ᴴ *ᵥ ((U.1 * DW * U.1ᴴ) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    have hv2 : DQ *ᵥ (U.1ᴴ *ᵥ v) = 0 := by
      ext j; have hj := congrFun hv1 j
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply, DQ, DW] at hj ⊢
      by_cases hw0 : w j = 0
      · simp [hsupp j hw0]
      · simp [(mul_eq_zero.mp hj).resolve_left (RCLike.ofReal_ne_zero.mpr hw0)]
    calc (U.1 * DQ * U.1ᴴ) *ᵥ v = (U.1 * DQ) *ᵥ (U.1ᴴ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = U.1 *ᵥ (DQ *ᵥ (U.1ᴴ *ᵥ v)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv2, Matrix.mulVec_zero]
  rw [Matrix.relativeEntropy_of_ker_le hker,
    cfc_unitary_conj U (isHermitian_diagonal_real q) Real.log,
    cfc_unitary_conj U (isHermitian_diagonal_real w) Real.log,
    cfc_diagonal_real, cfc_diagonal_real, unitary_conj_sub, unitary_conj_mul U,
    Matrix.trace_mul_cycle, hUU, one_mul, Matrix.trace, map_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [DQ]

private lemma schattenNorm_one_unitary_conj_diagonal (U : Matrix.unitaryGroup m 𝕜) (d : m → ℝ) :
    Matrix.schattenNorm 1 (U.1 * Matrix.diagonal (fun j ↦ (d j : 𝕜)) * U.1ᴴ) = ∑ j, |d j| := by
  have hstar : U.1ᴴ = (star U : Matrix.unitaryGroup m 𝕜).1 := rfl
  rw [hstar, Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul]
  set D : Matrix m m 𝕜 := Matrix.diagonal fun j ↦ (d j : 𝕜)
  set Dabs : Matrix m m 𝕜 := Matrix.diagonal fun j ↦ ((|d j| : ℝ) : 𝕜)
  have hDabs_psd : Dabs.PosSemidef := Matrix.PosSemidef.diagonal fun j ↦
    RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩
  have habs : CFC.abs D = Dabs := by
    rw [CFC.abs]; refine (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg D) hDabs_psd.nonneg).mpr ?_
    rw [Matrix.star_eq_conjTranspose, (isHermitian_diagonal_real d).eq,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j ↦ by
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, abs_mul_abs_self])
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 D, habs, CFC.rpow_one Dabs hDabs_psd.nonneg,
    div_self one_ne_zero, Real.rpow_one, Matrix.trace_diagonal, ← RCLike.ofReal_sum,
    RCLike.ofReal_re]

private lemma adversarialSanovExponent_le_diag_kl {ε : ℝ}
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hρ₁_dens : ρ₁.IsDensityMatrix)
    (U : Matrix.unitaryGroup m 𝕜) {r₁ r₀ p' q : m → ℝ}
    (hρ₁_eq : ρ₁ = U.1 * Matrix.diagonal (fun j ↦ (r₁ j : 𝕜)) * U.1ᴴ)
    (hρ₀_eq : ρ₀ = U.1 * Matrix.diagonal (fun j ↦ (r₀ j : 𝕜)) * U.1ᴴ) (hr₁_pos : ∀ j, 0 < r₁ j)
    (hp'_nonneg : ∀ j, 0 ≤ p' j) (hp'_sum : ∑ j, p' j = 1)
    (hp'_w1 : (1 / 2 : ℝ) * ∑ j, |p' j - r₁ j| ≤ ε)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (hq_supp_p : ∀ j, p' j = 0 → q j = 0) (hq_supp_r0 : ∀ j, r₀ j = 0 → q j = 0)
    (hq_miss : 0 ≤ ∑ j : m, q j * (Real.log (r₀ j) - Real.log (r₁ j))) :
    adversarialSanovExponent ε ρ₁ ρ₀ ≤ ∑ j : m, q j * (Real.log (q j) - Real.log (p' j)) := by
  set ρ₁' : Matrix m m 𝕜 := U.1 * Matrix.diagonal (fun j ↦ (p' j : 𝕜)) * U.1ᴴ
  set ν : Matrix m m 𝕜 := U.1 * Matrix.diagonal (fun j ↦ (q j : 𝕜)) * U.1ᴴ
  have hρ₁'_dens := isDensityMatrix_unitary_conj_diagonal U hp'_nonneg hp'_sum
  have hν_dens := isDensityMatrix_unitary_conj_diagonal U hq_nonneg hq_sum
  have hsch : Matrix.schattenNorm 1 (ρ₁' - ρ₁) ≤ 2 * ε := by
    rw [show ρ₁' - ρ₁ = U.1 * Matrix.diagonal (fun j ↦ ((p' j - r₁ j : ℝ) : 𝕜)) * U.1ᴴ by
      rw [hρ₁_eq]; dsimp only [ρ₁']; rw [unitary_conj_sub]
      congr 2; ext i j; by_cases h : i = j <;> simp [h],
      schattenNorm_one_unitary_conj_diagonal U]; linarith
  have hw1 : quantumWassersteinOne (tensorState 1 ρ₁') (tensorState 1 ρ₁) ≤ ε := by
    simpa [tensorState_def] using quantumWassersteinOne_piKronecker_le (n := 1)
      (fun _ ↦ hρ₁'_dens) (fun _ ↦ hρ₁_dens) (fun _ ↦ hsch)
  have hν_miss : ν ∈ sanovMissRegion ρ₁ ρ₀ := by
    refine ⟨hν_dens, ?_⟩
    rw [hρ₀_eq, hρ₁_eq, relativeEntropy_unitary_conj_diagonal U hq_supp_r0,
      relativeEntropy_unitary_conj_diagonal U (fun j hj ↦ False.elim ((hr₁_pos j).ne' hj)),
      EReal.coe_le_coe_iff]
    have hlin : (∑ j : m, q j * (Real.log (q j) - Real.log (r₁ j))) -
          (∑ j : m, q j * (Real.log (q j) - Real.log (r₀ j))) =
        ∑ j : m, q j * (Real.log (r₀ j) - Real.log (r₁ j)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  exact adversarialSanovExponent_le_of_eq_coe hρ₁'_dens hw1 hν_miss
    (relativeEntropy_unitary_conj_diagonal U hq_supp_p)

private lemma exists_pos_rpow_sum_lt_exp {ε δ : ℝ} (hδ : 0 < δ)
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hρ₁_dens : ρ₁.IsDensityMatrix)
    (U : Matrix.unitaryGroup m 𝕜) {r₁ r₀ p' : m → ℝ}
    (hρ₁_eq : ρ₁ = U.1 * Matrix.diagonal (fun j ↦ (r₁ j : 𝕜)) * U.1ᴴ)
    (hρ₀_eq : ρ₀ = U.1 * Matrix.diagonal (fun j ↦ (r₀ j : 𝕜)) * U.1ᴴ)
    (hr₁_pos : ∀ j, 0 < r₁ j) (hr₀_nonneg : ∀ j, 0 ≤ r₀ j)
    (hp'_nonneg : ∀ j, 0 ≤ p' j) (hp'_sum : ∑ j, p' j = 1)
    (hp'_w1 : (1 / 2 : ℝ) * ∑ j, |p' j - r₁ j| ≤ ε) :
    ∃ s : ℝ, 0 < s ∧ ∑ j : m, p' j * (r₀ j / r₁ j) ^ s <
      Real.exp (-adversarialSanovExponent ε ρ₁ ρ₀ + δ / 2) := by
  classical
  set I : ℝ := adversarialSanovExponent ε ρ₁ ρ₀
  let S₀ : Finset m := Finset.univ.filter fun j ↦ 0 < p' j ∧ 0 < r₀ j
  let ℓ : m → ℝ := fun j ↦ Real.log (r₀ j) - Real.log (r₁ j)
  let φ : ℝ → ℝ := fun s ↦ ∑ j ∈ S₀, p' j * Real.exp (s * ℓ j)
  let φ' : ℝ → ℝ := fun s ↦ ∑ j ∈ S₀, p' j * ℓ j * Real.exp (s * ℓ j)
  have hφ_eq (s : ℝ) (hs : 0 < s) : ∑ j : m, p' j * (r₀ j / r₁ j) ^ s = φ s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < p' j ∧ 0 < r₀ j)]
    have hcomp : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ (0 < p' j ∧ 0 < r₀ j)),
        p' j * (r₀ j / r₁ j) ^ s = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hnot := (Finset.mem_filter.mp hj).2
      rcases eq_or_lt_of_le (hp'_nonneg j) with hp0 | hp_pos
      · simp [← hp0]
      · rw [le_antisymm (le_of_not_gt fun hr_pos ↦ hnot ⟨hp_pos, hr_pos⟩) (hr₀_nonneg j),
          zero_div, Real.zero_rpow hs.ne', mul_zero]
    rw [hcomp, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hr₀_pos : 0 < r₀ j := (Finset.mem_filter.mp hj).2.2
    rw [Real.rpow_def_of_pos (div_pos hr₀_pos (hr₁_pos j)),
      Real.log_div hr₀_pos.ne' (hr₁_pos j).ne', mul_comm (Real.log (r₀ j) - Real.log (r₁ j)) s]
  by_cases hS₀ : S₀.Nonempty
  swap
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [hφ_eq 1 zero_lt_one]; simp [φ, Finset.not_nonempty_iff_eq_empty.mp hS₀, Real.exp_pos]
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := HasDerivAt.fun_sum fun j _ ↦ by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (((hasDerivAt_id s).mul_const (ℓ j)).exp.const_mul (p' j))
  have hφ_cont : Continuous φ := by fun_prop
  have htilt_sub (T : Finset m) (hTS : T ⊆ S₀) (hTne : T.Nonempty) (s₀ : ℝ)
      (h1 : 0 ≤ ∑ j ∈ T, p' j * ℓ j * Real.exp (s₀ * ℓ j))
      (h2 : s₀ * (∑ j ∈ T, p' j * ℓ j * Real.exp (s₀ * ℓ j)) ≤ 0) :
      ∑ j ∈ T, p' j * Real.exp (s₀ * ℓ j) ≤ Real.exp (-I) := by
    set ZT := ∑ j ∈ T, p' j * Real.exp (s₀ * ℓ j)
    set DT := ∑ j ∈ T, p' j * ℓ j * Real.exp (s₀ * ℓ j)
    have hZT_pos : 0 < ZT := Finset.sum_pos
      (fun j hj ↦ mul_pos (Finset.mem_filter.mp (hTS hj)).2.1 (Real.exp_pos _)) hTne
    let q : m → ℝ := fun j ↦ if j ∈ T then p' j * Real.exp (s₀ * ℓ j) / ZT else 0
    have hq_nonneg (j : m) : 0 ≤ q j := by
      dsimp only [q]; split_ifs
      · exact div_nonneg (mul_nonneg (hp'_nonneg j) (Real.exp_pos _).le) hZT_pos.le
      · exact le_rfl
    have hq_sum_T (f : m → ℝ) :
        ∑ j : m, q j * f j = ∑ j ∈ T, (p' j * Real.exp (s₀ * ℓ j) / ZT) * f j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
      have hc : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ T), q j * f j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [q, (Finset.mem_filter.mp hj).2]
      rw [hc, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [q, hj]
    have hq_sum : ∑ j : m, q j = 1 := by
      have hsum1 := hq_sum_T fun _ ↦ 1
      simp only [mul_one, ← Finset.sum_div] at hsum1; exact hsum1.trans (div_self hZT_pos.ne')
    have hq_supp_p (j : m) (hp0 : p' j = 0) : q j = 0 := by
      simp [q, show j ∉ T from fun hm ↦ (Finset.mem_filter.mp (hTS hm)).2.1.ne' hp0]
    have hq_supp_r0 (j : m) (hr0 : r₀ j = 0) : q j = 0 := by
      simp [q, show j ∉ T from fun hm ↦ (Finset.mem_filter.mp (hTS hm)).2.2.ne' hr0]
    have hq_miss : 0 ≤ ∑ j : m, q j * ℓ j := by
      rw [hq_sum_T, show ∑ j ∈ T, (p' j * Real.exp (s₀ * ℓ j) / ZT) * ℓ j = DT / ZT by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      exact div_nonneg h1 hZT_pos.le
    have hI_le := adversarialSanovExponent_le_diag_kl hρ₁_dens U hρ₁_eq hρ₀_eq hr₁_pos
      hp'_nonneg hp'_sum hp'_w1 hq_nonneg hq_sum hq_supp_p hq_supp_r0 hq_miss
    have hterm : ∀ j ∈ T,
        (p' j * Real.exp (s₀ * ℓ j) / ZT) * (Real.log (q j) - Real.log (p' j)) =
          (p' j * Real.exp (s₀ * ℓ j) / ZT) * (s₀ * ℓ j - Real.log ZT) := fun j hj ↦ by
      have hp_pos : 0 < p' j := (Finset.mem_filter.mp (hTS hj)).2.1
      simp only [q, hj, ↓reduceIte]
      rw [Real.log_div (mul_pos hp_pos (Real.exp_pos _)).ne' hZT_pos.ne',
        Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hkl_eq : ∑ j : m, q j * (Real.log (q j) - Real.log (p' j)) =
        (s₀ * DT) / ZT - Real.log ZT := by
      rw [hq_sum_T, Finset.sum_congr rfl hterm]
      calc ∑ j ∈ T, (p' j * Real.exp (s₀ * ℓ j) / ZT) * (s₀ * ℓ j - Real.log ZT)
          = (s₀ * ∑ j ∈ T, p' j * ℓ j * Real.exp (s₀ * ℓ j)) / ZT -
              ((∑ j ∈ T, p' j * Real.exp (s₀ * ℓ j)) / ZT) * Real.log ZT := by
            rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.sum_mul,
              ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (s₀ * DT) / ZT - Real.log ZT := by rw [div_self hZT_pos.ne', one_mul]
    rw [hkl_eq] at hI_le
    have hnonpos : (s₀ * DT) / ZT ≤ 0 := div_nonpos_of_nonpos_of_nonneg h2 hZT_pos.le
    rw [← Real.exp_log hZT_pos]; exact Real.exp_le_exp.mpr (by linarith)
  by_cases hφ'0 : 0 ≤ φ' 0
  · have hlt : φ 0 < Real.exp (-I + δ / 2) :=
      (htilt_sub S₀ (Finset.Subset.refl _) hS₀ 0 hφ'0 (by simp)).trans_lt
        (Real.exp_lt_exp.mpr (by linarith))
    have hev := Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
      (nhdsWithin_le_nhds (hφ_cont.continuousAt.eventually (gt_mem_nhds hlt)))
    obtain ⟨s, hs_pos, hs_lt⟩ := hev.exists
    exact ⟨s, Set.mem_Ioi.mp hs_pos, (hφ_eq s (Set.mem_Ioi.mp hs_pos)).trans_lt hs_lt⟩
  · have hφ'0_neg : φ' 0 < 0 := lt_of_not_ge hφ'0
    by_cases hall_nonpos : ∀ j ∈ S₀, ℓ j ≤ 0
    · let Seq : Finset m := S₀.filter fun j ↦ ℓ j = 0
      let Z : ℝ := ∑ j ∈ Seq, p' j
      have hZ_lt : Z < Real.exp (-I + δ / 2) := (show Z ≤ Real.exp (-I) by
        by_cases hSeq : Seq.Nonempty
        · have hd0 : ∑ j ∈ Seq, p' j * ℓ j * Real.exp (0 * ℓ j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; ring
          simpa [Z] using htilt_sub Seq (Finset.filter_subset _ _) hSeq 0
            (by rw [hd0]) (by rw [hd0, mul_zero])
        · dsimp only [Z]
          rw [Finset.not_nonempty_iff_eq_empty.mp hSeq]; simp [(Real.exp_pos (-I)).le]).trans_lt
        (Real.exp_lt_exp.mpr (by linarith))
      have hsum_tend : ∀ T : Finset m, T ⊆ S₀ →
          Tendsto (fun s : ℝ ↦ ∑ j ∈ T, p' j * Real.exp (s * ℓ j)) atTop
            (𝓝 (∑ j ∈ T, if ℓ j = 0 then p' j else 0)) := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a T ha ih =>
            intro hsub; simp_rw [Finset.sum_insert ha]
            refine (?_ : Tendsto _ _ _).add
              (ih (Finset.Subset.trans (Finset.subset_insert a T) hsub))
            by_cases h0 : ℓ a = 0
            · simp [h0]
            · simp only [h0, ↓reduceIte]
              have hℓa : ℓ a < 0 :=
                lt_of_le_of_ne (hall_nonpos a (hsub (Finset.mem_insert_self a T))) h0
              simpa using (Real.tendsto_exp_atBot.comp
                (tendsto_id.atTop_mul_const_of_neg hℓa)).const_mul (p' a)
      have htend : Tendsto φ atTop (𝓝 Z) := by
        simpa [Z, Seq, Finset.sum_filter] using hsum_tend S₀ (Finset.Subset.refl _)
      obtain ⟨s, hs_pos, hs_lt⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (htend.eventually (gt_mem_nhds hZ_lt))).exists
      exact ⟨s, hs_pos, (hφ_eq s hs_pos).trans_lt hs_lt⟩
    · push Not at hall_nonpos; obtain ⟨jpos, hjpos, hℓ_pos⟩ := hall_nonpos
      have htend_top : Tendsto φ atTop atTop := tendsto_atTop_mono
        (fun s ↦ Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hp'_nonneg j) (Real.exp_pos _).le) hjpos)
        ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hℓ_pos)).const_mul_atTop
          (Finset.mem_filter.mp hjpos).2.1)
      obtain ⟨M, hM_pos, hM_gt⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (htend_top.eventually_gt_atTop (φ 0))).exists
      obtain ⟨sStar, hs_mem, hs_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hM_pos.le⟩ hφ_cont.continuousOn
      have hs_ne_M : sStar ≠ M := fun heq ↦ by
        subst heq; exact absurd (hs_min (Set.left_mem_Icc.mpr hM_pos.le)) (not_le.mpr hM_gt)
      have hs_ne_0 : sStar ≠ 0 := by
        intro heq; subst heq
        obtain ⟨t, ht_Ioo, ht_neg⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hM_pos)
          ((hφ_deriv 0).tendsto_slope_zero_right.eventually (gt_mem_nhds hφ'0_neg))).exists
        rw [zero_add, smul_eq_mul, mul_neg_iff] at ht_neg
        have ht_lt : φ t < φ 0 := by
          rcases ht_neg with ⟨_, hsub_neg⟩ | ⟨ht_inv_neg, _⟩
          · linarith
          · linarith [inv_pos.mpr ht_Ioo.1]
        exact absurd (hs_min ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩) (not_le.mpr ht_lt)
      have hs_Ioo : sStar ∈ Set.Ioo 0 M :=
        ⟨lt_of_le_of_ne hs_mem.1 hs_ne_0.symm, lt_of_le_of_ne hs_mem.2 hs_ne_M⟩
      have hd_eq : ∑ j ∈ S₀, p' j * ℓ j * Real.exp (sStar * ℓ j) = 0 :=
        (hs_min.isLocalMin (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)).hasDerivAt_eq_zero (hφ_deriv sStar)
      have hlt : φ sStar < Real.exp (-I + δ / 2) :=
        (htilt_sub S₀ (Finset.Subset.refl _) hS₀ sStar (by rw [hd_eq])
          (by rw [hd_eq, mul_zero])).trans_lt (Real.exp_lt_exp.mpr (by linarith))
      exact ⟨sStar, hs_Ioo.1, (hφ_eq sStar hs_Ioo.1).trans_lt hlt⟩

private lemma prod_le_mean_pow {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i : Fin n, x i ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n ↦ (n : ℝ)⁻¹) x
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [mul_inv_cancel₀ hn_pos.ne']) (fun i _ ↦ hx i)
  rw [Real.finsetProd_rpow Finset.univ x (fun i _ ↦ hx i) ((n : ℝ)⁻¹), ← Finset.mul_sum] at hgm
  have hprod_nonneg : 0 ≤ ∏ i : Fin n, x i := Finset.prod_nonneg fun i _ ↦ hx i
  calc ∏ i : Fin n, x i = ((∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ hn_pos.ne',
          Real.rpow_one]
    _ ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ n :=
        pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hgm n

private lemma sum_abs_diag_conj_sub_le_schattenNorm_one (U : Matrix.unitaryGroup m 𝕜)
    {α ρ₁ : Matrix m m 𝕜} {r₁ : m → ℝ}
    (hρ₁_eq : ρ₁ = U.1 * Matrix.diagonal (fun j ↦ (r₁ j : 𝕜)) * U.1ᴴ) :
    ∑ j : m, |RCLike.re ((U.1ᴴ * α * U.1) j j) - r₁ j| ≤ Matrix.schattenNorm 1 (α - ρ₁) := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hUU' : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  set B : Matrix m m 𝕜 := U.1ᴴ * α * U.1
  let p : m → ℝ := fun j ↦ RCLike.re (B j j)
  let sgn : m → ℝ := fun j ↦ if r₁ j ≤ p j then 1 else -1
  let S : Matrix m m 𝕜 := U.1 * Matrix.diagonal (fun j ↦ (sgn j : 𝕜)) * U.1ᴴ
  have hS_unitary : S ∈ Matrix.unitaryGroup m 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hSherm : Sᴴ = S := by
      dsimp only [S]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (isHermitian_diagonal_real sgn).eq, Matrix.mul_assoc]
    rw [hSherm]; dsimp only [S]
    rw [unitary_conj_mul U, Matrix.diagonal_mul_diagonal,
      show (fun j : m ↦ (sgn j : 𝕜) * (sgn j : 𝕜)) = fun _ ↦ (1 : 𝕜) by
        funext j; dsimp only [sgn]; split_ifs <;> norm_num,
      Matrix.diagonal_one, Matrix.mul_one, hUU']
  have hS_norm : ‖S‖ ≤ 1 := by
    have hmul := CStarRing.norm_coe_unitary_mul (⟨S, hS_unitary⟩ : Matrix.unitaryGroup m 𝕜)
      (1 : Matrix m m 𝕜)
    change ‖S * 1‖ = ‖(1 : Matrix m m 𝕜)‖ at hmul; rw [Matrix.mul_one] at hmul
    exact hmul.trans_le Matrix.l2_opNorm_one_le
  have hα_eq : α = U.1 * B * U.1ᴴ := by
    dsimp only [B]
    calc α = (U.1 * U.1ᴴ) * α * (U.1 * U.1ᴴ) := by rw [hUU', one_mul, Matrix.mul_one]
      _ = U.1 * (U.1ᴴ * α * U.1) * U.1ᴴ := by simp only [Matrix.mul_assoc]
  have htr : RCLike.re (S * (α - ρ₁)).trace = ∑ j : m, |p j - r₁ j| := by
    rw [show S * (α - ρ₁) = U.1 * (Matrix.diagonal (fun j ↦ (sgn j : 𝕜)) *
        (B - Matrix.diagonal (fun j ↦ (r₁ j : 𝕜)))) * U.1ᴴ by
      rw [hα_eq, hρ₁_eq, unitary_conj_sub]; exact unitary_conj_mul U _ _,
      Matrix.trace_mul_cycle, hUU, one_mul, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      RCLike.re_ofReal_mul, map_sub, RCLike.ofReal_re]
    change sgn j * (p j - r₁ j) = |p j - r₁ j|; dsimp only [sgn]; split_ifs with hle
    · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [neg_one_mul, abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]
  calc ∑ j : m, |p j - r₁ j|
      ≤ |RCLike.re (S * (α - ρ₁)).trace| := by rw [htr]; exact le_abs_self _
    _ ≤ ‖(S * (α - ρ₁)).trace‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖S‖ * Matrix.schattenNorm 1 (α - ρ₁) :=
        norm_trace_mul_le_l2OpNorm_mul_schattenNorm_one S (α - ρ₁)
    _ ≤ 1 * Matrix.schattenNorm 1 (α - ρ₁) :=
        mul_le_mul_of_nonneg_right hS_norm (Matrix.schattenNorm_nonneg 1 _)
    _ = Matrix.schattenNorm 1 (α - ρ₁) := one_mul _

private lemma quad_unitary_conj_diagonal (U : Matrix.unitaryGroup m 𝕜) (d : m → ℝ) (j : m) :
    U.1 *ᵥ Pi.single j (1 : 𝕜) ≠ 0 ∧
      star (U.1 *ᵥ Pi.single j (1 : 𝕜)) ⬝ᵥ
        ((U.1 * Matrix.diagonal (fun k ↦ (d k : 𝕜)) * U.1ᴴ) *ᵥ
          (U.1 *ᵥ Pi.single j (1 : 𝕜))) = (d j : 𝕜) := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  let ej : m → 𝕜 := Pi.single j 1
  refine ⟨fun h0 ↦ one_ne_zero (α := 𝕜) (by
    have h1 : ej = 0 := by
      calc ej = (U.1ᴴ * U.1) *ᵥ ej := by rw [hUU, Matrix.one_mulVec]
        _ = U.1ᴴ *ᵥ (U.1 *ᵥ ej) := (Matrix.mulVec_mulVec ej U.1ᴴ U.1).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    simpa [ej] using congrFun h1 j), ?_⟩
  have hdiag_ej : Matrix.diagonal (fun k ↦ (d k : 𝕜)) *ᵥ ej = (d j : 𝕜) • ej := by
    ext k; by_cases hk : k = j <;> simp [ej, hk]
  have hmul : (U.1 * Matrix.diagonal (fun k ↦ (d k : 𝕜)) * U.1ᴴ) *ᵥ (U.1 *ᵥ ej) =
      (d j : 𝕜) • (U.1 *ᵥ ej) := by
    calc (U.1 * Matrix.diagonal (fun k ↦ (d k : 𝕜)) * U.1ᴴ) *ᵥ (U.1 *ᵥ ej)
        = ((U.1 * Matrix.diagonal fun k ↦ (d k : 𝕜)) * (U.1ᴴ * U.1)) *ᵥ ej := by
          rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = U.1 *ᵥ (Matrix.diagonal (fun k ↦ (d k : 𝕜)) *ᵥ ej) := by
          rw [hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      _ = (d j : 𝕜) • (U.1 *ᵥ ej) := by rw [hdiag_ej, Matrix.mulVec_smul]
  have hej1 : star ej ⬝ᵥ ej = 1 := by
    have h1 := single_dotProduct_mulVec_single (1 : Matrix m m 𝕜) j
    rwa [Matrix.one_mulVec, Matrix.one_apply_eq] at h1
  rw [hmul, dotProduct_smul, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hUU, Matrix.vecMul_one, hej1, smul_eq_mul, mul_one]

/-- Uniform asymptotic adversarial miss-rate bound for arbitrary site density matrices `α i`
in the single-site Wasserstein ball `quantumWassersteinOne (tensorState 1 (α i)) (tensorState 1 ρ₁)
≤ ε` when `ρ₁` and `ρ₀` commute and `(1 / n) * log (τ n) → 0`. -/
theorem eventually_missRate_piKronecker_le_exp_of_wasserstein_le
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hcomm : Commute ρ₁ ρ₀)
    (hρ₁_dens : ρ₁.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix)
    (ε : ℝ) {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 < τ n)
    (hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (τ n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ α : Fin n → Matrix m m 𝕜,
      (∀ i, (α i).IsDensityMatrix) →
      (∀ i, quantumWassersteinOne (tensorState 1 (α i)) (tensorState 1 ρ₁) ≤ ε) →
      1 - detectionRate (helstromProj (τ n) (tensorState n ρ₁) (tensorState n ρ₀))
        (Matrix.piKronecker α) ≤
        Real.exp ((n : ℝ) * (-adversarialSanovExponent ε ρ₁ ρ₀ + δ)) := by
  classical
  have _ : Nonempty m := hρ₁_dens.nonempty
  obtain ⟨U, r₁, r₀, hρ₁_eq, hρ₀_eq⟩ :=
    exists_unitary_conj_diagonal_of_commute hρ₁_pd.isHermitian hρ₀.isHermitian hcomm
  have hUU' : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hr₁_pos (j : m) : 0 < r₁ j := by
    obtain ⟨hne, hq⟩ := quad_unitary_conj_diagonal U r₁ j
    have hpos := hρ₁_pd.re_dotProduct_pos hne; rwa [hρ₁_eq, hq, RCLike.ofReal_re] at hpos
  have hr₀_nonneg (j : m) : 0 ≤ r₀ j := by
    obtain ⟨_, hq⟩ := quad_unitary_conj_diagonal U r₀ j
    have hnn := (RCLike.nonneg_iff.mp
      (hρ₀.posSemidef.dotProduct_mulVec_nonneg (U.1 *ᵥ Pi.single j 1))).1
    rwa [hρ₀_eq, hq, RCLike.ofReal_re] at hnn
  set I : ℝ := adversarialSanovExponent ε ρ₁ ρ₀
  let K : Set (m → ℝ) :=
    {p' | (∀ j, 0 ≤ p' j) ∧ ∑ j, p' j = 1 ∧ (1 / 2 : ℝ) * ∑ j, |p' j - r₁ j| ≤ ε}
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ : m ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun p' ⟨hp0, hpsum, _⟩ j _ ↦
        ⟨hp0 j, (Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ j)).trans_eq hpsum⟩
    rw [show K = (⋂ j : m, {p' | 0 ≤ p' j}) ∩ ({p' | ∑ j, p' j = 1} ∩
        {p' | (1 / 2 : ℝ) * ∑ j, |p' j - r₁ j| ≤ ε}) by ext p'; simp [K]]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))
  let Uopen : {s : ℝ // 0 < s} → Set (m → ℝ) := fun s ↦
    {p' | ∑ j : m, p' j * (r₀ j / r₁ j) ^ s.1 < Real.exp (-I + δ / 2)}
  obtain ⟨F, hF_cover⟩ := hK_compact.elim_finite_subcover Uopen
    (fun _ ↦ isOpen_lt (by fun_prop) continuous_const) fun p' ⟨hp0, hpsum, hpw1⟩ ↦ by
      obtain ⟨s, hs_pos, hs_lt⟩ := exists_pos_rpow_sum_lt_exp hδ hρ₁_dens U hρ₁_eq hρ₀_eq
        hr₁_pos hr₀_nonneg hp0 hpsum hpw1
      exact Set.mem_iUnion.mpr ⟨⟨s, hs_pos⟩, hs_lt⟩
  have hF_ev : ∀ᶠ n : ℕ in atTop, ∀ s ∈ F, (τ n) ^ s.1 ≤ Real.exp ((n : ℝ) * (δ / 2)) := by
    rw [Finset.eventually_all]; intro s _
    filter_upwards [eventually_ge_atTop 1,
      hτ_lim.eventually (Iio_mem_nhds (div_pos (half_pos hδ) s.2))] with n hn hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    rw [Real.rpow_def_of_pos (hτ_pos n)]; refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hlt) hn_pos.le
    rw [mul_inv_cancel_left₀ hn_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 s.2.le
    rw [mul_assoc, div_mul_cancel₀ _ s.2.ne'] at h2; linarith
  filter_upwards [eventually_ge_atTop 1, hF_ev] with n hn hτF α hα_dens hα_w1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let B : Fin n → Matrix m m 𝕜 := fun i ↦ U.1ᴴ * α i * U.1
  let p' : Fin n → m → ℝ := fun i j ↦ RCLike.re (B i j j)
  have hp'_nonneg (i : Fin n) (j : m) : 0 ≤ p' i j := by
    have hB_psd : (B i).PosSemidef := by
      simpa [B, Matrix.mul_assoc] using (hα_dens i).posSemidef.conjTranspose_mul_mul_same U.1
    have h0 := (RCLike.nonneg_iff.mp (hB_psd.dotProduct_mulVec_nonneg (Pi.single j 1))).1
    rwa [single_dotProduct_mulVec_single] at h0
  have hp'_sum (i : Fin n) : ∑ j : m, p' i j = 1 := by
    have htr : (B i).trace = 1 := by
      dsimp only [B]; rw [Matrix.trace_mul_cycle, hUU', one_mul, (hα_dens i).trace]
    simpa [p', Matrix.trace] using congrArg RCLike.re htr
  have hp'_l1 (i : Fin n) : ∑ j : m, |p' i j - r₁ j| ≤ 2 * ε := by
    have hw := hα_w1 i
    rw [quantumWassersteinOne_fin_one_eq (IsDensityMatrix.tensorState 1 (hα_dens i)).isHermitian
      (IsDensityMatrix.tensorState 1 hρ₁_dens).isHermitian
      (by rw [(IsDensityMatrix.tensorState 1 (hα_dens i)).trace,
        (IsDensityMatrix.tensorState 1 hρ₁_dens).trace])] at hw
    let U1 : Matrix.unitaryGroup (Fin 1 → m) 𝕜 :=
      ⟨Matrix.piKronecker fun _ : Fin 1 ↦ U.1, unitaryGroup_piKronecker fun _ ↦ U⟩
    have hρ₁_1 : tensorState 1 ρ₁ =
        U1.1 * Matrix.diagonal (fun ω : Fin 1 → m ↦ (r₁ (ω 0) : 𝕜)) * U1.1ᴴ := by
      rw [tensorState_def, hρ₁_eq, ← Matrix.piKronecker_mul, ← Matrix.piKronecker_mul,
        ← Matrix.piKronecker_conjTranspose, piKronecker_diagonal_real]
      simp [U1]
    have h1 := sum_abs_diag_conj_sub_le_schattenNorm_one U1 hρ₁_1 (α := tensorState 1 (α i))
    have hconj1 (ω : Fin 1 → m) :
        (U1.1ᴴ * tensorState 1 (α i) * U1.1) ω ω = B i (ω 0) (ω 0) := by
      dsimp only [U1]
      rw [tensorState_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
        Matrix.piKronecker_mul]
      simp [Matrix.piKronecker_apply, B]
    have hsum_eq : ∑ j : m, |p' i j - r₁ j| =
        ∑ ω : Fin 1 → m, |RCLike.re ((U1.1ᴴ * tensorState 1 (α i) * U1.1) ω ω) - r₁ (ω 0)| := by
      simp_rw [hconj1]
      exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) m) fun j ↦ |p' i j - r₁ j|).symm
    linarith
  let pbar : m → ℝ := fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, p' i j
  have hpbar_mem : pbar ∈ K := by
    refine ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun i _ ↦ hp'_nonneg i j), ?_, ?_⟩
    · dsimp only [pbar]
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hp'_sum i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hn_pos.ne']
    · have hsum_abs : ∑ j : m, |pbar j - r₁ j| ≤ 2 * ε := by
        calc ∑ j : m, |pbar j - r₁ j|
            = ∑ j : m, |(n : ℝ)⁻¹ * ∑ i : Fin n, (p' i j - r₁ j)| :=
              Finset.sum_congr rfl fun j _ ↦ congrArg abs (by
                dsimp only [pbar]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne'])
          _ ≤ ∑ j : m, (n : ℝ)⁻¹ * ∑ i : Fin n, |p' i j - r₁ j| := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr hn_pos.le)
          _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : m, |p' i j - r₁ j| := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (2 * ε) := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hp'_l1 i) (inv_nonneg.mpr hn_pos.le)
          _ = 2 * ε := by simp [inv_mul_cancel_left₀ hn_pos.ne']
      linarith
  obtain ⟨s, hsF, hs_lt⟩ := Set.mem_iUnion₂.mp (hF_cover hpbar_mem)
  let Un : Matrix.unitaryGroup (Fin n → m) 𝕜 :=
    ⟨Matrix.piKronecker fun _ : Fin n ↦ U.1, unitaryGroup_piKronecker fun _ ↦ U⟩
  let R₁ : (Fin n → m) → ℝ := fun ω ↦ ∏ i : Fin n, r₁ (ω i)
  let R₀ : (Fin n → m) → ℝ := fun ω ↦ ∏ i : Fin n, r₀ (ω i)
  have htens {ρ : Matrix m m 𝕜} {r : m → ℝ}
      (hρ : ρ = U.1 * Matrix.diagonal (fun j ↦ (r j : 𝕜)) * U.1ᴴ) :
      tensorState n ρ = Un.1 * Matrix.diagonal (fun ω ↦ ((∏ i, r (ω i) : ℝ) : 𝕜)) * Un.1ᴴ := by
    rw [tensorState_def, hρ, ← Matrix.piKronecker_mul, ← Matrix.piKronecker_mul,
      ← Matrix.piKronecker_conjTranspose, piKronecker_diagonal_real]
  have hρ_n_sub : tensorState n ρ₁ - τ n • tensorState n ρ₀ =
      Un.1 * Matrix.diagonal (fun ω ↦ ((R₁ ω - τ n * R₀ ω : ℝ) : 𝕜)) * Un.1ᴴ := by
    rw [htens hρ₁_eq, htens hρ₀_eq, ← smul_mul_assoc, ← mul_smul_comm, unitary_conj_sub]
    congr 2; ext ω₁ ω₂; by_cases h : ω₁ = ω₂ <;> simp [h, R₁, R₀, RCLike.real_smul_eq_coe_mul]
  let dmiss : (Fin n → m) → ℝ := fun ω ↦ if R₁ ω ≤ τ n * R₀ ω then 1 else 0
  set DM : Matrix (Fin n → m) (Fin n → m) 𝕜 := Matrix.diagonal fun ω ↦ (dmiss ω : 𝕜)
  have h1P_eq : 1 - helstromProj (τ n) (tensorState n ρ₁) (tensorState n ρ₀) =
      Un.1 * DM * Un.1ᴴ := by
    rw [helstromProj_def, hρ_n_sub, cfc_unitary_conj Un (isHermitian_diagonal_real _),
      cfc_diagonal_real]
    have hone : (1 : Matrix (Fin n → m) (Fin n → m) 𝕜) =
        Un.1 * Matrix.diagonal (fun _ ↦ (1 : 𝕜)) * Un.1ᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one]
      simpa [Matrix.star_eq_conjTranspose] using (Unitary.coe_mul_star_self Un).symm
    conv_lhs => lhs; rw [hone]
    rw [unitary_conj_sub]; congr 2; ext ω₁ ω₂; by_cases h : ω₁ = ω₂
    · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, DM, dmiss]
      by_cases hle : R₁ ω₁ ≤ τ n * R₀ ω₁
      · simp [hle, show ¬ (0 < R₁ ω₁ - τ n * R₀ ω₁) by linarith]
      · simp [hle, show 0 < R₁ ω₁ - τ n * R₀ ω₁ by linarith]
    · simp [DM, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hmiss_eq : 1 - detectionRate (helstromProj (τ n) (tensorState n ρ₁) (tensorState n ρ₀))
        (Matrix.piKronecker α) = ∑ ω : Fin n → m, dmiss ω * ∏ i : Fin n, p' i (ω i) := by
    rw [one_sub_detectionRate_eq (isDensityMatrix_piKronecker hα_dens), h1P_eq]
    have hconj_pi : Un.1ᴴ * Matrix.piKronecker α * Un.1 = Matrix.piKronecker B := by
      change (Matrix.piKronecker fun _ ↦ U.1)ᴴ * Matrix.piKronecker α *
          Matrix.piKronecker (fun _ ↦ U.1) = _
      rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    have hcyc : (Un.1 * DM * Un.1ᴴ * Matrix.piKronecker α).trace =
        (DM * Matrix.piKronecker B).trace := by
      calc (Un.1 * DM * Un.1ᴴ * Matrix.piKronecker α).trace
          = (Un.1 * (DM * Un.1ᴴ * Matrix.piKronecker α)).trace := by simp only [Matrix.mul_assoc]
        _ = (DM * (Un.1ᴴ * Matrix.piKronecker α * Un.1)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (DM * Matrix.piKronecker B).trace := by rw [hconj_pi]
    rw [hcyc, Matrix.trace, map_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [DM, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.piKronecker_apply,
      RCLike.re_ofReal_mul]
    congr 1
    have hB_diag (i : Fin n) : B i (ω i) (ω i) = (p' i (ω i) : 𝕜) := by
      have hB_herm : (B i).IsHermitian := by
        dsimp only [B]
        simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hα_dens i).isHermitian.eq,
          Matrix.mul_assoc]
      exact (RCLike.conj_eq_iff_re.mp (congr_fun₂ hB_herm.eq (ω i) (ω i))).symm
    simp_rw [hB_diag]; rw [← RCLike.ofReal_prod, RCLike.ofReal_re]
  have hchernoff_pt (ω : Fin n → m) :
      dmiss ω * ∏ i : Fin n, p' i (ω i) ≤
        (τ n) ^ s.1 * ∏ i : Fin n, (p' i (ω i) * (r₀ (ω i) / r₁ (ω i)) ^ s.1) := by
    rw [show (τ n) ^ s.1 * ∏ i : Fin n, (p' i (ω i) * (r₀ (ω i) / r₁ (ω i)) ^ s.1) =
        ((τ n) ^ s.1 * ∏ i : Fin n, (r₀ (ω i) / r₁ (ω i)) ^ s.1) * ∏ i : Fin n, p' i (ω i) by
      rw [Finset.prod_mul_distrib]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ hp'_nonneg i (ω i))
    dsimp only [dmiss]; split_ifs with hle
    · have hR₁_pos : 0 < R₁ ω := Finset.prod_pos fun i _ ↦ hr₁_pos (ω i)
      have hR₀_nonneg : 0 ≤ R₀ ω := Finset.prod_nonneg fun i _ ↦ hr₀_nonneg (ω i)
      have h1 : 1 ≤ τ n * (R₀ ω / R₁ ω) := by
        rw [← mul_div_assoc, le_div_iff₀ hR₁_pos, one_mul]; exact hle
      have hrpow := Real.rpow_le_rpow zero_le_one h1 s.2.le
      rw [Real.one_rpow, Real.mul_rpow (hτ_pos n).le (div_nonneg hR₀_nonneg hR₁_pos.le),
        show (R₀ ω / R₁ ω) ^ s.1 = ∏ i : Fin n, (r₀ (ω i) / r₁ (ω i)) ^ s.1 by
          dsimp only [R₀, R₁]; rw [← Finset.prod_div_distrib, ← Real.finsetProd_rpow _ _
            fun i _ ↦ div_nonneg (hr₀_nonneg (ω i)) (hr₁_pos (ω i)).le]] at hrpow
      exact hrpow
    · exact mul_nonneg (Real.rpow_nonneg (hτ_pos n).le _) (Finset.prod_nonneg fun i _ ↦
        Real.rpow_nonneg (div_nonneg (hr₀_nonneg _) (hr₁_pos _).le) _)
  rw [hmiss_eq]
  calc ∑ ω : Fin n → m, dmiss ω * ∏ i : Fin n, p' i (ω i)
      ≤ ∑ ω : Fin n → m, (τ n) ^ s.1 *
          ∏ i : Fin n, (p' i (ω i) * (r₀ (ω i) / r₁ (ω i)) ^ s.1) :=
        Finset.sum_le_sum fun ω _ ↦ hchernoff_pt ω
    _ = (τ n) ^ s.1 * ∏ i : Fin n, ∑ j : m, p' i j * (r₀ j / r₁ j) ^ s.1 := by
        rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i j ↦ p' i j * (r₀ j / r₁ j) ^ s.1)]
    _ ≤ (τ n) ^ s.1 *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : m, p' i j * (r₀ j / r₁ j) ^ s.1) ^ n :=
        mul_le_mul_of_nonneg_left (prod_le_mean_pow hn _ fun i ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hp'_nonneg i j)
            (Real.rpow_nonneg (div_nonneg (hr₀_nonneg j) (hr₁_pos j).le) _))
          (Real.rpow_nonneg (hτ_pos n).le _)
    _ = (τ n) ^ s.1 * (∑ j : m, pbar j * (r₀ j / r₁ j) ^ s.1) ^ n := by
        congr 2; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [pbar]; rw [← Finset.sum_mul, mul_assoc]
    _ ≤ Real.exp ((n : ℝ) * (δ / 2)) * (Real.exp (-I + δ / 2)) ^ n := by
        have hpbar_sum_nonneg : 0 ≤ ∑ j : m, pbar j * (r₀ j / r₁ j) ^ s.1 :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpbar_mem.1 j)
            (Real.rpow_nonneg (div_nonneg (hr₀_nonneg j) (hr₁_pos j).le) _)
        exact mul_le_mul (hτF s hsF) (pow_le_pow_left₀ hpbar_sum_nonneg hs_lt.le n)
          (pow_nonneg hpbar_sum_nonneg n) (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * (-I + δ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Uniform asymptotic adversarial miss-rate bound for arbitrary site density matrices `α i`
within trace distance `schattenNorm 1 (α i - ρ₁) ≤ ε` when `ρ₁` and `ρ₀` commute and the decision
threshold satisfies `(1 / n) * log (τ n) → 0`. -/
theorem eventually_missRate_piKronecker_le_exp_adversarialSanov
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hcomm : Commute ρ₁ ρ₀)
    (hρ₁_dens : ρ₁.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix)
    {ε : ℝ} (hε : 0 ≤ ε) {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 < τ n)
    (hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (τ n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ α : Fin n → Matrix m m 𝕜,
      (∀ i, (α i).IsDensityMatrix) → (∀ i, Matrix.schattenNorm 1 (α i - ρ₁) ≤ ε) →
      1 - detectionRate (helstromProj (τ n) (tensorState n ρ₁) (tensorState n ρ₀))
        (Matrix.piKronecker α) ≤
        Real.exp ((n : ℝ) * (-adversarialSanovExponent ε ρ₁ ρ₀ + δ)) := by
  filter_upwards [eventually_missRate_piKronecker_le_exp_of_wasserstein_le hcomm hρ₁_dens hρ₁_pd
    hρ₀ ε hτ_pos hτ_lim hδ] with n hn α hα_dens hα_sch
  refine hn α hα_dens fun i ↦ ?_
  have hw := quantumWassersteinOne_piKronecker_le (n := 1)
    (fun _ ↦ hα_dens i) (fun _ ↦ hρ₁_dens) (fun _ ↦ hα_sch i)
  rw [← tensorState_def, ← tensorState_def] at hw
  linarith

/-- Repaired commuting distributionally robust Sanov bound (exponential form): under commuting
`ρ₁, ρ₀` (`ρ₁` full-support density matrix, `ρ₀` density matrix), tolerance `0 ≤ ε`, and
subexponential threshold scaling `(1 / n) * log (τ n) → 0`, for every `δ > 0` there exists `N`
such that for all `n ≥ N` and every sequence of locally robust site operations `E i`,
`1 - detectionRate P_n (⨂ i, E i ρ₁) ≤ exp(n * (-adversarialSanovExponent ε ρ₁ ρ₀ + δ))`. -/
theorem eventually_missRate_le_exp_adversarialSanov
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hcomm : Commute ρ₁ ρ₀)
    (hρ₁_dens : ρ₁.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix)
    {ε : ℝ} (hε : 0 ≤ ε) {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 < τ n)
    (hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (τ n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Fin n → Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜,
      (∀ i, IsLocallyRobust ε (E i)) → (∀ i, (E i ρ₁).IsDensityMatrix) →
      1 - detectionRate (helstromProj (τ n) (tensorState n ρ₁) (tensorState n ρ₀))
        (Matrix.piKronecker fun i ↦ E i ρ₁) ≤
        Real.exp ((n : ℝ) * (-adversarialSanovExponent ε ρ₁ ρ₀ + δ)) := by
  have _ : Nonempty m := hρ₁_dens.nonempty
  filter_upwards [eventually_missRate_piKronecker_le_exp_adversarialSanov hcomm hρ₁_dens hρ₁_pd
    hρ₀ hε hτ_pos hτ_lim hδ] with n hn E hE_rob hE_dens
  refine hn (fun i ↦ E i ρ₁) hE_dens fun i ↦ ?_
  simpa using (schattenNorm_one_sub_le_diamondNorm (E i) LinearMap.id hρ₁_dens).trans
    ((isLocallyRobust_def ε (E i)).mp (hE_rob i))

/-- Repaired commuting distributionally robust Sanov bound (guarded logarithmic form): whenever
the multi-copy miss rate `1 - detectionRate P_n (⨂ i, E i ρ₁)` is strictly positive, its
normalized log-decay rate `(1 / n) * log (1 - P_D)` is eventually bounded above by
`-adversarialSanovExponent ε ρ₁ ρ₀ + δ` uniformly over locally robust site operations `E i`. -/
theorem eventually_inv_mul_log_missRate_le
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hcomm : Commute ρ₁ ρ₀)
    (hρ₁_dens : ρ₁.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix)
    {ε : ℝ} (hε : 0 ≤ ε) {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 < τ n)
    (hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (τ n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Fin n → Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜,
      (∀ i, IsLocallyRobust ε (E i)) → (∀ i, (E i ρ₁).IsDensityMatrix) →
      0 < 1 - detectionRate (helstromProj (τ n) (tensorState n ρ₁) (tensorState n ρ₀))
        (Matrix.piKronecker fun i ↦ E i ρ₁) →
      (n : ℝ)⁻¹ * Real.log
        (1 - detectionRate (helstromProj (τ n) (tensorState n ρ₁) (tensorState n ρ₀))
          (Matrix.piKronecker fun i ↦ E i ρ₁)) ≤
        -adversarialSanovExponent ε ρ₁ ρ₀ + δ := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_missRate_le_exp_adversarialSanov hcomm hρ₁_dens hρ₁_pd hρ₀ hε hτ_pos hτ_lim hδ]
    with n hn hexp E hE_rob hE_dens hmiss_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog := Real.log_le_log hmiss_pos (hexp E hE_rob hE_dens)
  rw [Real.log_exp] at hlog
  have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
  rwa [inv_mul_cancel_left₀ hn_pos.ne'] at hdiv

end CommutingSanovDRO

end Papers.arxiv_2212_02314
