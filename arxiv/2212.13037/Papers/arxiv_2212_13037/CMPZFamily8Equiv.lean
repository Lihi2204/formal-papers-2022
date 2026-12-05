module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.CMPZHelpers

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Papers.arxiv_2212_13037.CMMZPrelims

/-!
# Section 4 ($m = 4$): Equivalence of Degree-8 CMPZ Linear Sets (`th:LP_n_8`)

Formalization of the equivalence criterion (`th:LP_n_8`, `main.tex` lines 1024--1132) for the
$m = 4$ Csajbók–Marino–Polverino–Zanella family $f_\delta(x) = x^q + \delta x^{q^5}$
(`cmpzMap F 1 4 _ δ`) over a degree-8 finite field extension `E / F`, together with shared
Frobenius, kernel, inverse-map, and $D_8$ helper lemmas reused in `CMPZFamily8`.

## Main declarations

* `Papers.arxiv_2212_13037.cmpz8_pglEquiv_iff` (`th:LP_n_8`, full $\mathrm{P\Gamma L}(2, q^8)$):
  unconditional equivalence criterion $N_{q^8/q^4}(\delta) = N_{q^8/q^4}(\theta)^\sigma$ for all
  $\delta, \theta \in E$ (including $\delta = \theta = 0$ and norm-$1$ parameters).
* `Papers.arxiv_2212_13037.cmpz8_galPglEquiv_iff` (`th:LP_n_8`, relative
  $\mathrm{PGL}(2, q^8) \rtimes \mathrm{Gal}(E/F)$): unconditional relative equivalence criterion.

## Source correspondence

* `main.tex` lines 1024--1132: Theorem `th:LP_n_8`.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators LinearAlgebra.Projectivization

/-! ### 1. Frobenius, Lifting, Kernel, Inverse-Map, and $D_8$ Helpers -/

section Helpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma qFrob_pow_add {t : ℕ} (x y : E) :
    (x + y) ^ (Nat.card F ^ t) = x ^ (Nat.card F ^ t) + y ^ (Nat.card F ^ t) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_add,
    Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]

private lemma neg_qFrob_pow {t : ℕ} (x : E) :
    (-x) ^ (Nat.card F ^ t) = -(x ^ (Nat.card F ^ t)) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_neg, Projectivization.qFrob_pow_apply]

/-- Conjugating `cmpzMap F 1 4 _ δ` by `τ : RingAut E` maps `δ` to `τ δ`. -/
theorem conjRingAut_cmpzMap4 (h14 : 1 + 4 < Module.finrank F E) (δ : E) (τ : RingAut E) :
    conjRingAut F τ (cmpzMap F 1 4 h14 δ) = cmpzMap F 1 4 h14 (τ δ) := by
  ext x
  rw [conjRingAut_apply, cmpzMap_apply (by omega) h14, cmpzMap_apply (by omega) h14,
    map_add, map_mul, map_pow, map_pow, τ.apply_symm_apply]

/-- Commutation of `Algebra.norm (IntermediateField.frobeniusPow F E 4)` with `τ : RingAut E`. -/
theorem ringAut_algebraNorm_frobeniusPow4 [Finite F]
    (hn : Module.finrank F E = 8) (τ : RingAut E) (x : E) :
    Algebra.norm (IntermediateField.frobeniusPow F E 4) (τ x) =
      restrictFrobeniusPowRingAut (F := F) 4 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 4) x) := by
  let K := IntermediateField.frobeniusPow F E 4
  apply K.subtype.injective
  change algebraMap K E (Algebra.norm K (τ x)) = τ (algebraMap K E (Algebra.norm K x))
  rw [algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
    algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn, map_pow]

/-- For `[E : F] = 8`, `(τ θ) ^ (q^4 + 1) = 1 ↔ Algebra.norm (frobeniusPow F E 4) θ = 1`. -/
theorem cmpz8_norm_tau_eq_one_iff [Finite F]
    (hn : Module.finrank F E = 8) (τ : RingAut E) (θ : E) :
    (τ θ) ^ (Nat.card F ^ 4 + 1) = 1 ↔
      Algebra.norm (IntermediateField.frobeniusPow F E 4) θ = 1 := by
  rw [← norm_frobeniusPow_half_eq_one_iff (F := F) (by omega) hn (τ θ),
    ringAut_algebraNorm_frobeniusPow4 hn τ θ]
  exact (restrictFrobeniusPowRingAut (F := F) 4 τ).map_eq_one_iff

private lemma exists_algEquiv_restrict_eq [Finite F] (d : ℕ)
    (σ : IntermediateField.frobeniusPow F E d ≃ₐ[F] IntermediateField.frobeniusPow F E d) :
    ∃ τ : E ≃ₐ[F] E,
      restrictFrobeniusPowRingAut (F := F) d τ.toRingEquiv = σ.toRingEquiv := by
  let K := IntermediateField.frobeniusPow F E d
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let _ : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K).2 σ
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ k.1, ?_⟩
  ext y
  have hK : σ y = (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ k.1) y :=
    (DFunLike.congr_fun hk y).symm
  change (FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ k.1) (y : E) = (σ y : E)
  rw [hK, AlgEquiv.coe_pow, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, IntermediateField.coe_pow]

/-- When `θ ^ (q^4 + 1) = 1` over a degree-8 extension, `cmpzMap F 1 4 _ θ` has a nonzero
element in its kernel. -/
theorem cmpz8_exists_ker_ne_zero_of_norm_eq_one [Finite F]
    (hn : Module.finrank F E = 8) {θ : E} (hN : θ ^ (Nat.card F ^ 4 + 1) = 1) :
    ∃ y : E, y ≠ 0 ∧ cmpzMap F 1 4 (by omega) θ y = 0 := by
  set q := Nat.card F
  have hθ0 : θ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hN; exact zero_ne_one hN
  have hneg1 : (-θ⁻¹) ^ (q ^ 4 + 1) = 1 := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_natCard_pow_add_one (F := F) 4, one_mul,
      inv_pow, hN, inv_one]
  obtain ⟨u, hu⟩ := (pow_add_one_eq_one_iff_exists_units_pow_sub_one (F := F)
    (m := 4) (by omega) hn (-θ⁻¹)).mp hneg1
  let y : E := (u : E) ^ (q ^ 7)
  refine ⟨y, pow_ne_zero _ u.ne_zero, ?_⟩
  rw [cmpzMap_apply (by omega) (by omega), pow_one]
  have hyq : y ^ q = (u : E) := by
    dsimp [y]
    rw [← pow_mul, ← pow_succ, show 7 + 1 = 8 by norm_num, ← hn, pow_natCard_pow_finrank]
  have hyq5 : y ^ (q ^ 5) = (u : E) * (-θ⁻¹) := by
    dsimp [y]
    rw [← pow_mul, ← pow_add,
      pow_natCard_pow_of_mod_eq (F := F) (k := 7 + 5) (k' := 4) (by rw [hn]) (u : E)]
    calc (u : E) ^ (q ^ 4)
        = (u : E) ^ (q ^ 4 - 1 + 1) := by
            rw [Nat.sub_add_cancel (Nat.one_le_pow 4 q Finite.card_pos)]
      _ = (u : E) * (u : E) ^ (q ^ 4 - 1) := by rw [pow_succ']
      _ = (u : E) * (-θ⁻¹) := by rw [hu]
  rw [hyq, hyq5]
  calc (u : E) + θ * ((u : E) * -θ⁻¹) = (u : E) - (u : E) * (θ * θ⁻¹) := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hθ0, mul_one, sub_self]

/-- Application of Lemma `D_8` to `L_{cmpzMap F 1 4 _ δ} = L_{d • cmpzMap F 1 4 _ θ'}`. -/
theorem cmpz8_coeff_d_eq_of_qLinearSet_eq_smul [Finite F]
    (hn : Module.finrank F E = 8) {δ θ' d : E} (hd0 : d ≠ 0)
    (hL : qLinearSet E (cmpzMap F 1 4 (by omega) δ) =
      qLinearSet E (d • cmpzMap F 1 4 (by omega) θ')) :
    d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) * θ' ^ (Nat.card F ^ 3) =
        δ ^ (Nat.card F ^ 3) ∧
      (δ = 0 ↔ θ' = 0) ∧
      δ ^ (Nat.card F ^ 4 + 1) = θ' ^ (Nat.card F ^ 4 + 1) := by
  set q := Nat.card F
  have h14 : 1 + 4 < Module.finrank F E := by omega
  have hA : cmpzMap F 1 4 h14 δ =
      qPolyEval F (fun i ↦ if i.1 = 1 then 1 else if i.1 = 5 then δ else 0) := by
    rw [← qPolyEval_qCoeffs F (cmpzMap F 1 4 h14 δ), qCoeffs_cmpzMap]
  have hB : d • cmpzMap F 1 4 h14 θ' =
      qPolyEval F (fun i ↦ if i.1 = 1 then d else if i.1 = 5 then d * θ' else 0) := by
    rw [← qPolyEval_qCoeffs F (d • cmpzMap F 1 4 h14 θ'), qCoeffs_smul_eq, qCoeffs_cmpzMap]
    congr 1; ext i; dsimp only; split_ifs <;> simp_all
  rw [hA, hB] at hL
  obtain ⟨hD1, hD2⟩ := cmpz_eight_coeff_eq_of_qLinearSet_eq hn 1 δ d (d * θ') hL
  have hd1 : d ^ (q ^ 3 + q ^ 2 + q + 1) * θ' ^ (q ^ 3) = δ ^ (q ^ 3) := by
    have hD1' := hD1.symm
    rw [one_pow, one_mul, mul_pow] at hD1'
    calc d ^ (q ^ 3 + q ^ 2 + q + 1) * θ' ^ (q ^ 3)
        = d ^ (q ^ 2 + q + 1) * (d ^ (q ^ 3) * θ' ^ (q ^ 3)) := by
            rw [← mul_assoc, ← pow_add]; congr 2; ring
      _ = δ ^ (q ^ 3) := hD1'
  have hd2 : d ^ (q ^ 6 + q ^ 3 + q + 1) * θ' ^ (q ^ 6 + q ^ 3 + q) =
      δ ^ (q ^ 6 + q ^ 3 + q) := by
    have hD2' := hD2.symm
    rw [one_mul, mul_pow] at hD2'
    calc d ^ (q ^ 6 + q ^ 3 + q + 1) * θ' ^ (q ^ 6 + q ^ 3 + q)
        = d * (d ^ (q ^ 6 + q ^ 3 + q) * θ' ^ (q ^ 6 + q ^ 3 + q)) := by
            rw [← mul_assoc, ← pow_succ']
      _ = δ ^ (q ^ 6 + q ^ 3 + q) := hD2'
  have hzero : δ = 0 ↔ θ' = 0 := by
    have hq3 : q ^ 3 ≠ 0 := pow_ne_zero _ Finite.card_pos.ne'
    constructor
    · intro hδ; rw [hδ, zero_pow hq3] at hd1
      rcases mul_eq_zero.mp hd1 with hd_z | hθ_z
      · exact (pow_ne_zero _ hd0 hd_z).elim
      · exact eq_zero_of_pow_eq_zero hθ_z
    · intro hθ; rw [hθ, zero_pow hq3, mul_zero] at hd1
      exact eq_zero_of_pow_eq_zero hd1.symm
  refine ⟨hd1, hzero, ?_⟩
  by_cases hδ0 : δ = 0
  · rw [hδ0, hzero.mp hδ0]
  · have hq1 : 1 ≤ q := Finite.card_pos
    have hq23 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq1 (by omega)
    have hq56 : q ^ 5 ≤ q ^ 6 := Nat.pow_le_pow_right hq1 (by omega)
    have hmul_exp : (q ^ 3 + q ^ 2 + q + 1) * (q ^ 3 - q ^ 2 + 1) = q ^ 6 + q ^ 3 + q + 1 := by
      zify [hq1, hq23]; ring
    have hpow_exp : q ^ 3 * (q ^ 3 - q ^ 2 + 1) = q ^ 6 - q ^ 5 + q ^ 3 := by
      zify [hq1, hq23, hq56]; ring
    have hadd_exp : q ^ 6 - q ^ 5 + q ^ 3 + (q ^ 5 + q) = q ^ 6 + q ^ 3 + q := by
      zify [hq1, hq56]; ring
    have hd1p := congrArg (· ^ (q ^ 3 - q ^ 2 + 1)) hd1
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, hmul_exp, hpow_exp] at hd1p
    have hcancel : δ ^ (q ^ 6 - q ^ 5 + q ^ 3) * θ' ^ (q ^ 5 + q) =
        δ ^ (q ^ 6 - q ^ 5 + q ^ 3) * δ ^ (q ^ 5 + q) := by
      calc δ ^ (q ^ 6 - q ^ 5 + q ^ 3) * θ' ^ (q ^ 5 + q)
          = d ^ (q ^ 6 + q ^ 3 + q + 1) * θ' ^ (q ^ 6 - q ^ 5 + q ^ 3) * θ' ^ (q ^ 5 + q) := by
              rw [hd1p]
        _ = d ^ (q ^ 6 + q ^ 3 + q + 1) * θ' ^ (q ^ 6 + q ^ 3 + q) := by
              rw [mul_assoc, ← pow_add, hadd_exp]
        _ = δ ^ (q ^ 6 + q ^ 3 + q) := hd2
        _ = δ ^ (q ^ 6 - q ^ 5 + q ^ 3) * δ ^ (q ^ 5 + q) := by rw [← pow_add, hadd_exp]
    have hpow_q5q : δ ^ (q ^ 5 + q) = θ' ^ (q ^ 5 + q) :=
      (mul_left_cancel₀ (pow_ne_zero _ hδ0) hcancel).symm
    have hq_inj : (δ ^ (q ^ 4 + 1)) ^ q = (θ' ^ (q ^ 4 + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, add_mul, one_mul, ← pow_succ, hpow_q5q]
    exact (Projectivization.qFrob F E).injective (by
      simpa [Projectivization.qFrob_apply] using hq_inj)

/-- Sufficiency helper: `d ^ (q^3 + q^2 + q + 1) = (δ / θ') ^ (q^3)` and equal norms imply
`qLinearSet E (cmpzMap F 1 4 _ δ) = qLinearSet E (d • cmpzMap F 1 4 _ θ')`. -/
theorem cmpz8_qLinearSet_eq_smul_of_pow [Finite F]
    (hn : Module.finrank F E = 8) {δ θ' d : E} (hd0 : d ≠ 0) (hθ'0 : θ' ≠ 0)
    (hnorm : δ ^ (Nat.card F ^ 4 + 1) = θ' ^ (Nat.card F ^ 4 + 1))
    (hd_pow : d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      (δ / θ') ^ (Nat.card F ^ 3)) :
    qLinearSet E (cmpzMap F 1 4 (by omega) δ) =
      qLinearSet E (d • cmpzMap F 1 4 (by omega) θ') := by
  set q := Nat.card F
  have hq1 : 1 ≤ q := Finite.card_pos
  have hq_le5 : q ≤ q ^ 5 := Nat.le_self_pow (by omega) q
  have hsum8 : ∑ i ∈ Finset.range (Module.finrank F E), Nat.card F ^ i =
      (q ^ 3 + q ^ 2 + q + 1) * (q ^ 4 + 1) := by
    rw [hn]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hd_norm : Algebra.norm F d = 1 := by
    apply (algebraMap F E).injective
    rw [map_one, FiniteField.algebraMap_norm_eq_pow_sum, hsum8, pow_mul, hd_pow, ← pow_mul,
      mul_comm (q ^ 3), pow_mul, div_pow, hnorm, div_self (pow_ne_zero _ hθ'0), one_pow]
  obtain ⟨α, hα⟩ := (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one d).mp hd_norm
  have hα0 : (α : E) ≠ 0 := α.ne_zero
  have hαq : (α : E) ^ q = d * (α : E) := by
    calc (α : E) ^ q = (α : E) ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq1]
      _ = (α : E) ^ (q - 1) * (α : E) := by rw [pow_succ]
      _ = d * (α : E) := by rw [hα]
  have hαq5_sub : (α : E) ^ (q ^ 5 - q) = (δ / θ') ^ (q ^ 4) := by
    have hexp : q ^ 5 - q = (q - 1) * (q ^ 3 + q ^ 2 + q + 1) * q := by
      zify [hq1, hq_le5]; ring
    rw [hexp, pow_mul, pow_mul, hα, hd_pow, ← pow_mul, ← pow_succ]
  have hδ_mul : δ * (α : E) ^ (q ^ 5 - q) = θ' := by
    rw [hαq5_sub, div_pow, mul_div_assoc', ← pow_succ', hnorm, pow_succ',
      mul_div_cancel_right₀ _ (pow_ne_zero _ hθ'0)]
  have hf_mul : ∀ x : E,
      cmpzMap F 1 4 (by omega) δ ((α : E) * x) =
        d * (α : E) * cmpzMap F 1 4 (by omega) θ' x := fun x ↦ by
    rw [cmpzMap_apply (by omega) (by omega), cmpzMap_apply (by omega) (by omega), pow_one,
      mul_pow, mul_pow, hαq, show (α : E) ^ (q ^ (1 + 4)) =
        (α : E) ^ (q ^ 5 - q) * (d * (α : E)) by
        rw [← hαq, ← pow_add, Nat.sub_add_cancel hq_le5]]
    calc d * (α : E) * x ^ q + δ * ((α : E) ^ (q ^ 5 - q) * (d * (α : E)) * x ^ (q ^ 5))
        = d * (α : E) * (x ^ q + (δ * (α : E) ^ (q ^ 5 - q)) * x ^ (q ^ 5)) := by ring
      _ = d * (α : E) * (x ^ q + θ' * x ^ (q ^ 5)) := by rw [hδ_mul]
  rw [qLinearSet_eq_iff_slopeSet_eq]
  ext z
  simp only [mem_slopeSet_iff, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨x, hx0, rfl⟩
    refine ⟨(α : E)⁻¹ * x, mul_ne_zero (inv_ne_zero hα0) hx0, ?_⟩
    have hmul : (α : E) * ((α : E)⁻¹ * x) = x := by
      rw [← mul_assoc, mul_inv_cancel₀ hα0, one_mul]
    have hfx := hf_mul ((α : E)⁻¹ * x)
    rw [hmul] at hfx
    rw [hfx]
    field_simp [hα0, hx0]
  · rintro ⟨y, hy0, rfl⟩
    refine ⟨(α : E) * y, mul_ne_zero hα0 hy0, ?_⟩
    rw [hf_mul y]
    field_simp [hα0, hy0]

/-- Diagonal action helper:
`qLinearSet E (cmpzMap F 1 4 _ δ) = qLinearSet E (d • cmpzMap F 1 4 _ (τ θ))`
yields `pglAct (mk ⟨gl2Of 1 0 0 d _, τ⟩) '' L_θ = L_δ`. -/
theorem cmpz8_diag_pglAct_eq (hn : Module.finrank F E = 8) {δ θ d : E} (hd0 : d ≠ 0)
    (τ : RingAut E)
    (hL : qLinearSet E (cmpzMap F 1 4 (by omega) δ) =
      qLinearSet E (d • cmpzMap F 1 4 (by omega) (τ θ))) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd0), τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) δ) := by
  rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap4]
  refine ⟨fun y hy0 ↦ by simpa [gl2Of_val_zero_zero, gl2Of_val_zero_one] using hy0, ?_⟩
  rw [qLinearSet_eq_iff_slopeSet_eq] at hL
  rw [hL]
  ext z
  simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
    gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add, mem_slopeSet_iff,
    LinearMap.smul_apply, smul_eq_mul]

private noncomputable def cmpz8InvPoly (θ' : E) : E →ₗ[F] E :=
  qPolyEval F (fun i ↦ if i.1 = 3 then -(θ' ^ (Nat.card F ^ 7)) else if i.1 = 7 then 1 else 0)

private lemma cmpz8InvPoly_apply (hn : Module.finrank F E = 8) (θ' x : E) :
    cmpz8InvPoly (F := F) θ' x =
      -(θ' ^ (Nat.card F ^ 7)) * x ^ (Nat.card F ^ 3) + x ^ (Nat.card F ^ 7) := by
  rw [cmpz8InvPoly, qPolyEval_apply, Finset.sum_eq_add ⟨3, by omega⟩ ⟨7, by omega⟩
    (by simp [Fin.ext_iff])]
  · simp
  · intro i _ ⟨h3, h7⟩
    simp [mt Fin.ext h3, mt Fin.ext h7]
  all_goals exact fun h ↦ (h (Finset.mem_univ _)).elim

private lemma cmpz8InvPoly_comp (hn : Module.finrank F E = 8) (θ' y : E) :
    cmpz8InvPoly (F := F) θ' (cmpzMap F 1 4 (by omega) θ' y) =
      (1 - θ' ^ (Nat.card F ^ 3 + Nat.card F ^ 7)) * y := by
  set q := Nat.card F
  rw [cmpz8InvPoly_apply hn, cmpzMap_apply (by omega) (by omega), pow_one]
  have h1 : (y ^ q + θ' * y ^ (q ^ 5)) ^ (q ^ 3) =
      y ^ (q ^ 4) + θ' ^ (q ^ 3) * y := by
    rw [qFrob_pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add,
      show 1 + 4 + 3 = 8 by norm_num, show 1 + 3 = 4 by norm_num, ← hn, pow_natCard_pow_finrank]
  have h2 : (y ^ q + θ' * y ^ (q ^ 5)) ^ (q ^ 7) =
      y + θ' ^ (q ^ 7) * y ^ (q ^ 4) := by
    rw [qFrob_pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add,
      show 1 + 7 = 8 by norm_num, ← hn, pow_natCard_pow_finrank,
      pow_natCard_pow_of_mod_eq (F := F) (k := 5 + 7) (k' := 4) (by rw [hn]) y]
  rw [h1, h2, pow_add]
  ring

private lemma cmpz8InvPoly_adjoint (hn : Module.finrank F E = 8) (θ' : E) :
    qAdjointCoeffs F (qCoeffs F (cmpz8InvPoly (F := F) θ')) =
      qCoeffs F (cmpzMap F 1 4 (by omega) ((-(θ' ^ (Nat.card F ^ 7))) ^ (Nat.card F ^ 5))) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : NeZero (Module.finrank F E) := ⟨by omega⟩
  have hq0 : Nat.card F ≠ 0 := Finite.card_pos.ne'
  ext i
  rw [qAdjointCoeffs_apply, cmpz8InvPoly, qCoeffs_qPolyEval, qCoeffs_cmpzMap]
  have hi_lt : i.1 < 8 := hn ▸ i.2
  have hneg_val : (-i).1 = (8 - i.1) % 8 := by
    rw [Fin.val_neg']
    simp only [hn]
  interval_cases hval : i.1
  · have hnv : (-i).1 = 0 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 7 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 6 := by rw [hneg_val]
    simp [hval, hnv, hq0]
  · have hnv : (-i).1 = 5 := by rw [hneg_val]
    simp [hval, hnv, hq0]
  · have hnv : (-i).1 = 4 := by rw [hneg_val]
    simp [hval, hnv, hq0]
  · have hnv : (-i).1 = 3 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 2 := by rw [hneg_val]
    simp [hval, hnv, hq0]
  · have hnv : (-i).1 = 1 := by rw [hneg_val]
    simp [hval, hnv, hq0]

/-- `1 - θ' ^ (q^3 + q^7) = 0 ↔ θ' ^ (q^4 + 1) = 1`. -/
theorem cmpz8_norm_frobenius_one_sub_pow_ne_zero {θ' : E} :
    1 - θ' ^ (Nat.card F ^ 3 + Nat.card F ^ 7) = 0 ↔ θ' ^ (Nat.card F ^ 4 + 1) = 1 := by
  set q := Nat.card F
  have hexp : q ^ 3 + q ^ 7 = (q ^ 4 + 1) * q ^ 3 := by ring
  rw [sub_eq_zero, eq_comm, hexp, pow_mul]
  constructor
  · intro h1
    have hq3 : (Projectivization.qFrob F E ^ 3) ((θ' ^ (q ^ 4 + 1)) : E) =
        (Projectivization.qFrob F E ^ 3) 1 := by
      simp only [AlgEquiv.coe_pow, Projectivization.qFrob_iterate_apply, one_pow]
      exact h1
    exact (Projectivization.qFrob F E ^ 3).injective hq3
  · intro h1
    rw [h1, one_pow]

/-- Anti-diagonal action identity: `pglAct (mk ⟨gl2Of 0 1 c 0 _, τ⟩) '' L_θ = L_{(c/w) • θ''}`
where `w = 1 - (τ θ) ^ (q^3 + q^7)` and `θ'' = (-(τ θ) ^ (q^7)) ^ (q^5)`. -/
theorem cmpz8_antidiag_pglAct_eq (hn : Module.finrank F E = 8)
    {θ c : E} (hc : c ≠ 0) (τ : RingAut E)
    (hw : 1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7) ≠ 0) :
    let w := 1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7)
    let θ'' := (-((τ θ) ^ (Nat.card F ^ 7))) ^ (Nat.card F ^ 5)
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc), τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E ((c / w) • cmpzMap F 1 4 (by omega) θ'') := by
  intro w θ''
  let gbar := cmpzMap F 1 4 (by omega) (τ θ)
  let h0 := cmpz8InvPoly (F := F) (τ θ)
  have hcomp : ∀ y : E, h0 (gbar y) = w * y := fun y ↦ cmpz8InvPoly_comp hn (τ θ) y
  have hgbar_inj : Function.Injective gbar := fun x y hxy ↦ by
    have h1 := congrArg h0 hxy
    rw [hcomp x, hcomp y] at h1
    exact mul_left_cancel₀ hw h1
  have hgbar_bij : Function.Bijective gbar := (Finite.injective_iff_bijective).mp hgbar_inj
  have hgbar_ne : ∀ y : E, y ≠ 0 → gbar y ≠ 0 :=
    fun y hy0 hz ↦ hy0 <| hgbar_inj (hz.trans (map_zero gbar).symm)
  have hact_h0 :
      pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc), τ⟩) ''
          qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
        qLinearSet E ((c / w) • h0) := by
    rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap4]
    refine ⟨fun y hy0 ↦ ?_, ?_⟩
    · rw [gl2Of_val_zero_zero, gl2Of_val_zero_one, zero_mul, one_mul, zero_add]
      exact hgbar_ne y hy0
    · ext z
      simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
        gl2Of_val_one_one, zero_mul, one_mul, add_zero, zero_add, mem_slopeSet_iff,
        LinearMap.smul_apply, smul_eq_mul]
      constructor
      · rintro ⟨y, hy0, rfl⟩
        refine ⟨gbar y, hgbar_ne y hy0, ?_⟩
        change (c / w) * h0 (gbar y) / gbar y = (c * y) / gbar y
        rw [hcomp y]
        field_simp [hw, hgbar_ne y hy0]
        exact div_self hw
      · rintro ⟨u, hu0, rfl⟩
        obtain ⟨y, rfl⟩ := hgbar_bij.2 u
        have hy0 : y ≠ 0 := fun hy ↦ hu0 (by rw [hy, map_zero])
        refine ⟨y, hy0, ?_⟩
        change (c * y) / gbar y = (c / w) * h0 (gbar y) / gbar y
        rw [hcomp y]
        field_simp [hw, hu0]
        exact (div_self hw).symm
  have hadj : qLinearSet E h0 = qLinearSet E (cmpzMap F 1 4 (by omega) θ'') := by
    have hq : qLinearSet E h0 =
        qLinearSet E (qPolyEval F (qAdjointCoeffs F (qCoeffs F h0))) := by
      have h := qLinearSet_qPolyEval_adjoint (F := F) (E := E) (qCoeffs F h0)
      rw [qPolyEval_qCoeffs] at h
      exact h.symm
    rw [hq, cmpz8InvPoly_adjoint hn (τ θ), qPolyEval_qCoeffs]
  exact hact_h0.trans (qLinearSet_smul_of_qLinearSet_eq hadj (c / w))

/-- Identities for the adjoint parameter `θ'' = (-(θ' ^ (q^7))) ^ (q^5)`. -/
theorem cmpz8_theta_adj_props (hn : Module.finrank F E = 8) (θ' : E) :
    let θ'' := (-((θ') ^ (Nat.card F ^ 7))) ^ (Nat.card F ^ 5)
    θ'' ^ (Nat.card F ^ 3) = -(θ' ^ (Nat.card F ^ 7)) ∧
      θ'' ^ (Nat.card F ^ 4 + 1) = θ' ^ (Nat.card F ^ 4 + 1) := by
  set q := Nat.card F
  intro θ''
  have h1 : θ'' ^ (q ^ 3) = -(θ' ^ (q ^ 7)) := by
    dsimp [θ'']
    rw [← pow_mul, ← pow_add, show 5 + 3 = 8 by norm_num, ← hn, pow_natCard_pow_finrank]
  have h2 : θ'' ^ (q ^ 4 + 1) = θ' ^ (q ^ 4 + 1) := by
    have hθ'' : θ'' = -(θ' ^ (q ^ 4)) := by
      dsimp [θ'']
      rw [neg_qFrob_pow, ← pow_mul, ← pow_add, show 7 + 5 = 12 by norm_num,
        pow_natCard_pow_mod, hn]
    rw [hθ'', neg_eq_neg_one_mul, mul_pow, neg_one_pow_natCard_pow_add_one (F := F) 4,
      one_mul, ← pow_mul, mul_add, mul_one, ← pow_add, pow_add, show 4 + 4 = 8 by norm_num,
      ← hn, pow_natCard_pow_finrank, ← pow_succ']
  exact ⟨h1, h2⟩

end Helpers

/-! ### 2. Classification of $\mathrm{P\Gamma L}$- and Relative Equivalence (`th:LP_n_8`) -/

section EquivalenceLP8

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [Finite E]

private lemma cmpz8_norm_eq_of_pglAct_eq (hn : Module.finrank F E = 8)
    {M : GL (Fin 2) E} {τ : RingAut E} {δ θ : E}
    (hrep : (M.val 0 0 = 1 ∧ M.val 0 1 = 0) ∨ M.val 0 1 = 1)
    (hEq : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) δ)) :
    ∃ σ : RingAut (IntermediateField.frobeniusPow F E 4),
      Algebra.norm (IntermediateField.frobeniusPow F E 4) δ =
        σ (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) ∧
      (σ = restrictFrobeniusPowRingAut (F := F) 4 τ ∨ σ = 1) := by
  let K := IntermediateField.frobeniusPow F E 4
  rcases hrep with ⟨ha, hb⟩ | hb
  · set c := M.val 1 0
    set d := M.val 1 1
    have hd0 : d ≠ 0 := by
      have hdet := gl2_det_ne_zero M
      simpa [ha, hb] using hdet
    have hL : qLinearSet E (cmpzMap F 1 4 (by omega) δ) =
        qLinearSet E (c • (LinearMap.id : E →ₗ[F] E) + d • cmpzMap F 1 4 (by omega) (τ θ)) := by
      rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap4] at hEq
      rw [qLinearSet_eq_iff_slopeSet_eq, ← hEq.2]
      ext z
      simp only [Set.mem_ofPred_eq, mem_slopeSet_iff, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, ha, hb, one_mul, zero_mul, add_zero]
      rfl
    have hc0 : c = 0 := by
      have h0 := coeff_zero_eq_of_qLinearSet_eq hL
      rw [qCoeffs_cmpzMap, qCoeffs_add_smul_id, qCoeffs_cmpzMap] at h0
      simpa using h0.symm
    rw [hc0, zero_smul, zero_add] at hL
    have hnormE := (cmpz8_coeff_d_eq_of_qLinearSet_eq_smul hn hd0 hL).2.2
    refine ⟨restrictFrobeniusPowRingAut (F := F) 4 τ, ?_, Or.inl rfl⟩
    rw [← ringAut_algebraNorm_frobeniusPow4 hn τ θ]
    apply K.subtype.injective
    change algebraMap K E (Algebra.norm K δ) = algebraMap K E (Algebra.norm K (τ θ))
    rw [algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn]
    exact hnormE
  · by_cases hNθ : Algebra.norm K θ = 1
    · by_cases hNδ : Algebra.norm K δ = 1
      · exact ⟨1, by rw [hNδ, hNθ, map_one], Or.inr rfl⟩
      · exfalso
        have hzero := cmpz_pgl_offdiag_zero_of_norms_ne_one (m := 4) (by omega) hn
          (by omega) (by omega) (Nat.coprime_one_left 4) (by omega) (by omega)
          (Nat.coprime_one_left 4) M τ (Or.inl hNδ) hb hEq
        rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap4] at hEq
        have hNτθ : (τ θ) ^ (Nat.card F ^ 4 + 1) = 1 :=
          (cmpz8_norm_tau_eq_one_iff hn τ θ).mpr hNθ
        obtain ⟨y, hy0, hy_ker⟩ := cmpz8_exists_ker_ne_zero_of_norm_eq_one hn hNτθ
        have hden := hEq.1 y hy0
        rw [hzero.1, hb, zero_mul, one_mul, zero_add, hy_ker] at hden
        exact hden rfl
    · have hzero := cmpz_pgl_offdiag_zero_of_norm_ne_one (m := 4) (by omega) hn
        (by omega) (by omega) (Nat.coprime_one_left 4) (by omega) (by omega)
        (Nat.coprime_one_left 4) M τ hNθ hb hEq
      set c := M.val 1 0
      have hc0 : c ≠ 0 := by
        have hdet := gl2_det_ne_zero M
        simpa [hzero.1, hzero.2, hb] using hdet
      have hM : M = gl2Of 0 1 c 0 (by simpa using hc0) :=
        Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [hzero.1, hzero.2, hb, c])
      have hNτθ : (τ θ) ^ (Nat.card F ^ 4 + 1) ≠ 1 :=
        mt (cmpz8_norm_tau_eq_one_iff hn τ θ).mp hNθ
      have hw : 1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7) ≠ 0 :=
        mt cmpz8_norm_frobenius_one_sub_pow_ne_zero.mp hNτθ
      rw [hM, cmpz8_antidiag_pglAct_eq hn hc0 τ hw] at hEq
      have hchat0 : c / (1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7)) ≠ 0 :=
        div_ne_zero hc0 hw
      have hnormE := (cmpz8_coeff_d_eq_of_qLinearSet_eq_smul hn hchat0 hEq.symm).2.2
      rw [(cmpz8_theta_adj_props hn (τ θ)).2] at hnormE
      refine ⟨restrictFrobeniusPowRingAut (F := F) 4 τ, ?_, Or.inl rfl⟩
      rw [← ringAut_algebraNorm_frobeniusPow4 hn τ θ]
      apply K.subtype.injective
      change algebraMap K E (Algebra.norm K δ) = algebraMap K E (Algebra.norm K (τ θ))
      rw [algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
        algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn]
      exact hnormE

private lemma cmpz8_pglAct_of_ringAut (hn : Module.finrank F E = 8)
    (τ : RingAut E) {δ θ : E}
    (hnorm : Algebra.norm (IntermediateField.frobeniusPow F E 4) δ =
      restrictFrobeniusPowRingAut (F := F) 4 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ)) :
    ∃ M : GL (Fin 2) E,
      pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
          qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
        qLinearSet E (cmpzMap F 1 4 (by omega) δ) := by
  have hnormE : δ ^ (Nat.card F ^ 4 + 1) = (τ θ) ^ (Nat.card F ^ 4 + 1) := by
    rw [← algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      ← algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      ringAut_algebraNorm_frobeniusPow4 hn τ θ, hnorm]
  by_cases hδ0 : δ = 0
  · have hθ0 : τ θ = 0 := by
      rw [hδ0, zero_pow (Nat.succ_ne_zero _)] at hnormE
      exact eq_zero_of_pow_eq_zero hnormE.symm
    have hθ : θ = 0 := τ.injective (hθ0.trans (map_zero τ).symm)
    subst hδ0 hθ
    refine ⟨1, ?_⟩
    rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap4, map_zero]
    refine ⟨fun y hy0 ↦ by simpa using hy0, ?_⟩
    ext z
    simp [mem_slopeSet_iff]
  · have hτθ0 : τ θ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (Nat.succ_ne_zero _)] at hnormE
      exact hδ0 (eq_zero_of_pow_eq_zero hnormE)
    have hdiv_pow : ((δ / τ θ) ^ (Nat.card F ^ 3)) ^ (Nat.card F ^ 4 + 1) = 1 := by
      rw [← pow_mul, mul_comm (Nat.card F ^ 3), pow_mul, div_pow, hnormE,
        div_self (pow_ne_zero _ hτθ0), one_pow]
    obtain ⟨α, hα⟩ := (pow_add_one_eq_one_iff_exists_units_pow_sub_one (F := F)
      (m := 4) (by omega) hn ((δ / τ θ) ^ (Nat.card F ^ 3))).mp hdiv_pow
    let d : E := (α : E) ^ (Nat.card F - 1)
    have hd0 : d ≠ 0 := pow_ne_zero _ α.ne_zero
    have hd_pow : d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
        (δ / τ θ) ^ (Nat.card F ^ 3) := by
      have hq1 : 1 ≤ Nat.card F := Finite.card_pos
      have hexp : (Nat.card F - 1) * (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
          Nat.card F ^ 4 - 1 := by
        zify [hq1, Nat.one_le_pow 4 (Nat.card F) hq1]; ring
      dsimp [d]
      rw [← pow_mul, hexp, hα]
    exact ⟨gl2Of 1 0 0 d (by simpa using hd0),
      cmpz8_diag_pglAct_eq hn hd0 τ
        (cmpz8_qLinearSet_eq_smul_of_pow hn hd0 hτθ0 hnormE hd_pow)⟩

/-- Theorem `th:LP_n_8` (`main.tex` lines 1024--1132), full $\mathrm{P\Gamma L}(2, q^8)$ version:
for all $\delta, \theta \in E$ (unconditionally, including $0$ and norm-$1$ parameters),
`qLinearSet E (cmpzMap F 1 4 _ δ)` and `qLinearSet E (cmpzMap F 1 4 _ θ)` are
$\mathrm{P\Gamma L}$-equivalent iff `N_{q^8/q^4}(δ) = σ (N_{q^8/q^4}(θ))` for some
`σ : RingAut (IntermediateField.frobeniusPow F E 4)`. -/
theorem cmpz8_pglEquiv_iff (hn : Module.finrank F E = 8) (δ θ : E) :
    pglEquiv (qLinearSet E (cmpzMap F 1 4 (by omega) δ))
        (qLinearSet E (cmpzMap F 1 4 (by omega) θ)) ↔
      ∃ σ : RingAut (IntermediateField.frobeniusPow F E 4),
        Algebra.norm (IntermediateField.frobeniusPow F E 4) δ =
          σ (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) := by
  constructor
  · rintro ⟨g, hg⟩
    have hg_inv : pglAct g⁻¹ '' qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
        qLinearSet E (cmpzMap F 1 4 (by omega) δ) := by
      rw [← hg, ← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one]
      simp
    obtain ⟨M, τ, hrep_eq, hrep⟩ := exists_normalized_pgl_rep g⁻¹
    rw [hrep_eq] at hg_inv
    obtain ⟨σ, hσ, -⟩ := cmpz8_norm_eq_of_pglAct_eq hn hrep hg_inv
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_eq (F := F) (E := E) 4 σ
    obtain ⟨M, hM⟩ := cmpz8_pglAct_of_ringAut hn τ (hτ ▸ hσ)
    have hM_inv : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩)⁻¹ ''
        qLinearSet E (cmpzMap F 1 4 (by omega) δ) =
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) := by
      rw [← hM, ← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one]
      simp
    exact ⟨_, hM_inv⟩

/-- Theorem `th:LP_n_8` (`main.tex` lines 1024--1132), relative
$\mathrm{PGL}(2, q^8) \rtimes \mathrm{Gal}(E / F)$ version: unconditionally for all
$\delta, \theta \in E$, `galPglEquiv F` holds iff `N_{q^8/q^4}(δ) = σ (N_{q^8/q^4}(θ))` for some
`σ : (IntermediateField.frobeniusPow F E 4) ≃ₐ[F] (IntermediateField.frobeniusPow F E 4)`. -/
theorem cmpz8_galPglEquiv_iff (hn : Module.finrank F E = 8) (δ θ : E) :
    galPglEquiv F (qLinearSet E (cmpzMap F 1 4 (by omega) δ))
        (qLinearSet E (cmpzMap F 1 4 (by omega) θ)) ↔
      ∃ σ : (IntermediateField.frobeniusPow F E 4) ≃ₐ[F]
          (IntermediateField.frobeniusPow F E 4),
        Algebra.norm (IntermediateField.frobeniusPow F E 4) δ =
          σ (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) := by
  let K := IntermediateField.frobeniusPow F E 4
  constructor
  · rintro ⟨g, hfix, hg⟩
    have hg_inv : pglAct (Matrix.mkProjectiveGammaLinear 2 E g⁻¹) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
        qLinearSet E (cmpzMap F 1 4 (by omega) δ) := by
      rw [map_inv, ← hg, ← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel,
        map_one]
      simp
    obtain ⟨M, τ, hrep_eq, hrep⟩ :=
      exists_normalized_pgl_rep (Matrix.mkProjectiveGammaLinear 2 E g⁻¹)
    have hτ_eq : τ = g⁻¹.right :=
      ((mkProjectiveGammaLinear_eq_iff M g⁻¹.left τ g⁻¹.right).mp hrep_eq.symm).1
    have hτ_fix : ∀ c : F, τ (algebraMap F E c) = algebraMap F E c := fun c ↦ by
      rw [hτ_eq]
      change g.right⁻¹ (algebraMap F E c) = algebraMap F E c
      apply g.right.injective
      change g.right (g.right.symm (algebraMap F E c)) = g.right (algebraMap F E c)
      rw [RingEquiv.apply_symm_apply, hfix c]
    rw [hrep_eq] at hg_inv
    obtain ⟨σ, hσ, hσ_cases⟩ := cmpz8_norm_eq_of_pglAct_eq hn hrep hg_inv
    rcases hσ_cases with rfl | rfl
    · let σAlg : K ≃ₐ[F] K :=
        { toRingEquiv := restrictFrobeniusPowRingAut (F := F) 4 τ
          commutes' := fun c ↦ K.subtype.injective (hτ_fix c) }
      exact ⟨σAlg, hσ⟩
    · exact ⟨1, hσ⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, hτ⟩ := exists_algEquiv_restrict_eq (F := F) (E := E) 4 σ
    have hnorm' : Algebra.norm K δ =
        restrictFrobeniusPowRingAut (F := F) 4 τ.toRingEquiv (Algebra.norm K θ) := by
      rw [hσ]
      exact (DFunLike.congr_fun hτ (Algebra.norm K θ)).symm
    obtain ⟨M, hM⟩ := cmpz8_pglAct_of_ringAut hn τ.toRingEquiv hnorm'
    let γ : Matrix.GammaLinearGroup 2 E := ⟨M, τ.toRingEquiv⟩
    refine ⟨γ⁻¹, fun c ↦ ?_, ?_⟩
    · change τ.toRingEquiv.symm (algebraMap F E c) = algebraMap F E c
      apply τ.injective
      change τ (τ.symm (algebraMap F E c)) = τ (algebraMap F E c)
      rw [AlgEquiv.apply_symm_apply, τ.commutes c]
    · rw [map_inv, ← hM, ← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel,
        map_one]
      simp

end EquivalenceLP8

end Papers.arxiv_2212_13037
