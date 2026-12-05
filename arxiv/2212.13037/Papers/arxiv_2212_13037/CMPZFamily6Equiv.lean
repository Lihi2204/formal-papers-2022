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
# Section 4 ($m = 3$): Equivalence Criterion for $\mathscr{F}_6$ (`th:LP_n_6`)

Formalization of the equivalence criterion (`th:LP_n_6`) and diagonal/off-diagonal normal-form
lemmas for the $m = 3$ family $f_\delta(x) = x^q + \delta x^{q^4}$ over $\mathbb{F}_{q^6}$ from
Section 4 (`main.tex` lines 816--934) of Wei Tang and Yue Zhou, *Equivalence and automorphism groups
of two families of maximum scattered linear sets* (`arXiv:2212.13037`).

## Main declarations

* `Papers.arxiv_2212_13037.cmpz6_pglEquiv_iff` and
  `Papers.arxiv_2212_13037.cmpz6_galPglEquiv_iff` (`th:LP_n_6`):
  unconditional $\mathrm{P\Gamma L}(2, q^6)$- and
  $\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(\mathbb{F}_{q^6}/\mathbb{F}_q)$-equivalence
  characterizations $N_{q^6/q^3}(\delta) = N_{q^6/q^3}(\theta)^\sigma$ for all
  $\delta, \theta \in E$ (including $\delta = \theta = 0$ and $N_{q^6/q^3} = 1$).
* `Papers.arxiv_2212_13037.cmpz6_diag_necessity`,
  `Papers.arxiv_2212_13037.cmpz6_diag_sufficiency`,
  `Papers.arxiv_2212_13037.cmpz6_case2_antiDiag_pglAct_eq`: reusable stabilizer normal-form
  lemmas used in `CMPZFamily6.lean` for repaired `th:Aut_6`.

## Formalization Notes

* `th:LP_n_6` (`main.tex` line 836): writes $\tau \in \mathrm{Aut}(\mathbb{F}_{q^3})$ instead of
  $\tau \in \mathrm{Aut}(\mathbb{F}_{q^6})$, and Case 2 assumes Lemma `d=0` without excluding
  $N_{q^6/q^3}(\delta) = N_{q^6/q^3}(\theta) = 1$; the theorem statement still holds
  unconditionally for all $\delta, \theta \in \mathbb{F}_{q^6}$.

## Source correspondence

* `main.tex` lines 816--934: Theorem `th:LP_n_6` and Remark `re:F6_equiv`.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators

/-! ### 1. Shared Frobenius, Adjoint, and Galois Lifting Helpers -/

section SharedHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma qFrob_neg {t : ℕ} (x : E) : (-x) ^ (Nat.card F ^ t) = -(x ^ (Nat.card F ^ t)) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_neg, Projectivization.qFrob_pow_apply]

private lemma qFrob_pow_add {t : ℕ} (x y : E) :
    (x + y) ^ (Nat.card F ^ t) = x ^ (Nat.card F ^ t) + y ^ (Nat.card F ^ t) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_add,
    Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]

/-- Conjugating `cmpzMap F 1 3 _ δ` by `τ : RingAut E` yields `cmpzMap F 1 3 _ (τ δ)`. -/
theorem conjRingAut_cmpzMap6 (hn : Module.finrank F E = 6) (δ : E) (τ : RingAut E) :
    conjRingAut F τ (cmpzMap F 1 3 (by omega) δ) = cmpzMap F 1 3 (by omega) (τ δ) := by
  ext x
  rw [conjRingAut_apply, cmpzMap_apply (by omega) (by omega),
    cmpzMap_apply (by omega) (by omega), map_add, map_mul, map_pow, map_pow, τ.apply_symm_apply]

/-- Equivariance of `Algebra.norm (IntermediateField.frobeniusPow F E 3)` under `τ : RingAut E`.
-/
theorem ringAut_algebraNorm3 [Finite F] (hn : Module.finrank F E = 6) (τ : RingAut E)
    (x : E) :
    Algebra.norm (IntermediateField.frobeniusPow F E 3) (τ x) =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) x) := by
  let K := IntermediateField.frobeniusPow F E 3
  apply K.subtype.injective
  change algebraMap K E (Algebra.norm K (τ x)) = τ (algebraMap K E (Algebra.norm K x))
  rw [algebraMap_norm_frobeniusPow_half (by omega) hn,
    algebraMap_norm_frobeniusPow_half (by omega) hn, map_pow]

/-- `Algebra.norm (IntermediateField.frobeniusPow F E 3) x = 0 ↔ x = 0`. -/
theorem algebraNorm3_eq_zero_iff [Finite F] (hn : Module.finrank F E = 6) (x : E) :
    Algebra.norm (IntermediateField.frobeniusPow F E 3) x = 0 ↔ x = 0 := by
  let K := IntermediateField.frobeniusPow F E 3
  rw [← K.subtype.injective.eq_iff, map_zero]
  change algebraMap K E (Algebra.norm K x) = 0 ↔ x = 0
  rw [algebraMap_norm_frobeniusPow_half (by omega) hn]
  exact pow_eq_zero_iff (Nat.succ_ne_zero _)

/-- Norm equality `N_{q^6/q^3}(δ) = (N_{q^6/q^3}(θ))^(τ|_K)` iff `δ^(q^3 + 1) = (τ θ)^(q^3 + 1)`.
-/
theorem restrict3_norm_eq_iff [Finite F] (hn : Module.finrank F E = 6) (τ : RingAut E)
    (δ θ : E) :
    Algebra.norm (IntermediateField.frobeniusPow F E 3) δ =
        restrictFrobeniusPowRingAut (F := F) 3 τ
          (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) ↔
      δ ^ (Nat.card F ^ 3 + 1) = (τ θ) ^ (Nat.card F ^ 3 + 1) := by
  let K := IntermediateField.frobeniusPow F E 3
  rw [← ringAut_algebraNorm3 hn τ θ, ← K.subtype.injective.eq_iff]
  change algebraMap K E (Algebra.norm K δ) = algebraMap K E (Algebra.norm K (τ θ)) ↔ _
  rw [algebraMap_norm_frobeniusPow_half (by omega) hn,
    algebraMap_norm_frobeniusPow_half (by omega) hn]

private lemma exists_algEquiv_restrict_eq [Finite F]
    (σ : (IntermediateField.frobeniusPow F E 3) ≃ₐ[F] (IntermediateField.frobeniusPow F E 3)) :
    ∃ τ : E ≃ₐ[F] E,
      ∀ x : IntermediateField.frobeniusPow F E 3, τ (x : E) = (σ x : E) := by
  let K := IntermediateField.frobeniusPow F E 3
  let _ : Fintype F := Fintype.ofFinite F
  have _ : Finite K := Subtype.finite
  have _ : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  have _ : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K).2 σ
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ k.1, fun x ↦ ?_⟩
  have h1 : σ x = (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ k.1) x :=
    (DFunLike.congr_fun hk x).symm
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, h1, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ← Nat.card_eq_fintype_card,
    IntermediateField.coe_pow]

/-- Norm preservation `((-(x ^ (q^5))) ^ (q^4)) ^ (q^3 + 1) = x ^ (q^3 + 1)` in degree 6. -/
theorem neg_pow_q5_q4_norm (hn : Module.finrank F E = 6) (x : E) :
    ((-(x ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4)) ^ (Nat.card F ^ 3 + 1) =
      x ^ (Nat.card F ^ 3 + 1) := by
  set q := Nat.card F
  have h1 : (-(x ^ (q ^ 5))) ^ (q ^ 4) = -(x ^ (q ^ 3)) := by
    rw [qFrob_neg, ← pow_mul, ← pow_add, show 5 + 4 = 9 by norm_num, pow_natCard_pow_mod, hn]
  rw [h1, neg_eq_neg_one_mul, mul_pow, neg_one_pow_natCard_pow_add_one (F := F) 3, one_mul,
    ← pow_mul, mul_add, mul_one, pow_add x, ← pow_add q, show 3 + 3 = 6 by norm_num, ← hn,
    pow_natCard_pow_finrank, mul_comm x, ← pow_succ]

end SharedHelpers

/-! ### 2. Diagonal (`b = 0`) Necessity and Sufficiency Helpers -/

section CaseOneHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- Diagonal (`b = 0`) necessity for `m = 3` CMPZ linear sets. -/
theorem cmpz6_diag_necessity [Finite F] (hn : Module.finrank F E = 6)
    {M : GL (Fin 2) E} (ha : M.val 0 0 = 1) (hb : M.val 0 1 = 0) (τ : RingAut E) {δ θ : E}
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 3 (by omega) δ)) :
    M.val 1 0 = 0 ∧ M.val 1 1 ≠ 0 ∧
      M.val 1 1 ^ (Nat.card F ^ 2 + Nat.card F + 1) * (τ θ) ^ (Nat.card F ^ 2) =
        δ ^ (Nat.card F ^ 2) ∧
      (δ = 0 ↔ θ = 0) ∧
      Algebra.norm (IntermediateField.frobeniusPow F E 3) δ =
        restrictFrobeniusPowRingAut (F := F) 3 τ
          (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) := by
  set q := Nat.card F
  set c := M.val 1 0
  set d := M.val 1 1
  have hd0 : d ≠ 0 := by
    have hdet := gl2_det_ne_zero M
    rw [ha, hb, one_mul, zero_mul, sub_zero] at hdet
    exact hdet
  rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap6 hn θ τ] at hact
  have hL : qLinearSet E (c • (LinearMap.id : E →ₗ[F] E) + d • cmpzMap F 1 3 (by omega) (τ θ)) =
      qLinearSet E (cmpzMap F 1 3 (by omega) δ) := by
    rw [qLinearSet_eq_iff_slopeSet_eq, ← hact.2]
    ext z
    simp only [Set.mem_ofPred_eq, mem_slopeSet_iff, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, ha, hb, one_mul, zero_mul, add_zero, c, d]
  have hc0 : c = 0 := by
    have h0 := coeff_zero_eq_of_qLinearSet_eq hL
    rw [qCoeffs_add_smul_id, qCoeffs_cmpzMap, qCoeffs_cmpzMap] at h0
    simpa [hn] using h0
  have hL' : qLinearSet E (d • cmpzMap F 1 3 (by omega) (τ θ)) =
      qLinearSet E (cmpzMap F 1 3 (by omega) δ) := by
    simpa [hc0] using hL
  have hk2 : d ^ (q ^ 2 + q + 1) * (τ θ) ^ (q ^ 2) = δ ^ (q ^ 2) := by
    have h2 := coeff_triple_eq_of_qLinearSet_eq hL' (le_refl 2) (by omega : 2 < Module.finrank F E)
    simp only [qCoeffs_smul_eq, qCoeffs_cmpzMap, hn] at h2
    norm_num at h2
    convert h2 using 1
    ring
  have hzero_iff : δ = 0 ↔ θ = 0 := by
    have hq2_pos : q ^ 2 ≠ 0 := pow_ne_zero 2 Finite.card_pos.ne'
    have hdp : d ^ (q ^ 2 + q + 1) ≠ 0 := pow_ne_zero _ hd0
    constructor
    · intro hδ0
      rw [hδ0, zero_pow hq2_pos] at hk2
      exact (map_eq_zero τ).mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hk2).resolve_left hdp))
    · intro hθ0
      rw [hθ0, map_zero, zero_pow hq2_pos, mul_zero] at hk2
      exact eq_zero_of_pow_eq_zero hk2.symm
  have hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) δ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) := by
    rw [restrict3_norm_eq_iff hn]
    by_cases hθ0 : θ = 0
    · have hδ0 := hzero_iff.mpr hθ0
      simp [hδ0, hθ0]
    · have hδ0 : δ ≠ 0 := mt hzero_iff.mp hθ0
      have hτθ0 : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ0
      have hL_poly :
          qLinearSet E (qPolyEval F
              (fun i ↦ if i.1 = 1 then d else if i.1 = 4 then d * τ θ else 0)) =
            qLinearSet E (qPolyEval F
              (fun i ↦ if i.1 = 1 then 1 else if i.1 = 4 then δ else 0)) := by
        have h1 : qPolyEval F (fun i ↦ if i.1 = 1 then d else if i.1 = 4 then d * τ θ else 0) =
            d • cmpzMap F 1 3 (by omega) (τ θ) := by
          rw [← qPolyEval_qCoeffs F (d • cmpzMap F 1 3 (by omega) (τ θ)), qCoeffs_smul_eq,
            qCoeffs_cmpzMap]
          congr 1; ext i; dsimp only; split_ifs <;> simp
        have h2 : qPolyEval F (fun i ↦ if i.1 = 1 then 1 else if i.1 = 4 then δ else 0) =
            cmpzMap F 1 3 (by omega) δ := by
          rw [← qPolyEval_qCoeffs F (cmpzMap F 1 3 (by omega) δ), qCoeffs_cmpzMap]
        rw [h1, h2]
        exact hL'
      have hD6 := cmpz_six_norm_coeff_eq_of_qLinearSet_eq hn d (d * τ θ) 1 δ hL_poly
      have hq1 : 1 ≤ q := Finite.card_pos
      have hq2 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
      have hdiv : d ^ (q ^ 2 + q + 1) = (δ / τ θ) ^ (q ^ 2) := by
        rw [div_pow]
        exact eq_div_of_mul_eq (pow_ne_zero _ hτθ0) hk2
      have hD6_div : d ^ (q ^ 4 + q ^ 2 + 1) = (δ / τ θ) ^ (q ^ 4 + q ^ 2 + 1) := by
        rw [mul_pow] at hD6
        rw [div_pow]
        exact eq_div_of_mul_eq (pow_ne_zero _ hτθ0) hD6
      have hexp1 : (q ^ 2 + q + 1) * (q ^ 2 - q + 1) = q ^ 4 + q ^ 2 + 1 := by
        zify [hq1, hq2]; ring
      have hexp2 : q ^ 2 * (q ^ 2 - q + 1) + (q ^ 3 + 1) = q ^ 4 + q ^ 2 + 1 := by
        zify [hq1, hq2]; ring
      have hpow_cmp : (δ / τ θ) ^ (q ^ 2 * (q ^ 2 - q + 1)) * (δ / τ θ) ^ (q ^ 3 + 1) =
          (δ / τ θ) ^ (q ^ 2 * (q ^ 2 - q + 1)) * 1 := by
        calc (δ / τ θ) ^ (q ^ 2 * (q ^ 2 - q + 1)) * (δ / τ θ) ^ (q ^ 3 + 1)
            = (δ / τ θ) ^ (q ^ 4 + q ^ 2 + 1) := by rw [← pow_add, hexp2]
          _ = d ^ (q ^ 4 + q ^ 2 + 1) := hD6_div.symm
          _ = (d ^ (q ^ 2 + q + 1)) ^ (q ^ 2 - q + 1) := by rw [← pow_mul, hexp1]
          _ = ((δ / τ θ) ^ (q ^ 2)) ^ (q ^ 2 - q + 1) := by rw [hdiv]
          _ = (δ / τ θ) ^ (q ^ 2 * (q ^ 2 - q + 1)) * 1 := by rw [← pow_mul, mul_one]
      have hquot1 : (δ / τ θ) ^ (q ^ 3 + 1) = 1 :=
        mul_left_cancel₀ (pow_ne_zero _ (div_ne_zero hδ0 hτθ0)) hpow_cmp
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hτθ0)] at hquot1
      exact hquot1
  exact ⟨hc0, hd0, hk2, hzero_iff, hN⟩

private lemma cmpz6_diag_sufficiency_of_unit [Finite F] (hn : Module.finrank F E = 6)
    {δ θ d : E} (hθ : θ ≠ 0) (hd0 : d ≠ 0) (τ : RingAut E) (α : Eˣ)
    (hα_d : (α : E) ^ (Nat.card F - 1) = d)
    (hd : d ^ (Nat.card F ^ 2 + Nat.card F + 1) = (δ / τ θ) ^ (Nat.card F ^ 2))
    (hN : δ ^ (Nat.card F ^ 3 + 1) = (τ θ) ^ (Nat.card F ^ 3 + 1)) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd0), τ⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 3 (by omega) δ) := by
  set q := Nat.card F
  have hq1 : 1 ≤ q := Finite.card_pos
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1
  have hq4 : q ≤ q ^ 4 := Nat.le_self_pow (by omega) q
  have hτθ0 : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hα_q : (α : E) ^ q = d * (α : E) := by
    calc (α : E) ^ q = (α : E) ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq1]
      _ = (α : E) ^ (q - 1) * (α : E) := by rw [pow_succ]
      _ = d * (α : E) := by rw [hα_d]
  have hα_q4_sub : (α : E) ^ (q ^ 4 - q) * δ = τ θ := by
    have hexp : q ^ 4 - q = (q - 1) * (q * (q ^ 2 + q + 1)) := by
      zify [hq1, hq2, hq3, hq4]; ring
    have hpow : (α : E) ^ (q ^ 4 - q) = (δ / τ θ) ^ (q ^ 3) := by
      rw [hexp, pow_mul, hα_d, mul_comm q, pow_mul, hd, ← pow_mul, ← pow_succ]
    rw [hpow, div_pow, div_mul_eq_mul_div, ← pow_succ, hN, pow_succ, mul_div_cancel_left₀ _
      (pow_ne_zero _ hτθ0)]
  have hf_mul : ∀ x : E,
      cmpzMap F 1 3 (by omega) δ ((α : E) * x) =
        d * (α : E) * cmpzMap F 1 3 (by omega) (τ θ) x := fun x ↦ by
    rw [cmpzMap_apply (by omega) (by omega), cmpzMap_apply (by omega) (by omega),
      mul_pow, mul_pow, pow_one,
      show (α : E) ^ (q ^ (1 + 3)) = (α : E) ^ q * (α : E) ^ (q ^ 4 - q) by
        rw [← pow_add, show 1 + 3 = 4 by norm_num, Nat.add_sub_cancel' hq4],
      hα_q]
    calc d * (α : E) * x ^ q + δ * (d * (α : E) * (α : E) ^ (q ^ 4 - q) * x ^ (q ^ 4))
        = d * (α : E) * (x ^ q + ((α : E) ^ (q ^ 4 - q) * δ) * x ^ (q ^ 4)) := by ring
      _ = d * (α : E) * (x ^ q + τ θ * x ^ (q ^ 4)) := by rw [hα_q4_sub]
  rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap6 hn θ τ]
  refine ⟨fun y hy0 ↦ by simpa using hy0, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
    gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add, mem_slopeSet_iff]
  constructor
  · rintro ⟨y, hy0, rfl⟩
    refine ⟨(α : E) * y, mul_ne_zero α.ne_zero hy0, ?_⟩
    rw [hf_mul y]
    field_simp [α.ne_zero, hy0]
  · rintro ⟨x, hx0, rfl⟩
    refine ⟨(α : E)⁻¹ * x, mul_ne_zero (inv_ne_zero α.ne_zero) hx0, ?_⟩
    have hx_eq := hf_mul ((α : E)⁻¹ * x)
    rw [← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul] at hx_eq
    rw [hx_eq]
    field_simp [α.ne_zero, hx0]

/-- Diagonal sufficiency for `m = 3`: given `N(δ) = τ|_K(N(θ))` and
`d^(q^2 + q + 1) = (δ / τ θ)^(q^2)`, `diag(1, d) ∘ τ` maps `L_{θ}` onto `L_{δ}`. -/
theorem cmpz6_diag_sufficiency [Finite F] (hn : Module.finrank F E = 6)
    {δ θ d : E} (hθ : θ ≠ 0) (hd0 : d ≠ 0) (τ : RingAut E)
    (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) δ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ))
    (hd : d ^ (Nat.card F ^ 2 + Nat.card F + 1) = (δ / τ θ) ^ (Nat.card F ^ 2)) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd0), τ⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 3 (by omega) δ) := by
  set q := Nat.card F
  have hN_pow : δ ^ (q ^ 3 + 1) = (τ θ) ^ (q ^ 3 + 1) := (restrict3_norm_eq_iff hn τ δ θ).mp hN
  have hτθ0 : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hnorm_d : Algebra.norm F d = 1 := by
    let _ : Fintype F := Fintype.ofFinite F
    apply (algebraMap F E).injective
    rw [map_one, FiniteField.algebraMap_norm_eq_pow_sum, hn]
    have hsum : ∑ i ∈ Finset.range 6, Nat.card F ^ i = (q ^ 2 + q + 1) * (q ^ 3 + 1) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    rw [hsum, pow_mul, hd, ← pow_mul, mul_comm (q ^ 2), pow_mul, div_pow, hN_pow,
      div_self (pow_ne_zero _ hτθ0), one_pow]
  obtain ⟨α, hα⟩ := (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one d).mp hnorm_d
  exact cmpz6_diag_sufficiency_of_unit hn hθ hd0 τ α hα hd hN_pow

private lemma cmpz6_diag_exists_sufficiency [Finite F] (hn : Module.finrank F E = 6)
    {δ θ : E} (hθ : θ ≠ 0) (τ : RingAut E)
    (hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) δ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ)) :
    ∃ d : E, ∃ hd0 : d ≠ 0,
      pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd0), τ⟩) ''
          qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
        qLinearSet E (cmpzMap F 1 3 (by omega) δ) := by
  set q := Nat.card F
  have hq1 : 1 ≤ q := Finite.card_pos
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1
  have hN_pow : δ ^ (q ^ 3 + 1) = (τ θ) ^ (q ^ 3 + 1) := (restrict3_norm_eq_iff hn τ δ θ).mp hN
  have hτθ0 : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hquot : ((δ / τ θ) ^ (q ^ 2)) ^ (q ^ 3 + 1) = 1 := by
    rw [← pow_mul, mul_comm (q ^ 2), pow_mul, div_pow, hN_pow,
      div_self (pow_ne_zero _ hτθ0), one_pow]
  obtain ⟨α, hα⟩ := (pow_add_one_eq_one_iff_exists_units_pow_sub_one (F := F) (E := E)
    (by omega : 0 < 3) hn ((δ / τ θ) ^ (q ^ 2))).mp hquot
  let d : E := (α : E) ^ (q - 1)
  have hd0 : d ≠ 0 := pow_ne_zero _ α.ne_zero
  have hd : d ^ (q ^ 2 + q + 1) = (δ / τ θ) ^ (q ^ 2) := by
    have hexp : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by zify [hq1, hq2, hq3]; ring
    dsimp [d]
    rw [← pow_mul, hexp, hα]
  exact ⟨d, hd0, cmpz6_diag_sufficiency_of_unit hn hθ hd0 τ α rfl hd hN_pow⟩

end CaseOneHelpers

/-! ### 3. Off-Diagonal (`b = 1`) Inverse and Kernel Helpers -/

section CaseTwoInverseHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- When `θ' ≠ 0` has `(θ')^(q^3 + 1) = 1`, `cmpzMap F 1 3 _ θ'` has a nonzero kernel element. -/
theorem exists_ne_zero_cmpzMap_eq_zero_of_norm_eq_one [Finite F]
    (hn : Module.finrank F E = 6) {θ' : E} (hθ' : θ' ≠ 0) (hN : θ' ^ (Nat.card F ^ 3 + 1) = 1) :
    ∃ y : E, y ≠ 0 ∧ cmpzMap F 1 3 (by omega) θ' y = 0 := by
  set q := Nat.card F
  have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q Finite.card_pos
  have hneg : (-θ'⁻¹) ^ (q ^ 3 + 1) = 1 := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_natCard_pow_add_one (F := F) 3, one_mul,
      inv_pow, hN, inv_one]
  obtain ⟨u, hu⟩ := (pow_add_one_eq_one_iff_exists_units_pow_sub_one (F := F) (E := E)
    (by omega : 0 < 3) hn (-θ'⁻¹)).mp hneg
  let y : E := (u : E) ^ (q ^ 5)
  refine ⟨y, pow_ne_zero _ u.ne_zero, ?_⟩
  rw [cmpzMap_apply (by omega) (by omega)]
  have hyq : y ^ q = (u : E) := by
    dsimp [y]
    rw [← pow_mul, ← pow_succ, show 5 + 1 = 6 by norm_num, ← hn, pow_natCard_pow_finrank]
  have hyq4 : y ^ (q ^ (1 + 3)) = (u : E) ^ (q ^ 3) := by
    rw [show 1 + 3 = 1 + 3 by rfl, pow_add, pow_one, pow_mul, hyq]
  have huq3 : (u : E) ^ (q ^ 3) = (u : E) * (-θ'⁻¹) := by
    calc (u : E) ^ (q ^ 3) = (u : E) ^ (q ^ 3 - 1 + 1) := by rw [Nat.sub_add_cancel hq3]
      _ = (u : E) * (u : E) ^ (q ^ 3 - 1) := by rw [pow_succ']
      _ = (u : E) * (-θ'⁻¹) := by rw [hu]
  rw [pow_one, hyq, hyq4, huq3]
  field_simp [hθ']
  ring

variable (F) in
private noncomputable def cmpz6InvPoly (hn : Module.finrank F E = 6) (θ' : E) : E →ₗ[F] E :=
  qPolyEval F (fun i ↦
    let j := Fin.cast hn i
    if j.1 = 2 then -(θ' ^ (Nat.card F ^ 5)) else if j.1 = 5 then 1 else 0)

private lemma cmpz6InvPoly_apply (hn : Module.finrank F E = 6) (θ' x : E) :
    cmpz6InvPoly F hn θ' x = -(θ' ^ (Nat.card F ^ 5)) * x ^ (Nat.card F ^ 2) +
      x ^ (Nat.card F ^ 5) := by
  rw [cmpz6InvPoly, qPolyEval_apply]
  have hne : (⟨2, by omega⟩ : Fin (Module.finrank F E)) ≠ ⟨5, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  rw [Finset.sum_eq_add ⟨2, by omega⟩ ⟨5, by omega⟩ hne]
  · simp
  · intro i _ ⟨h2, h5⟩
    have hi2 : i.1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
    have hi5 : i.1 ≠ 5 := fun h ↦ h5 (Fin.ext h)
    simp [hi2, hi5]
  · simp
  · simp

private lemma qCoeffs_cmpz6InvPoly (hn : Module.finrank F E = 6) (θ' : E) :
    qCoeffs F (cmpz6InvPoly F hn θ') =
      fun i ↦ if i.1 = 2 then -(θ' ^ (Nat.card F ^ 5)) else if i.1 = 5 then 1 else 0 := by
  rw [cmpz6InvPoly, qCoeffs_qPolyEval]
  rfl

private lemma cmpz6InvPoly_comp_cmpzMap (hn : Module.finrank F E = 6) (θ' x : E) :
    cmpz6InvPoly F hn θ' (cmpzMap F 1 3 (by omega) θ' x) =
      (1 - θ' ^ (Nat.card F ^ 2 + Nat.card F ^ 5)) * x := by
  set q := Nat.card F
  rw [cmpz6InvPoly_apply, cmpzMap_apply (by omega) (by omega), pow_one,
    qFrob_pow_add, qFrob_pow_add, mul_pow, mul_pow]
  have h12 : (x ^ q) ^ (q ^ 2) = x ^ (q ^ 3) := by rw [← pow_mul, ← pow_succ']
  have h42 : (x ^ (q ^ 4)) ^ (q ^ 2) = x := by
    rw [← pow_mul, ← pow_add, show 4 + 2 = 6 by norm_num, ← hn, pow_natCard_pow_finrank]
  have h15 : (x ^ q) ^ (q ^ 5) = x := by
    rw [← pow_mul, ← pow_succ', show 1 + 5 = 6 by norm_num, ← hn, pow_natCard_pow_finrank]
  have h45 : (x ^ (q ^ 4)) ^ (q ^ 5) = x ^ (q ^ 3) := by
    rw [← pow_mul, ← pow_add, show 4 + 5 = 9 by norm_num, pow_natCard_pow_mod, hn]
  have hθ5 : (θ' ^ (q ^ 5)) * (θ' ^ (q ^ 2)) = θ' ^ (q ^ 2 + q ^ 5) := by
    rw [← pow_add, add_comm]
  rw [h12, h42, h15, h45]
  linear_combination -x * hθ5

private lemma qAdjointCoeffs_cmpz6InvPoly (hn : Module.finrank F E = 6) (θ' : E) :
    qAdjointCoeffs F (qCoeffs F (cmpz6InvPoly F hn θ')) =
      qCoeffs F (cmpzMap F 1 3 (by omega) ((-(θ' ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4))) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
  have hq0 : Nat.card F ≠ 0 := Finite.card_pos.ne'
  ext i
  rw [qAdjointCoeffs_apply, qCoeffs_cmpz6InvPoly, qCoeffs_cmpzMap]
  have hi_lt : i.1 < 6 := hn ▸ i.2
  have hneg_val : (-i).1 = (6 - i.1) % 6 := by
    rw [Fin.val_neg']
    simp only [hn]
  interval_cases hval : i.1
  · have hnv : (-i).1 = 0 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 5 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 4 := by rw [hneg_val]
    simp [hval, hnv, hq0]
  · have hnv : (-i).1 = 3 := by rw [hneg_val]
    simp [hval, hnv, hq0]
  · have hnv : (-i).1 = 2 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 1 := by rw [hneg_val]
    simp [hval, hnv, hq0]

/-- Action of an anti-diagonal `0, 1, c, 0` matrix with `τ : RingAut E` on the $m = 3$ CMPZ
linear set. -/
theorem cmpz6_case2_antiDiag_pglAct_eq (hn : Module.finrank F E = 6)
    {θ c : E} (hc0 : c ≠ 0) (τ : RingAut E)
    (hden : 1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) ≠ 0) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc0), τ⟩) ''
        qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E
        ((c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))) •
          cmpzMap F 1 3 (by omega) ((-(τ θ ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4))) := by
  let denom := 1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5)
  let fbar := cmpzMap F 1 3 (by omega) (τ θ)
  let h₀ := cmpz6InvPoly F hn (τ θ)
  have hf_inj : Function.Injective fbar := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 := congrArg h₀ hx
    rw [map_zero, cmpz6InvPoly_comp_cmpzMap hn (τ θ) x] at h0
    exact (mul_eq_zero.mp h0).resolve_left hden
  have hf_bij : Function.Bijective fbar := (Finite.injective_iff_bijective).mp hf_inj
  have hact_inv : pglAct (Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of 0 1 c 0 (by simpa using hc0), τ⟩) '' qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E ((c / denom) • h₀) := by
    rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap6 hn θ τ]
    refine ⟨fun y hy0 hz ↦ hy0 (hf_inj ?_), ?_⟩
    · simp only [gl2Of_val_zero_zero, gl2Of_val_zero_one, zero_mul, one_mul, zero_add] at hz
      rw [map_zero]
      exact hz
    ext z
    simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
      gl2Of_val_one_one, zero_mul, one_mul, add_zero, zero_add, mem_slopeSet_iff,
      LinearMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨y, hy0, rfl⟩
      refine ⟨fbar y, fun hz ↦ hy0 (hf_inj (hz.trans (map_zero fbar).symm)), ?_⟩
      change (c / denom) * h₀ (fbar y) / fbar y = (c * y) / fbar y
      rw [cmpz6InvPoly_comp_cmpzMap hn (τ θ) y]
      dsimp only [denom]
      field_simp [hden]
    · rintro ⟨w, hw0, rfl⟩
      obtain ⟨y, hy⟩ := hf_bij.2 w
      have hy0 : y ≠ 0 := fun h0 ↦ hw0 (by rw [← hy, h0, map_zero])
      refine ⟨y, hy0, ?_⟩
      change (c * y) / fbar y = (c / denom) * h₀ w / w
      rw [← hy, cmpz6InvPoly_comp_cmpzMap hn (τ θ) y]
      dsimp only [denom]
      field_simp [hden]
  have hadj : qLinearSet E h₀ =
      qLinearSet E (cmpzMap F 1 3 (by omega) ((-(τ θ ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4))) := by
    have hq : qLinearSet E h₀ =
        qLinearSet E (qPolyEval F (qAdjointCoeffs F (qCoeffs F h₀))) := by
      have h := qLinearSet_qPolyEval_adjoint (F := F) (E := E) (qCoeffs F h₀)
      rw [qPolyEval_qCoeffs] at h
      exact h.symm
    rw [hq, qAdjointCoeffs_cmpz6InvPoly, qPolyEval_qCoeffs]
  exact hact_inv.trans (qLinearSet_smul_of_qLinearSet_eq hadj (c / denom))

end CaseTwoInverseHelpers

/-! ### 4. Equivalence of $\mathscr{F}_6$ Linear Sets (`th:LP_n_6`) -/

section EquivalenceThm6

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma cmpz6_norm_eq_of_pglAct [Finite F] (hn : Module.finrank F E = 6)
    (g : Matrix.ProjectiveGammaLinearGroup 2 E) {M₀ : GL (Fin 2) E} {τ : RingAut E}
    (hg : g = Matrix.mkProjectiveGammaLinear 2 E ⟨M₀, τ⟩) {δ θ : E}
    (hact : pglAct g '' qLinearSet E (cmpzMap F 1 3 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 3 (by omega) δ)) :
    Algebra.norm (IntermediateField.frobeniusPow F E 3) δ =
      restrictFrobeniusPowRingAut (F := F) 3 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) := by
  obtain ⟨M, τ', hg', ⟨ha, hb⟩ | hb⟩ := exists_normalized_pgl_rep g
  · obtain ⟨rfl, _⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp (hg.symm.trans hg')
    rw [hg'] at hact
    exact (cmpz6_diag_necessity hn ha hb τ hact).2.2.2.2
  · obtain ⟨rfl, _⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp (hg.symm.trans hg')
    by_cases hN :
        Algebra.norm (IntermediateField.frobeniusPow F E 3) δ = 1 ∧
          Algebra.norm (IntermediateField.frobeniusPow F E 3) θ = 1
    · rw [hN.1, hN.2, map_one]
    · have hN_or : Algebra.norm (IntermediateField.frobeniusPow F E 3) δ ≠ 1 ∨
          Algebra.norm (IntermediateField.frobeniusPow F E 3) θ ≠ 1 := by
        by_contra hcon; push Not at hcon; exact hN hcon
      rw [hg'] at hact
      have ha0d0 := cmpz_pgl_offdiag_zero_of_norms_ne_one (by omega : 3 ≤ 3) hn le_rfl (by omega)
        (by decide) le_rfl (by omega) (by decide) M τ hN_or hb hact
      have hθ_ne1 : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ ≠ 1 := by
        intro h1
        have hθ0 : θ ≠ 0 := by
          intro h0; subst h0; rw [(algebraNorm3_eq_zero_iff hn 0).mpr rfl] at h1
          exact zero_ne_one h1
        have hτθ0 : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ0
        have hτθ_pow : (τ θ) ^ (Nat.card F ^ 3 + 1) = 1 := by
          rw [← (norm_frobeniusPow_half_eq_one_iff (F := F) (by omega) hn (τ θ)),
            ringAut_algebraNorm3 hn τ θ, h1, map_one]
        obtain ⟨y, hy0, hyz⟩ := exists_ne_zero_cmpzMap_eq_zero_of_norm_eq_one hn hτθ0 hτθ_pow
        have hdenom := ((pglAct_qLinearSet_eq_iff M τ _ _).mp hact).1 y hy0
        rw [conjRingAut_cmpzMap6 hn θ τ, ha0d0.1, hb, zero_mul, one_mul, zero_add, hyz] at hdenom
        exact hdenom rfl
      have hden : 1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) ≠ 0 := by
        intro h0
        have h1 : (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5) = 1 := (sub_eq_zero.mp h0).symm
        have heq_frob : (Projectivization.qFrob F E ^ 2)
            ((τ θ) ^ (Nat.card F ^ 3 + 1)) = (Projectivization.qFrob F E ^ 2) 1 := by
          rw [map_one, AlgEquiv.coe_pow, Projectivization.qFrob_iterate_apply, ← pow_mul, add_mul,
            one_mul, mul_comm (Nat.card F ^ 3), ← pow_add, show 3 + 2 = 5 by norm_num,
            add_comm (Nat.card F ^ 5), h1]
        have hτθ_pow : (τ θ) ^ (Nat.card F ^ 3 + 1) = 1 :=
          (Projectivization.qFrob F E ^ 2).injective heq_frob
        have hnorm1 : Algebra.norm (IntermediateField.frobeniusPow F E 3) (τ θ) = 1 :=
          (norm_frobeniusPow_half_eq_one_iff (F := F) (by omega) hn (τ θ)).mpr hτθ_pow
        rw [ringAut_algebraNorm3 hn τ θ] at hnorm1
        exact hθ_ne1 ((restrictFrobeniusPowRingAut (F := F) 3 τ).injective
          (hnorm1.trans (map_one _).symm))
      set c := M.val 1 0
      have hc0 : c ≠ 0 := by
        intro hc
        have hdet := gl2_det_ne_zero M
        simp [ha0d0.1, ha0d0.2, hb, show M.val 1 0 = 0 from hc] at hdet
      have hM : M = gl2Of 0 1 c 0 (by simpa using hc0) := by
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [ha0d0.1, hb, ha0d0.2, c]
      rw [hM] at hact
      have hanti := (cmpz6_case2_antiDiag_pglAct_eq hn hc0 τ hden).symm.trans hact
      set chat := c / (1 - (τ θ) ^ (Nat.card F ^ 2 + Nat.card F ^ 5))
      have hchat0 : chat ≠ 0 := div_ne_zero hc0 hden
      have hdiag_act : pglAct (Matrix.mkProjectiveGammaLinear 2 E
            ⟨gl2Of 1 0 0 chat (by simpa using hchat0), 1⟩) ''
            qLinearSet E
              (cmpzMap F 1 3 (by omega) ((-(τ θ ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4))) =
          qLinearSet E (cmpzMap F 1 3 (by omega) δ) := by
        rw [← hanti, pglAct_qLinearSet_eq_iff]
        refine ⟨fun y hy0 ↦ by simpa using hy0, ?_⟩
        ext z
        have h1 : conjRingAut F (1 : RingAut E)
            (cmpzMap F 1 3 (by omega)
              ((-(τ θ ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4))) =
            cmpzMap F 1 3 (by omega)
              ((-(τ θ ^ (Nat.card F ^ 5))) ^ (Nat.card F ^ 4)) := by
          ext x; rfl
        simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one,
          gl2Of_val_one_zero, gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add, h1,
          mem_slopeSet_iff, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
      have hN_res := (cmpz6_diag_necessity hn (gl2Of_val_zero_zero _ _ _ _ _)
        (gl2Of_val_zero_one _ _ _ _ _) 1 hdiag_act).2.2.2.2
      rw [restrict3_norm_eq_iff hn] at hN_res ⊢
      simpa [neg_pow_q5_q4_norm hn (τ θ)] using hN_res

/-- Theorem `th:LP_n_6` (`main.tex` lines 816--930) for full
$\mathrm{P\Gamma L}(2, q^6)$-equivalence, valid unconditionally for all $\delta, \theta \in E$
(including $\delta = \theta = 0$ and $N_{q^6/q^3} = 1$). -/
theorem cmpz6_pglEquiv_iff [Finite F] (hn : Module.finrank F E = 6) (δ θ : E) :
    pglEquiv (qLinearSet E (cmpzMap F 1 3 (by omega) δ))
        (qLinearSet E (cmpzMap F 1 3 (by omega) θ)) ↔
      ∃ σ : RingAut (IntermediateField.frobeniusPow F E 3),
        Algebra.norm (IntermediateField.frobeniusPow F E 3) δ =
          σ (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨⟨M₀, τ⟩, h⟩ := QuotientGroup.mk'_surjective _ g
    have hnorm := cmpz6_norm_eq_of_pglAct hn g h.symm hg
    refine ⟨(restrictFrobeniusPowRingAut (F := F) 3 τ).symm, ?_⟩
    exact ((RingEquiv.symm_apply_eq _).mpr hnorm).symm
  · rintro ⟨σ, hσ⟩
    by_cases hδ0 : δ = 0
    · have hθ0 : θ = 0 := by
        rw [← algebraNorm3_eq_zero_iff hn θ]
        apply σ.injective
        rw [← hσ, map_zero, (algebraNorm3_eq_zero_iff hn δ).mpr hδ0]
      subst hδ0 hθ0
      exact ⟨1, by simp⟩
    · obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_eq (F := F) (E := E) 3 σ.symm
      have hN : Algebra.norm (IntermediateField.frobeniusPow F E 3) θ =
          restrictFrobeniusPowRingAut (F := F) 3 τ
            (Algebra.norm (IntermediateField.frobeniusPow F E 3) δ) := by
        rw [hτ, hσ, σ.symm_apply_apply]
      obtain ⟨d, hd0, hact⟩ := cmpz6_diag_exists_sufficiency hn hδ0 τ hN
      exact ⟨_, hact⟩

/-- Theorem `th:LP_n_6` (`main.tex` lines 816--930) for relative
$\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(E / F)$-equivalence, valid unconditionally for all
$\delta, \theta \in E$. -/
theorem cmpz6_galPglEquiv_iff [Finite F] (hn : Module.finrank F E = 6) (δ θ : E) :
    galPglEquiv F (qLinearSet E (cmpzMap F 1 3 (by omega) δ))
        (qLinearSet E (cmpzMap F 1 3 (by omega) θ)) ↔
      ∃ σ : (IntermediateField.frobeniusPow F E 3) ≃ₐ[F]
          (IntermediateField.frobeniusPow F E 3),
        Algebra.norm (IntermediateField.frobeniusPow F E 3) δ =
          σ (Algebra.norm (IntermediateField.frobeniusPow F E 3) θ) := by
  let K := IntermediateField.frobeniusPow F E 3
  constructor
  · rintro ⟨⟨M₀, τ⟩, hτF, hg⟩
    have hnorm := cmpz6_norm_eq_of_pglAct hn _ rfl hg
    let σAlg : K ≃ₐ[F] K :=
      { toRingEquiv := restrictFrobeniusPowRingAut (F := F) 3 τ
        commutes' := fun c ↦ by
          apply K.subtype.injective
          change (restrictFrobeniusPowRingAut (F := F) 3 τ (algebraMap F K c) : E) =
            (algebraMap F K c : E)
          rw [coe_restrictFrobeniusPowRingAut]
          exact hτF c }
    refine ⟨σAlg.symm, ?_⟩
    exact ((AlgEquiv.symm_apply_eq σAlg).mpr hnorm).symm
  · rintro ⟨σ, hσ⟩
    by_cases hδ0 : δ = 0
    · have hθ0 : θ = 0 := by
        rw [← algebraNorm3_eq_zero_iff hn θ]
        apply σ.injective
        rw [← hσ, map_zero, (algebraNorm3_eq_zero_iff hn δ).mpr hδ0]
      subst hδ0 hθ0
      exact ⟨1, fun c ↦ rfl, by simp⟩
    · obtain ⟨τ, hτ⟩ := exists_algEquiv_restrict_eq (F := F) (E := E) σ.symm
      have hN : Algebra.norm K θ =
          restrictFrobeniusPowRingAut (F := F) 3 τ.toRingEquiv (Algebra.norm K δ) := by
        apply K.subtype.injective
        change (Algebra.norm K θ : E) =
          (restrictFrobeniusPowRingAut (F := F) 3 τ.toRingEquiv (Algebra.norm K δ) : E)
        rw [coe_restrictFrobeniusPowRingAut]
        change (Algebra.norm K θ : E) = τ ((Algebra.norm K δ : E))
        rw [hτ, hσ, σ.symm_apply_apply]
      obtain ⟨d, hd0, hact⟩ := cmpz6_diag_exists_sufficiency hn hδ0 τ.toRingEquiv hN
      exact ⟨⟨gl2Of 1 0 0 d (by simpa using hd0), τ.toRingEquiv⟩, τ.commutes, hact⟩

end EquivalenceThm6

end Papers.arxiv_2212_13037
