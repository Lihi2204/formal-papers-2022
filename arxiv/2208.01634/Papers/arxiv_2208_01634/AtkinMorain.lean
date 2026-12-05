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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Papers.arxiv_2208_01634.CriteriaAndTwists
public import Papers.arxiv_2208_01634.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Decidable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_01634.CMDescent
import Papers.arxiv_2208_01634.CMIntegrality
import Papers.arxiv_2208_01634.CryptoPrimeWitness
import Papers.arxiv_2208_01634.EndomorphismRational
import Papers.arxiv_2208_01634.EndomorphismReduction
import Papers.arxiv_2208_01634.PrimeFieldDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Theorem 2 (Atkin–Morain), Definition 5 (Class Number), and Concrete Witnesses

Completes the unconditional proof of Theorem 2 (Atkin–Morain, §4.1.1, Eq. (5)) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), formalizes Definition 5
(Class Number, §2.2), provides compiling Case-1 counterexamples for the implicit
assumptions `D > 0` and `p ≥ 5` (for short Weierstrass form) in Theorem 2, and establishes
non-degenerate intended-domain joint witnesses for all main definitions and theorems.

## Main definitions

* `Papers.arxiv_2208_01634.cmFieldClassNumber`: class number of a number field
  (re-exporting `NumberField.classNumber`).
* `Papers.arxiv_2208_01634.HasFaithfulLiftOver`: a prime-field elliptic curve `E / 𝔽_p` admits
  a faithful CM lift over a number field `M` (an integral model over `𝓞 M` with good reduction
  matching `E.j` at a prime above `p`, and a geometric degree-`p` endomorphism realizing `E`'s
  Frobenius trace).
* `Papers.arxiv_2208_01634.minFaithfulLiftDegree`: the minimum degree `[M : ℚ]` of a number
  field over which `E` admits a faithful lift (§2.2, Definition 5).

## Main results

* `Papers.arxiv_2208_01634.theorem_2_atkin_morain_shortWeierstrass`: for every prime `p ≥ 5`
  and integers `D > 0`, `t`, `s` with `4 p = t² + D s²`, there exists a short Weierstrass
  elliptic curve `y² = x³ + a x + b` over `𝔽_p` of order `p + 1 - t`.
* `Papers.arxiv_2208_01634.theorem_2_atkin_morain`: for every odd prime `p ≥ 3` and integers
  `D > 0`, `t`, `s` with `4 p = t² + D s²`, there exists an elliptic curve over `𝔽_p` of order
  `p + 1 - t`.
* `Papers.arxiv_2208_01634.theorem_2_nonpos_D_counterexample` and
  `Papers.arxiv_2208_01634.theorem_2_p3_shortWeierstrass_counterexample`: Case-1 Formalization
  Notes counterexamples documenting the necessity of `D > 0` and (for short Weierstrass models)
  `p ≥ 5`.
* `Papers.arxiv_2208_01634.witness_discreteLog`,
  `Papers.arxiv_2208_01634.witness_supersingular_and_embeddingDegree`,
  `Papers.arxiv_2208_01634.witness_anomalous`,
  `Papers.arxiv_2208_01634.witness_classNumber_and_faithfulLift`, and
  `Papers.arxiv_2208_01634.witness_C1_C2_C3_cryptographic`: unconditional non-degenerate
  intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2208_01634

open NumberField IsDedekindDomain ValuativeRel WeierstrassCurve
open scoped NumberField WeierstrassCurve

universe u

/-! ### Part A: Local-Field DVR Coincidence and Theorem 2 for `p ≥ 5` -/

section LocalBridge

/-- Over a finite extension `L / K` of a nonarchimedean local field `K`, any discrete valuation
ring `S` with fraction field `L` dominating `𝒪[K]` via a local homomorphism coincides with the
canonical ring of integers `𝒪[L]`. -/
private lemma isInteger_iff_mem_integerRing_of_localHom
    {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension K L]
    {S : Type u} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra S L] [IsFractionRing S L]
    [Algebra 𝒪[K] S] [IsLocalHom (algebraMap 𝒪[K] S)]
    (hcompat :
      (algebraMap S L).comp (algebraMap 𝒪[K] S) = (algebraMap K L).comp (algebraMap 𝒪[K] K))
    (x : L) :
    IsLocalization.IsInteger S x ↔ x ∈ 𝒪[L] := by
  have hsub : ∀ y : L, y ∈ 𝒪[L] → IsLocalization.IsInteger S y := by
    intro y hy
    have hintK : IsIntegral 𝒪[K] y := by
      rw [TauCeti.integerRing_eq_integralClosure K L] at hy
      exact hy
    obtain ⟨f, hf_mon, hfy⟩ := hintK
    have hintS : IsIntegral S y := by
      refine ⟨f.map (algebraMap 𝒪[K] S), hf_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map, hcompat]
      have htower : (algebraMap K L).comp (algebraMap 𝒪[K] K) = algebraMap 𝒪[K] L := by
        ext a; exact (IsScalarTower.algebraMap_apply 𝒪[K] K L a).symm
      rw [htower]
      exact hfy
    exact IsIntegrallyClosed.isIntegral_iff.mp hintS
  refine ⟨fun hx => ?_, hsub x⟩
  by_contra hnot
  rcases hx with ⟨s, hs⟩
  have hx0 : x ≠ 0 := by intro h0; rw [h0] at hnot; exact hnot (𝒪[L].zero_mem)
  have hv_gt : 1 < valuation L x := not_le.mp hnot
  have hv_inv_lt : valuation L x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hv_gt
  have hinv_mem : x⁻¹ ∈ 𝒪[L] := le_of_lt hv_inv_lt
  obtain ⟨t, ht⟩ := hsub x⁻¹ hinv_mem
  have hst : s * t = 1 := by
    apply IsFractionRing.injective S L
    rw [map_mul, hs, ht, mul_inv_cancel₀ hx0, map_one]
  have ht_unit : IsUnit t := ⟨⟨t, s, by rw [mul_comm, hst], hst⟩, rfl⟩
  obtain ⟨π₀, hπ₀_irr⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπ₀_ne : (π₀ : K) ≠ 0 := fun h0 => hπ₀_irr.ne_zero (Subtype.ext h0)
  have hπL_ne : algebraMap K L (π₀ : K) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hπ₀_ne
  have hinv_abs_lt : (TauCeti.normalizedAbsoluteValue L x⁻¹ : ℝ) < 1 := by
    exact_mod_cast (TauCeti.normalizedAbsoluteValue_lt_one_iff x⁻¹).mpr hv_inv_lt
  have hπ_abs_pos :
      (0 : ℝ) < (TauCeti.normalizedAbsoluteValue L (algebraMap K L (π₀ : K)) : ℝ) := by
    exact_mod_cast (TauCeti.normalizedAbsoluteValue L).pos hπL_ne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hπ_abs_pos hinv_abs_lt
  let y : L := (x⁻¹) ^ k / algebraMap K L (π₀ : K)
  have hy_mem : y ∈ 𝒪[L] := by
    rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
    have hdiv : (TauCeti.normalizedAbsoluteValue L y : ℝ) ≤ 1 := by
      dsimp only [y]
      rw [map_div₀, map_pow, NNRat.cast_div, NNRat.cast_pow]
      exact (div_le_one hπ_abs_pos).mpr hk.le
    exact_mod_cast hdiv
  obtain ⟨u, hu⟩ := hsub y hy_mem
  have hrel : t ^ k = algebraMap 𝒪[K] S π₀ * u := by
    apply IsFractionRing.injective S L
    have hπ_eq : algebraMap S L (algebraMap 𝒪[K] S π₀) = algebraMap K L (π₀ : K) :=
      RingHom.congr_fun hcompat π₀
    rw [map_pow, ht, map_mul, hπ_eq, hu]
    dsimp only [y]
    rw [mul_div_cancel₀ _ hπL_ne]
  have hπS_unit : IsUnit (algebraMap 𝒪[K] S π₀) :=
    isUnit_of_mul_isUnit_left (hrel ▸ ht_unit.pow k)
  exact hπ₀_irr.not_isUnit (isUnit_of_map_unit (algebraMap 𝒪[K] S) π₀ hπS_unit)

/-- `4 p = t² + D s²` with prime `p` and `D > 0` implies `t² < 4 p`. -/
private lemma sq_lt_four_mul_of_cm_eq {p : ℕ} (hp : p.Prime) {D t s : ℤ} (hD : 0 < D)
    (h4p : 4 * (p : ℤ) = t ^ 2 + D * s ^ 2) :
    t ^ 2 < 4 * (p : ℤ) := by
  by_cases hs : s = 0
  · exfalso
    rw [hs, zero_pow two_ne_zero, mul_zero, add_zero] at h4p
    have h2t : (2 : ℤ) ∣ t := by
      have h2t2 : (2 : ℤ) ∣ t ^ 2 := ⟨2 * (p : ℤ), by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow h2t2
    obtain ⟨m, rfl⟩ := h2t
    have hp_sq : (p : ℤ) = m ^ 2 := by linarith
    have hp_nat : p = m.natAbs ^ 2 := by
      have h1 : (p : ℤ) = (m.natAbs : ℤ) ^ 2 := by rw [hp_sq, Int.natAbs_sq]
      exact_mod_cast h1
    have hsq_p : m.natAbs * m.natAbs = p := by rw [← sq, hp_nat]
    rcases (Nat.dvd_prime hp).mp ⟨m.natAbs, hsq_p.symm⟩ with hm1 | hmp
    · rw [hm1, mul_one] at hsq_p; exact hp.ne_one hsq_p.symm
    · rw [hmp] at hsq_p
      have h1 : p * p = p * 1 := by rw [mul_one]; exact hsq_p
      exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos h1)
  · have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    nlinarith

/-- Conjugation of an endomorphism along a variable change `C • W₁ = W₂` preserves degree and
the quadratic relation `φ² - t φ + p = 0`. -/
private lemma conjugate_cm_end {L : Type*} [Field L]
    {W₁ W₂ : WeierstrassCurve L} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : VariableChange L) (hC : C • W₁ = W₂)
    {p : ℕ} {t : ℤ} (φ : TauCeti.Isogeny.Hom W₁.toAffine W₁.toAffine)
    (hdeg : φ.degree = p) (hφ : φ ^ 2 - t • φ + (p : ℤ) • 1 = 0) :
    ∃ φ' : TauCeti.Isogeny.Hom W₂.toAffine W₂.toAffine,
      φ'.degree = p ∧ φ' ^ 2 - t • φ' + (p : ℤ) • 1 = 0 := by
  have hC_aff : C • W₁.toAffine = W₂.toAffine := congrArg WeierstrassCurve.toAffine hC
  have hCinv_aff : C⁻¹ • W₂.toAffine = W₁.toAffine := by rw [← hC_aff, inv_smul_smul]
  let α : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine :=
    TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny C hC_aff)
  let β : TauCeti.Isogeny.Hom W₂.toAffine W₁.toAffine :=
    TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny C⁻¹ hCinv_aff)
  have hβα : β.comp α = 1 := by
    dsimp only [α, β]
    rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      TauCeti.Isogeny.variableChangeIsogeny_inv_comp,
      ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
  have hαβ : α.comp β = 1 := by
    dsimp only [α, β]
    rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.variableChangeIsogeny_comp,
      show TauCeti.Isogeny.variableChangeIsogeny (C * C⁻¹) (by rw [mul_smul, hCinv_aff, hC_aff]) =
        TauCeti.Isogeny.id W₂.toAffine by
        rw [← TauCeti.Isogeny.variableChangeIsogeny_one (one_smul _ _)]
        exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr (mul_inv_cancel C),
      ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
  let φ' : TauCeti.Isogeny.Hom W₂.toAffine W₂.toAffine := (α.comp φ).comp β
  refine ⟨φ', ?_, ?_⟩
  · simp [φ', α, β, TauCeti.Isogeny.Hom.degree_comp, TauCeti.Isogeny.Hom.degree_ofIsogeny,
      TauCeti.Isogeny.degree_variableChangeIsogeny, hdeg]
  · have hsq : φ' ^ 2 = (α.comp (φ ^ 2)).comp β := by
      rw [sq, sq, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.mul_def]
      dsimp only [φ']; simp only [TauCeti.Isogeny.Hom.comp_assoc]
      rw [← TauCeti.Isogeny.Hom.comp_assoc β α, hβα, TauCeti.Isogeny.Hom.one_def,
        TauCeti.Isogeny.Hom.id_comp]
    have hconj : (α.comp (φ ^ 2 - t • φ + (p : ℤ) • 1)).comp β =
        φ' ^ 2 - t • φ' + (p : ℤ) • 1 := by
      simp only [TauCeti.Isogeny.Hom.comp_add, TauCeti.Isogeny.Hom.comp_sub,
        TauCeti.Isogeny.Hom.add_comp, TauCeti.Isogeny.Hom.sub_comp,
        TauCeti.Isogeny.Hom.comp_zsmul, TauCeti.Isogeny.Hom.zsmul_comp,
        ← hsq, TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.comp_id, hαβ]
      rfl
    rw [← hconj, hφ, TauCeti.Isogeny.Hom.comp_zero, TauCeti.Isogeny.Hom.zero_comp]

/-- **Theorem 2 (Atkin–Morain, short Weierstrass form for `p ≥ 5`)** (§4.1.1,
Eq. (5)): for every prime `p ≥ 5` and integers `D > 0`, `t`, `s` satisfying `4 p = t² + D s²`,
there exists a short Weierstrass elliptic curve `E : y² = x³ + a x + b` over `𝔽_p` with
`#E(𝔽_p) = p + 1 - t`. -/
theorem theorem_2_atkin_morain_shortWeierstrass
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {D : ℤ} (hD : 0 < D) {t s : ℤ} (h4p : 4 * (p : ℤ) = t ^ 2 + D * s ^ 2) :
    ∃ a b : ZMod p, (shortWeierstrass a b).IsElliptic ∧
      (Nat.card (shortWeierstrass a b).toAffine.Point : ℤ) = (p : ℤ) + 1 - t := by
  have hp : p.Prime := Fact.out
  have ht : t ^ 2 < 4 * (p : ℤ) := sq_lt_four_mul_of_cm_eq hp hD h4p
  -- Steps 1–3: CM curve `E_M` and endomorphism `φ_M` over a number field `M`.
  obtain ⟨M, hM_fin, E_M, hE_M_ell, _, φ_M_iso, hφ_M_deg, hφ_M_quad⟩ :=
    exists_numberField_cm_curve hp ht
  have _ : NumberField M := ⟨⟩
  let φ_M : TauCeti.Isogeny.Hom E_M.toAffine E_M.toAffine :=
    TauCeti.Isogeny.Hom.ofIsogeny φ_M_iso
  -- Step 4: Integrality of `E_M.j` over `ℤ`.
  have hj_int : IsIntegral ℤ E_M.j := isIntegral_j_of_cm_end E_M ht φ_M hφ_M_quad
  -- Choose a height-one prime `v` of `𝓞 M` lying above `p`.
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp_prime_int.ne_zero).mpr hp_prime_int
  have hker : RingHom.ker (algebraMap ℤ (𝓞 M)) ≤ Ideal.span {(p : ℤ)} := by
    intro a ha
    have ha0 : a = 0 := by simpa using ha
    rw [ha0]; exact Ideal.zero_mem _
  obtain ⟨Q, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) (Ideal.span {(p : ℤ)}) hker
  have hp_mem_Q : (p : 𝓞 M) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by rw [hQ_under]; exact Ideal.subset_span rfl
    simpa [Ideal.mem_comap] using hmem
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_mem_Q
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp_mem_Q)
  let v : HeightOneSpectrum (𝓞 M) := ⟨Q, hQ_prime, hQ_ne_bot⟩
  -- Complete `M` at `v` to a nonarchimedean local field `K` of residue characteristic `p`.
  let K := v.adicCompletion M
  have _ : Finite ((𝓞 M) ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : IsNonarchimedeanLocalField K := v.isNonarchimedeanLocalField_adicCompletion
  have hcharK : CharP 𝓀[K] p := by
    have hdvd : ringChar 𝓀[K] ∣ p := v.ringChar_residueField_adicCompletion_dvd_iff.mpr hp_mem_Q
    have hne1 : ringChar 𝓀[K] ≠ 1 := fun h1 => by
      have hspec := ringChar.spec 𝓀[K] 1
      rw [h1] at hspec
      have h0 : (1 : 𝓀[K]) = 0 := by simpa using hspec.mpr dvd_rfl
      exact one_ne_zero h0
    have hrc : ringChar 𝓀[K] = p := ((Nat.dvd_prime hp).mp hdvd).resolve_left hne1
    exact ringChar.eq_iff.mp hrc
  have _ : (E_M⁄K).IsElliptic :=
    ⟨by change IsUnit (E_M.map (algebraMap M K)).Δ; rw [map_Δ]; exact E_M.isUnit_Δ.map _⟩
  have hjK_int : IsLocalization.IsInteger 𝒪[K] (E_M⁄K).j := by
    let jO : 𝓞 M := ⟨E_M.j, hj_int⟩
    refine ⟨⟨algebraMap (𝓞 M) K jO, v.algebraMap_mem_integer_adicCompletion jO⟩, ?_⟩
    change algebraMap (𝓞 M) K jO = (E_M.map (algebraMap M K)).j
    rw [WeierstrassCurve.map_j, IsScalarTower.algebraMap_apply (𝓞 M) M K jO]
    rfl
  -- Step 5a: Potential good reduction over a finite extension `L / K` and DVR `S = 𝒪[L]`.
  have hpot : (E_M⁄K).HasPotentialGoodReduction 𝒪[K] :=
    WeierstrassCurve.hasPotentialGoodReduction_of_isInteger_j 𝒪[K] hjK_int
  obtain ⟨L, _, _, _, S, _, _, _, _, _, _, _, hcompat, hgood_S⟩ :=
    WeierstrassCurve.hasPotentialGoodReduction_iff.mp hpot
  let _ : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel K L
  let _ : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology K L
  have _ : IsNonarchimedeanLocalField L := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
  have _ : ValuativeExtension K L := TauCeti.algebraicExtension_valuativeExtension K L
  have _ : CharP 𝓀[L] p := (RingHom.charP_iff_charP (algebraMap 𝓀[K] 𝓀[L]) p).mp hcharK
  have hSO : ∀ x : L, IsLocalization.IsInteger S x ↔ x ∈ 𝒪[L] :=
    isInteger_iff_mem_integerRing_of_localHom hcompat
  let eSO : S ≃+* 𝒪[L] := RingEquiv.ofBijective
    ({ toFun := fun s => ⟨algebraMap S L s, (hSO _).mp ⟨s, rfl⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ a b) } : S →+* 𝒪[L])
    ⟨fun a b hab => IsFractionRing.injective S L (congrArg Subtype.val hab),
     fun ⟨x, hx⟩ => by obtain ⟨s, hs⟩ := (hSO x).mpr hx; exact ⟨s, Subtype.ext hs⟩⟩
  let W_min := ((E_M⁄K)⁄L).minimal S
  let W_S : WeierstrassCurve S := W_min.integralModel S
  have hW_S_Δ : IsUnit W_S.Δ :=
    (WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ S W_min).mp hgood_S
  let W_O : WeierstrassCurve 𝒪[L] := W_S.map eSO.toRingHom
  have hW_O_Δ : IsUnit W_O.Δ := by
    rw [WeierstrassCurve.map_Δ]; exact hW_S_Δ.map _
  have hW_O_base : W_O.baseChange L = W_min := by
    have hcomp : (algebraMap 𝒪[L] L).comp eSO.toRingHom = algebraMap S L := by
      ext s; rfl
    change (W_S.map eSO.toRingHom).map (algebraMap 𝒪[L] L) = W_min
    rw [WeierstrassCurve.map_map, hcomp]
    exact WeierstrassCurve.baseChange_integralModel_eq S W_min
  have _ : IsMinimal 𝒪[L] (W_O.baseChange L) :=
    WeierstrassCurve.isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ 𝒪[L] W_O (Or.inl hW_O_Δ)
  have _ : (W_O.baseChange L).IsElliptic :=
    ⟨by change IsUnit (W_O.map (algebraMap 𝒪[L] L)).Δ; rw [map_Δ]; exact hW_O_Δ.map _⟩
  have hgood_O : (W_O.baseChange L).HasGoodReduction 𝒪[L] := by
    rw [WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] (W_O.baseChange L),
      WeierstrassCurve.integralModel_baseChange_self W_O]
    exact hW_O_Δ
  -- Base-change `φ_M` to `(E_M⁄K)⁄L` and conjugate to `W_O.baseChange L = W_min`.
  have _ : ((E_M⁄K)⁄L).IsElliptic :=
    ⟨by change IsUnit ((E_M⁄K).map (algebraMap K L)).Δ
        rw [map_Δ]; exact (E_M⁄K).isUnit_Δ.map _⟩
  let φ_K : TauCeti.Isogeny.Hom (E_M⁄K).toAffine (E_M⁄K).toAffine := φ_M.map (algebraMap M K)
  have hφ_K_deg : φ_K.degree = p :=
    (TauCeti.Isogeny.Hom.degree_map φ_M (algebraMap M K)).trans <| by
      dsimp only [φ_M]; rw [TauCeti.Isogeny.Hom.degree_ofIsogeny, hφ_M_deg]
  have hφ_K_quad : φ_K ^ 2 - t • φ_K + (p : ℤ) • 1 = 0 := by
    have h := congrArg (TauCeti.Isogeny.Hom.mapRingHom (W₁ := E_M.toAffine) (algebraMap M K))
      hφ_M_quad
    simp only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero,
      TauCeti.Isogeny.Hom.mapRingHom_apply] at h
    exact h
  let φ_EL : TauCeti.Isogeny.Hom ((E_M⁄K)⁄L).toAffine ((E_M⁄K)⁄L).toAffine :=
    φ_K.map (algebraMap K L)
  have hφ_EL_deg : φ_EL.degree = p :=
    (TauCeti.Isogeny.Hom.degree_map φ_K (algebraMap K L)).trans hφ_K_deg
  have hφ_EL_quad : φ_EL ^ 2 - t • φ_EL + (p : ℤ) • 1 = 0 := by
    have h := congrArg (TauCeti.Isogeny.Hom.mapRingHom (W₁ := (E_M⁄K).toAffine) (algebraMap K L))
      hφ_K_quad
    simp only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero,
      TauCeti.Isogeny.Hom.mapRingHom_apply] at h
    exact h
  obtain ⟨C_min, hC_min⟩ := WeierstrassCurve.exists_smul_eq_minimal S ((E_M⁄K)⁄L)
  obtain ⟨φ_W, hφ_W_deg, hφ_W_quad⟩ :=
    conjugate_cm_end C_min (hC_min.trans hW_O_base.symm) φ_EL hφ_EL_deg hφ_EL_quad
  -- Step 5b: Reduce `(W_O.baseChange L, φ_W)` to `(E_k, φ_k)` over `𝓀[L]`.
  obtain ⟨E_k, _, _, φ_k, hφ_k_deg, hφ_k_quad⟩ :=
    exists_reduction_cm_end hp hp5 ht (W_O.baseChange L) hgood_O φ_W hφ_W_deg hφ_W_quad
  -- Step 6: Descend `(E_k, φ_k)` to a short-NF elliptic curve `E' / ZMod p` with trace `t`.
  obtain ⟨E', hE'_ell, hE'_short, hE'_tr⟩ :=
    exists_primeField_curve_of_cm_end hp5 E_k φ_k hφ_k_deg hφ_k_quad
  have hE'_eq : E' = shortWeierstrass E'.a₄ E'.a₆ := by
    ext
    · exact hE'_short.a₁
    · exact hE'_short.a₂
    · exact hE'_short.a₃
    · rfl
    · rfl
  refine ⟨E'.a₄, E'.a₆, hE'_eq ▸ hE'_ell, ?_⟩
  rw [← hE'_eq]
  have htr := E'.frobeniusTrace_eq_card_point
  rw [hE'_tr, Nat.card_zmod] at htr
  linarith

end LocalBridge

/-! ### Part B: `p = 3` Models, Full Theorem 2, and Case-1 Counterexamples -/

section Theorem2Full

private theorem fact_prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem natCard_point_eq_one_add_finset_card_atkin {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter fun xy : F × F => W.toAffine.Equation xy.1 xy.2).card := by
  rw [WeierstrassCurve.Affine.natCard_point_eq_one_add_equation W.toAffine W.isUnit_Δ.ne_zero]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Explicit elliptic curves over `𝔽_3` realizing every Hasse-interval trace `t ∈ [-3, 3]`. -/
private lemma exists_zmod3_curve_of_trace {t : ℤ} (ht : t ^ 2 < 12) :
    ∃ E : WeierstrassCurve (ZMod 3), E.IsElliptic ∧
      (Nat.card E.toAffine.Point : ℤ) = 4 - t := by
  let _ : Fact (Nat.Prime 3) := fact_prime_three
  have hcases : t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
    have hlt : -4 < t ∧ t < 4 := ⟨by nlinarith, by nlinarith⟩
    omega
  have check : ∀ (W : WeierstrassCurve (ZMod 3)) (N : ℕ),
      W.Δ ≠ 0 →
      1 + (Finset.univ.filter fun xy : ZMod 3 × ZMod 3 => W.toAffine.Equation xy.1 xy.2).card = N →
      (N : ℤ) = 4 - t →
      ∃ E : WeierstrassCurve (ZMod 3), E.IsElliptic ∧ (Nat.card E.toAffine.Point : ℤ) = 4 - t := by
    intro W N hΔ hcard hN
    have hEll : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
    refine ⟨W, hEll, ?_⟩
    rw [natCard_point_eq_one_add_finset_card_atkin W, hcard, hN]
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check ⟨0, 0, 0, 2, 1⟩ 7 (by decide) (by decide) (by norm_num)
  · exact check ⟨0, 1, 0, 0, 1⟩ 6 (by decide) (by decide) (by norm_num)
  · exact check ⟨0, 2, 0, 0, 1⟩ 5 (by decide) (by decide) (by norm_num)
  · exact check ⟨0, 0, 0, 1, 0⟩ 4 (by decide) (by decide) (by norm_num)
  · exact check ⟨0, 1, 0, 0, 2⟩ 3 (by decide) (by decide) (by norm_num)
  · exact check ⟨0, 2, 0, 0, 2⟩ 2 (by decide) (by decide) (by norm_num)
  · exact check ⟨0, 0, 0, 2, 2⟩ 1 (by decide) (by decide) (by norm_num)

/-- **Theorem 2 (Atkin–Morain)** (§4.1.1, Eq. (5)): for every odd prime `p` and
integers `D > 0`, `t`, `s` satisfying `4 p = t² + D s²`, there exists an elliptic curve `E` over
`𝔽_p` with `#E(𝔽_p) = p + 1 - t`. (For `p ≥ 5`, `theorem_2_atkin_morain_shortWeierstrass`
provides `E` directly in short Weierstrass form `y² = x³ + a x + b`.) -/
theorem theorem_2_atkin_morain
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {D : ℤ} (hD : 0 < D) {t s : ℤ} (h4p : 4 * (p : ℤ) = t ^ 2 + D * s ^ 2) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (Nat.card E.toAffine.Point : ℤ) = (p : ℤ) + 1 - t := by
  have hp : p.Prime := Fact.out
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have ht : t ^ 2 < 12 := by
      have h := sq_lt_four_mul_of_cm_eq hp hD h4p
      simpa using h
    simpa using exists_zmod3_curve_of_trace ht
  · have hp5 : 5 ≤ p := by
      have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    obtain ⟨a, b, hEll, hcard⟩ := theorem_2_atkin_morain_shortWeierstrass hp5 hD h4p
    exact ⟨shortWeierstrass a b, hEll, hcard⟩

/-- Case-1 Formalization Note counterexample for Theorem 2 (§4.1.1, Eq. (5)): omitting the
positivity condition `D > 0` allows `D = -1`, `t = p + 1`, `s = p - 1`, which satisfy
`4 p = t² + D s²` for every prime `p`, yet no elliptic curve over `𝔽_p` has `p + 1 - t = 0`
points (every elliptic curve contains the point at infinity `0`). -/
theorem theorem_2_nonpos_D_counterexample {p : ℕ} [Fact p.Prime] :
    ∃ D t s : ℤ, D ≤ 0 ∧ 4 * (p : ℤ) = t ^ 2 + D * s ^ 2 ∧
      ∀ E : WeierstrassCurve (ZMod p), E.IsElliptic →
        (Nat.card E.toAffine.Point : ℤ) ≠ (p : ℤ) + 1 - t := by
  refine ⟨-1, (p : ℤ) + 1, (p : ℤ) - 1, by norm_num, by ring, ?_⟩
  intro E _
  have hpos : 0 < Nat.card E.toAffine.Point := by
    have : Nonempty E.toAffine.Point := ⟨0⟩
    exact Nat.card_pos
  omega

/-- Case-1 Formalization Note counterexample for Theorem 2 in short Weierstrass form at `p = 3`
(§4.1.1, Eq. (5)): for `p = 3`, `D = 8 > 0`, `t = 2`, `s = 1` satisfy `4 · 3 = 2² + 8 · 1²`,
yet no elliptic short Weierstrass curve `y² = x³ + a x + b` over `𝔽_3` has `3 + 1 - 2 = 2`
points (its possible orders are only `1`, `4`, and `7`, whereas the general Weierstrass model
`y² = x³ + 2 x² + 2` has `2` points). -/
theorem theorem_2_p3_shortWeierstrass_counterexample :
    ∃ D t s : ℤ, 0 < D ∧ 4 * (3 : ℤ) = t ^ 2 + D * s ^ 2 ∧
      ∀ a b : ZMod 3, (shortWeierstrass a b).IsElliptic →
        (Nat.card (shortWeierstrass a b).toAffine.Point : ℤ) ≠ (3 : ℤ) + 1 - t := by
  let _ : Fact (Nat.Prime 3) := fact_prime_three
  refine ⟨8, 2, 1, by norm_num, by norm_num, ?_⟩
  intro a b hEll
  have hcard := natCard_point_eq_one_add_finset_card_atkin (shortWeierstrass a b)
  have hΔ : (shortWeierstrass a b).Δ ≠ 0 :=
    ((WeierstrassCurve.isElliptic_iff _).mp hEll).ne_zero
  suffices hne :
      1 + (Finset.univ.filter fun xy : ZMod 3 × ZMod 3 =>
        (shortWeierstrass a b).toAffine.Equation xy.1 xy.2).card ≠ 2 by
    change (Nat.card (shortWeierstrass a b).toAffine.Point : ℤ) ≠ (2 : ℕ)
    rw [hcard]
    exact_mod_cast hne
  fin_cases a <;> fin_cases b
  · exact absurd (by decide : (shortWeierstrass (0 : ZMod 3) 0).Δ = 0) hΔ
  · exact absurd (by decide : (shortWeierstrass (0 : ZMod 3) 1).Δ = 0) hΔ
  · exact absurd (by decide : (shortWeierstrass (0 : ZMod 3) 2).Δ = 0) hΔ
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end Theorem2Full

/-! ### Part C: Section 2.2, Definition 5 (Class Number) and Intended-Domain Witnesses -/

section Definition5AndWitnesses

/-- Definition 5 (§2.2): class number `h(K)` of a number field `K`, defined as the
cardinality of the ideal class group of `𝓞 K`. -/
noncomputable abbrev cmFieldClassNumber (K : Type*) [Field K] [NumberField K] : ℕ :=
  NumberField.classNumber K

/-- The class number of any number field is strictly positive. -/
theorem cmFieldClassNumber_pos (K : Type*) [Field K] [NumberField K] :
    0 < cmFieldClassNumber K :=
  NumberField.classNumber_pos K

/-- A prime-field elliptic curve `E / 𝔽_p` admits a faithful CM lift over a number field `M`
(§2.2, Definition 5) if there exist an integral Weierstrass model `W / 𝓞 M` (elliptic
over `M`), a height-one prime `v` of `𝓞 M` above `p` at which `W` has good reduction with
`j`-invariant matching `E.j`, and a geometric degree-`p` CM endomorphism `φ` of
`W⁄(AlgebraicClosure M)` realizing the Frobenius trace equation `φ² - t φ + p = 0`. -/
def HasFaithfulLiftOver {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p)) [E.IsElliptic]
    (M : Type) [Field M] : Prop :=
  ∃ (W : WeierstrassCurve (𝓞 M)) (_ : (W.baseChange M).IsElliptic)
    (v : HeightOneSpectrum (𝓞 M)),
    (p : 𝓞 M) ∈ v.asIdeal ∧ W.Δ ∉ v.asIdeal ∧
      (∃ f : ZMod p →+* ((𝓞 M) ⧸ v.asIdeal),
        ∀ (_ : (W.map (Ideal.Quotient.mk v.asIdeal)).IsElliptic),
          (W.map (Ideal.Quotient.mk v.asIdeal)).j = f E.j) ∧
      ∃ (_ : (W.baseChange (AlgebraicClosure M)).IsElliptic)
        (φ : TauCeti.Isogeny.Hom (W.baseChange (AlgebraicClosure M)).toAffine
          (W.baseChange (AlgebraicClosure M)).toAffine),
        φ.degree = p ∧ φ ^ 2 - E.frobeniusTrace • φ + (p : ℤ) • 1 = 0

/-- Definition 5 (§2.2): minimum degree `[M : ℚ]` of a number field over which `E / 𝔽_p`
admits a faithful CM lift. -/
noncomputable def minFaithfulLiftDegree {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve (ZMod p)) [E.IsElliptic] : ℕ :=
  sInf {d : ℕ | ∃ (M : Type) (_ : Field M) (_ : NumberField M),
    Module.finrank ℚ M = d ∧ HasFaithfulLiftOver E M}

/-- Non-degenerate intended-domain witness for Definition 1 (§2.2, ECDLP, Eq. (2)): on
`W : y² = x³ + x + 1` over `𝔽_5` (`#W(𝔽_5) = 9`), the point `P = (0, 1)` has order `9`, and
`Q = 3 • P` has unique discrete logarithm `I = 3`. -/
theorem witness_discreteLog :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 1
    ∃ (_ : W.IsElliptic) (P : W.toAffine.Point),
      addOrderOf P = 9 ∧ IsDiscreteLog P ((3 : ℕ) • P) 3 ∧
      ∀ I : ℕ, IsDiscreteLog P ((3 : ℕ) • P) I → I = 3 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 1
  have hEll : W.IsElliptic :=
    isElliptic_shortWeierstrass (by decide : (2 : ZMod 5) ≠ 0)
      (by decide : (4 : ZMod 5) * 1 ^ 3 + 27 * 1 ^ 2 ≠ 0)
  have hcard : Nat.card W.toAffine.Point = 9 := by
    rw [natCard_point_eq_one_add_finset_card_atkin W]
    change 1 + (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 =>
      (shortWeierstrass 1 1).toAffine.Equation xy.1 xy.2).card = 9
    decide
  have hns : W.toAffine.Nonsingular 0 1 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
      rw [WeierstrassCurve.Affine.equation_iff]; decide)
  let P : W.toAffine.Point := .some 0 1 hns
  have hdvd : addOrderOf P ∣ 9 := hcard ▸ addOrderOf_dvd_natCard P
  have h3P_ne : (3 : ℕ) • P ≠ 0 := by
    have hslope : W.toAffine.slope 0 0 1 1 = 3 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by
        change (1 : ZMod 5) ≠ -1 - 0 * 0 - 0; decide)]
      rw [div_eq_iff (by change (1 : ZMod 5) - (-1 - 0 * 0 - 0) ≠ 0; decide)]
      change (3 : ZMod 5) * 0 ^ 2 + 2 * 0 * 0 + 1 - 0 * 1 = 3 * (1 - (-1 - 0 * 0 - 0))
      decide
    have h2P_eq : P + P =
        WeierstrassCurve.Affine.Point.some 4 2 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [WeierstrassCurve.Affine.equation_iff]; decide)) := by
      rw [WeierstrassCurve.Affine.Point.add_of_Y_ne (by
        change (1 : ZMod 5) ≠ -1 - 0 * 0 - 0; decide)]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor
      · change W.toAffine.addX 0 0 (W.toAffine.slope 0 0 1 1) = 4
        rw [hslope]
        simp only [WeierstrassCurve.Affine.addX, W, shortWeierstrass_a₁, shortWeierstrass_a₂]
        decide
      · change W.toAffine.addY 0 0 1 (W.toAffine.slope 0 0 1 1) = 2
        rw [hslope]
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, W,
          shortWeierstrass_a₁, shortWeierstrass_a₂, shortWeierstrass_a₃]
        decide
    have h3P_eq : (3 : ℕ) • P = (P + P) + P := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
    rw [h3P_eq, h2P_eq, WeierstrassCurve.Affine.Point.add_of_X_ne (by decide : (4 : ZMod 5) ≠ 0)]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hord : addOrderOf P = 9 := by
    have hnot1 : addOrderOf P ≠ 1 := fun h1 => h3P_ne (by
      have hP0 : P = 0 := by rw [← one_nsmul P, ← h1]; exact addOrderOf_nsmul_eq_zero P
      rw [hP0, smul_zero])
    have hnot3 : addOrderOf P ≠ 3 := fun h3 => h3P_ne (by
      rw [← h3]; exact addOrderOf_nsmul_eq_zero P)
    have hdiv_cases : addOrderOf P = 1 ∨ addOrderOf P = 3 ∨ addOrderOf P = 9 := by
      rcases hdvd with ⟨k, hk⟩
      have hk_le : k ≤ 9 := Nat.le_of_dvd (by norm_num) ⟨addOrderOf P, by rw [mul_comm]; exact hk⟩
      interval_cases k <;> omega
    rcases hdiv_cases with h1 | h3 | h9
    · exact absurd h1 hnot1
    · exact absurd h3 hnot3
    · exact h9
  have hdl : IsDiscreteLog P ((3 : ℕ) • P) 3 :=
    (isDiscreteLog_iff P ((3 : ℕ) • P) 3).mpr ⟨by rw [hord]; norm_num, rfl⟩
  refine ⟨hEll, P, hord, hdl, ?_⟩
  intro I hI
  have huniq := existsUnique_discreteLog_of_finite P ((3 : ℕ) • P) ⟨(3 : ℤ), natCast_zsmul P 3⟩
  exact huniq.unique hI hdl

/-- Non-degenerate intended-domain witness for Definition 2 (§2.2, Supersingular) and
Definition 3 (§2.2, Embedding Degree): `W : y² = x³ + 1` over `𝔽_5` is supersingular
(`#W(𝔽_5) = 6`, trace `t = 0`), and its prime subgroup order `n = 3` has embedding degree `2`. -/
theorem witness_supersingular_and_embeddingDegree :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 0 1
    W.IsElliptic ∧ W.IsSupersingular 5 ∧ Nat.card W.toAffine.Point = 6 ∧
      IsEmbeddingDegree 5 3 2 ∧ embeddingDegree 5 3 = 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 0 1
  have hEll : W.IsElliptic :=
    isElliptic_shortWeierstrass (by decide : (2 : ZMod 5) ≠ 0)
      (by decide : (4 : ZMod 5) * 0 ^ 3 + 27 * 1 ^ 2 ≠ 0)
  have hcard : Nat.card W.toAffine.Point = 6 := by
    rw [natCard_point_eq_one_add_finset_card_atkin W]
    change 1 + (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 =>
      (shortWeierstrass 0 1).toAffine.Equation xy.1 xy.2).card = 6
    decide
  have htr : W.frobeniusTrace = 0 := by
    rw [W.frobeniusTrace_eq_card_point, Nat.card_zmod, hcard]; norm_num
  have hss : W.IsSupersingular 5 :=
    (isSupersingular_iff_dvd_frobeniusTrace W).mpr (by rw [htr]; exact dvd_zero _)
  have hemb : IsEmbeddingDegree 5 3 2 := by
    rw [isEmbeddingDegree_iff]
    refine ⟨by norm_num, by decide, ?_⟩
    intro j hj hdvd
    by_contra hlt
    have hj1 : j = 1 := by omega
    subst hj1
    exact (by decide : ¬ 3 ∣ 5 ^ 1 - 1) hdvd
  have hemb_eq : embeddingDegree 5 3 = 2 :=
    isEmbeddingDegree_unique
      (isEmbeddingDegree_embeddingDegree (by norm_num) (by norm_num) (by decide)) hemb
  exact ⟨hEll, hss, hcard, hemb, hemb_eq⟩

/-- Non-degenerate intended-domain witness for Definition 4 (§2.2, Prime Field Anomalous):
`W : y² = x³ + 3 x + 3` over `𝔽_5` is elliptic, ordinary, and prime field anomalous (`#W(𝔽_5) = 5`,
trace `t = 1`). -/
theorem witness_anomalous :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 3 3
    W.IsElliptic ∧ IsPrimeFieldAnomalous W ∧ W.frobeniusTrace = 1 ∧ W.IsOrdinary 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 5) := shortWeierstrass 3 3
  have hEll : W.IsElliptic :=
    isElliptic_shortWeierstrass (by decide : (2 : ZMod 5) ≠ 0)
      (by decide : (4 : ZMod 5) * 3 ^ 3 + 27 * 3 ^ 2 ≠ 0)
  have hcard : Nat.card W.toAffine.Point = 5 := by
    rw [natCard_point_eq_one_add_finset_card_atkin W]
    change 1 + (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 =>
      (shortWeierstrass 3 3).toAffine.Equation xy.1 xy.2).card = 5
    decide
  have htr : W.frobeniusTrace = 1 := by
    rw [W.frobeniusTrace_eq_card_point, Nat.card_zmod, hcard]; norm_num
  have hanom : IsPrimeFieldAnomalous W :=
    (isPrimeFieldAnomalous_iff_frobeniusTrace_eq_one W).mpr htr
  exact ⟨hEll, hanom, htr, isOrdinary_of_isPrimeFieldAnomalous W hanom⟩

/-- Non-degenerate intended-domain witness for Definition 5 (§2.2, Class Number):
`E : y² = x³ + x` over `𝔽_5` has `#E(𝔽_5) = 4` (trace `t = 2`, CM field `ℚ(√(-1))` of class
number `h(-4) = 1`), admits a faithful CM lift `W : y² = x³ + x` over `ℚ` (via `φ = 1 + 2 i`
over `AlgebraicClosure ℚ`), and satisfies
`minFaithfulLiftDegree E = 1 = cmFieldClassNumber ℚ(√-1)`. -/
theorem witness_classNumber_and_faithfulLift :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ => by nlinarith [sq_nonneg r]⟩
    let E : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 0
    ∃ (_ : E.IsElliptic),
      cmFieldClassNumber (QuadraticAlgebra ℚ (-1 : ℚ) 0) = 1 ∧
      HasFaithfulLiftOver E ℚ ∧
      minFaithfulLiftDegree E = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ => by nlinarith [sq_nonneg r]⟩
  let E : WeierstrassCurve (ZMod 5) := shortWeierstrass 1 0
  have hEll : E.IsElliptic :=
    isElliptic_shortWeierstrass (by decide : (2 : ZMod 5) ≠ 0)
      (by decide : (4 : ZMod 5) * 1 ^ 3 + 27 * 0 ^ 2 ≠ 0)
  have hcard : Nat.card E.toAffine.Point = 4 := by
    rw [natCard_point_eq_one_add_finset_card_atkin E]
    change 1 + (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 =>
      (shortWeierstrass 1 0).toAffine.Equation xy.1 xy.2).card = 4
    decide
  have htr : E.frobeniusTrace = 2 := by
    rw [E.frobeniusTrace_eq_card_point, Nat.card_zmod, hcard]; norm_num
  have hcl : cmFieldClassNumber (QuadraticAlgebra ℚ (-1 : ℚ) 0) = 1 := by
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := ⟨fun ⟨r, hr⟩ => by nlinarith [sq_nonneg r]⟩
    exact QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (d := -1) (by decide)
  have hlift : HasFaithfulLiftOver E ℚ := by
    let W : WeierstrassCurve (𝓞 ℚ) := shortWeierstrass 1 0
    have hW_Δ : W.Δ = -64 := by rw [shortWeierstrass_Δ]; ring
    have hW_Q_ell : (W.baseChange ℚ).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      change (W.map (algebraMap (𝓞 ℚ) ℚ)).Δ ≠ 0
      rw [WeierstrassCurve.map_Δ, hW_Δ]
      norm_num
    have h5_prime_int : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have h5_prime_O : Prime (5 : 𝓞 ℚ) := by
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        have h := congrArg (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) h0
        simp only [map_ofNat, map_zero] at h
        exact (by decide : (5 : ℤ) ≠ 0) h
      · intro hu
        have hu' : IsUnit (Rat.ringOfIntegersEquiv (5 : 𝓞 ℚ)) :=
          hu.map Rat.ringOfIntegersEquiv.toRingHom
        rw [map_ofNat] at hu'
        exact h5_prime_int.not_isUnit hu'
      · intro a b hab
        have hdvd := map_dvd Rat.ringOfIntegersEquiv.toRingHom hab
        rw [map_ofNat, map_mul] at hdvd
        rcases h5_prime_int.dvd_or_dvd hdvd with h | h
        · left
          have h' := map_dvd Rat.ringOfIntegersEquiv.symm.toRingHom h
          rw [map_ofNat] at h'
          change (5 : 𝓞 ℚ) ∣ Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv a) at h'
          rwa [RingEquiv.symm_apply_apply] at h'
        · right
          have h' := map_dvd Rat.ringOfIntegersEquiv.symm.toRingHom h
          rw [map_ofNat] at h'
          change (5 : 𝓞 ℚ) ∣ Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv b) at h'
          rwa [RingEquiv.symm_apply_apply] at h'
    let Q : Ideal (𝓞 ℚ) := Ideal.span {(5 : 𝓞 ℚ)}
    have hQ_prime : Q.IsPrime := (Ideal.span_singleton_prime h5_prime_O.ne_zero).mpr h5_prime_O
    have hQ_ne_bot : Q ≠ ⊥ := by
      intro hbot
      have : (5 : 𝓞 ℚ) ∈ (⊥ : Ideal (𝓞 ℚ)) := hbot ▸ Ideal.subset_span rfl
      rw [Ideal.mem_bot] at this
      exact h5_prime_O.ne_zero this
    let v : HeightOneSpectrum (𝓞 ℚ) := ⟨Q, hQ_prime, hQ_ne_bot⟩
    have h5_mem : (5 : 𝓞 ℚ) ∈ v.asIdeal := Ideal.subset_span rfl
    have hΔ_notMem : W.Δ ∉ v.asIdeal := by
      rw [hW_Δ]
      intro hmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      have h1 := congrArg (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) hc
      simp only [map_neg, map_ofNat, map_mul] at h1
      omega
    let Ω := AlgebraicClosure ℚ
    have hW_Ω_ell : (W.baseChange Ω).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      change (W.map (algebraMap (𝓞 ℚ) Ω)).Δ ≠ 0
      rw [WeierstrassCurve.map_Δ, hW_Δ]
      norm_num
    have hW_Ω_short : (W.baseChange Ω).IsShortNF :=
      ⟨by change algebraMap (𝓞 ℚ) Ω 0 = 0; exact map_zero _,
       by change algebraMap (𝓞 ℚ) Ω 0 = 0; exact map_zero _,
       by change algebraMap (𝓞 ℚ) Ω 0 = 0; exact map_zero _⟩
    -- Build `i ∈ Ω` with `i² = -1` and automorphism `ι : (x, y) ↦ (-x, i y)` with `ι² = -1`.
    let P_i : Polynomial Ω := Polynomial.X ^ 2 + 1
    have hPi_deg : P_i.degree ≠ 0 := by
      have hlt : (1 : Polynomial Ω).degree < (Polynomial.X ^ 2 : Polynomial Ω).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_X_pow]; norm_num
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      norm_num
    obtain ⟨i0, hi0⟩ := IsAlgClosed.exists_root P_i hPi_deg
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hi0
    have hi2 : i0 ^ 2 = -1 := eq_neg_of_add_eq_zero_left hi0
    have hi0_ne : i0 ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hi2; norm_num at hi2
    let iu : Ωˣ := Units.mk0 i0 hi0_ne
    let Ci : VariableChange Ω := ⟨iu, 0, 0, 0⟩
    have hCi_w : Ci • (W.baseChange Ω) = W.baseChange Ω := by
      have ha4 : (W.baseChange Ω).a₄ = 1 := by change algebraMap (𝓞 ℚ) Ω 1 = 1; exact map_one _
      have ha6 : (W.baseChange Ω).a₆ = 0 := by change algebraMap (𝓞 ℚ) Ω 0 = 0; exact map_zero _
      ext
      · rw [WeierstrassCurve.variableChange_a₁, hW_Ω_short.a₁]; simp [Ci]
      · rw [WeierstrassCurve.variableChange_a₂, hW_Ω_short.a₁, hW_Ω_short.a₂]; simp [Ci]
      · rw [WeierstrassCurve.variableChange_a₃, hW_Ω_short.a₁, hW_Ω_short.a₃]; simp [Ci]
      · rw [WeierstrassCurve.variableChange_a₄, hW_Ω_short.a₁, hW_Ω_short.a₂, hW_Ω_short.a₃, ha4]
        have hi4 : (iu : Ω) ^ 4 = 1 := by
          change i0 ^ 4 = 1
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hi2]; norm_num
        simp [Ci, hi4]
      · rw [WeierstrassCurve.variableChange_a₆, hW_Ω_short.a₁, hW_Ω_short.a₂, hW_Ω_short.a₃, ha6]
        simp [Ci]
    have hCi_aff : Ci • (W.baseChange Ω).toAffine = (W.baseChange Ω).toAffine :=
      congrArg WeierstrassCurve.toAffine hCi_w
    let ι : TauCeti.Isogeny.Hom (W.baseChange Ω).toAffine (W.baseChange Ω).toAffine :=
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny Ci hCi_aff)
    have hCi_sq : Ci * Ci = (W.baseChange Ω).negVariableChange := by
      have hneg_w : (W.baseChange Ω).negVariableChange = ⟨-1, 0, 0, 0⟩ := by
        ext
        · exact congrArg Units.val (W.baseChange Ω).negVariableChange_u
        · rw [WeierstrassCurve.negVariableChange_r]
        · rw [WeierstrassCurve.negVariableChange_s, hW_Ω_short.a₁]; simp
        · rw [WeierstrassCurve.negVariableChange_t, hW_Ω_short.a₃]; simp
      rw [hneg_w]
      ext
      · change i0 * i0 = -1; rw [← sq, hi2]
      · simp [Ci, VariableChange.mul_def]
      · simp [Ci, VariableChange.mul_def]
      · simp [Ci, VariableChange.mul_def]
    have hι_sq : ι ^ 2 = -1 := by
      rw [sq, TauCeti.Isogeny.Hom.mul_def]
      dsimp only [ι]
      rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.variableChangeIsogeny_comp]
      have h1 : TauCeti.Isogeny.variableChangeIsogeny (Ci * Ci)
          (by rw [mul_smul, hCi_aff, hCi_aff]) =
          TauCeti.Isogeny.negIsogeny (W.baseChange Ω).toAffine := by
        rw [← TauCeti.Isogeny.variableChangeIsogeny_negVariableChange
          (by rw [← hCi_sq, mul_smul, hCi_aff, hCi_aff])]
        exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr hCi_sq
      rw [h1, TauCeti.Isogeny.Hom.ofIsogeny_negIsogeny]
    let φ : TauCeti.Isogeny.Hom (W.baseChange Ω).toAffine (W.baseChange Ω).toAffine :=
      1 + (2 : ℤ) • ι
    have hφ_quad : φ ^ 2 - E.frobeniusTrace • φ + (5 : ℤ) • 1 = 0 := by
      rw [htr]
      dsimp only [φ]
      let EndW := TauCeti.Isogeny.Hom (W.baseChange Ω).toAffine (W.baseChange Ω).toAffine
      have hsq : (1 + (2 : ℤ) • ι) ^ 2 = (1 : EndW) + (4 : ℤ) • ι + (4 : ℤ) • (ι ^ 2) := by
        rw [sq, add_mul, mul_add, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_smul_comm, smul_smul]
        have h4 : (2 : ℤ) • ι + (2 : ℤ) • ι = (4 : ℤ) • ι := by
          rw [← add_zsmul]; norm_num
        have h22 : (2 : ℤ) * 2 = 4 := by norm_num
        rw [h22, ← sq ι, ← add_assoc, add_assoc (1 : EndW), h4]
      rw [hsq, hι_sq, smul_neg, smul_add, smul_smul]
      have h22 : (2 : ℤ) * 2 = 4 := by norm_num
      rw [h22]
      have h1 : (1 : EndW) + (4 : ℤ) • ι + -((4 : ℤ) • (1 : EndW)) -
          ((2 : ℤ) • (1 : EndW) + (4 : ℤ) • ι) + (5 : ℤ) • (1 : EndW) =
          ((1 : ℤ) - 4 - 2 + 5) • (1 : EndW) := by
        simp only [add_zsmul, sub_zsmul, one_zsmul]; abel
      rw [h1]; norm_num
    have hφ_deg : φ.degree = 5 :=
      degree_eq_prime_of_cm_quad (by norm_num) (by norm_num) (W.baseChange Ω) hW_Ω_short
        (by decide : Nat.Prime 5) (le_refl 5) (by rw [htr]; norm_num) φ hφ_quad
    have hcharQ : CharP ((𝓞 ℚ) ⧸ v.asIdeal) 5 := ⟨fun m => by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hm
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
        have h1 := congrArg (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) hc
        simp only [map_natCast, map_ofNat, map_mul] at h1
        exact Int.natCast_dvd_natCast.mp ⟨Rat.ringOfIntegersEquiv c, h1⟩
      · rintro ⟨k, rfl⟩
        rw [Nat.cast_mul]
        exact Ideal.mul_mem_right _ _ h5_mem⟩
    refine ⟨W, hW_Q_ell, v, h5_mem, hΔ_notMem,
      ⟨ZMod.castHom (dvd_refl 5) ((𝓞 ℚ) ⧸ v.asIdeal), ?_⟩, hW_Ω_ell, φ, hφ_deg, hφ_quad⟩
    intro hred
    have _ : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field ((𝓞 ℚ) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have _ : (W.map (Ideal.Quotient.mk v.asIdeal)).IsShortNF :=
      ⟨by change Ideal.Quotient.mk v.asIdeal 0 = 0; exact map_zero _,
       by change Ideal.Quotient.mk v.asIdeal 0 = 0; exact map_zero _,
       by change Ideal.Quotient.mk v.asIdeal 0 = 0; exact map_zero _⟩
    have hEj : E.j = 1728 := by
      rw [WeierstrassCurve.j_of_isShortNF]
      change (6912 * (1 : ZMod 5) ^ 3) / (4 * 1 ^ 3 + 27 * 0 ^ 2) = 1728
      rw [div_eq_iff (by decide : (4 : ZMod 5) * 1 ^ 3 + 27 * 0 ^ 2 ≠ 0)]
      decide
    rw [hEj, map_ofNat, WeierstrassCurve.j_of_isShortNF]
    change (6912 * (Ideal.Quotient.mk v.asIdeal 1) ^ 3) /
      (4 * (Ideal.Quotient.mk v.asIdeal 1) ^ 3 + 27 * (Ideal.Quotient.mk v.asIdeal 0) ^ 2) = 1728
    rw [map_one, map_zero, one_pow, zero_pow two_ne_zero, mul_one, mul_one, mul_zero, add_zero]
    have h4 : (4 : (𝓞 ℚ) ⧸ v.asIdeal) ≠ 0 := by
      intro h0
      have hm : (4 : 𝓞 ℚ) ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]; exact h0
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
      have h1 := congrArg (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) hc
      simp only [map_ofNat, map_mul] at h1
      omega
    rw [div_eq_iff h4]
    norm_num
  refine ⟨hEll, hcl, hlift, ?_⟩
  have h1_mem : 1 ∈ {d : ℕ | ∃ (M : Type) (_ : Field M) (_ : NumberField M),
      Module.finrank ℚ M = d ∧ HasFaithfulLiftOver E M} :=
    ⟨ℚ, inferInstance, inferInstance, Module.finrank_self ℚ, hlift⟩
  apply le_antisymm
  · exact Nat.sInf_le h1_mem
  · apply le_csInf ⟨1, h1_mem⟩
    rintro d ⟨M, _, _, rfl, _⟩
    exact Module.finrank_pos

/-- Non-degenerate cryptographic-scale (`L = 160`) joint witness for Conditions C1, C2, C3
(§4), Theorem 1 (§4.1.1, Eq. (4)), and Theorem 2 (§4.1.1, Eq. (5)):
for the 177-bit prime `n = 93 · 2^170 + 1 > 2^160` and 180-bit prime `p = 6 n + 1`,
`theorem_2_atkin_morain_shortWeierstrass` constructs an ordinary, non-anomalous short Weierstrass
elliptic curve `W / 𝔽_p` of order `6 n = p - 1` jointly satisfying `SatisfiesC1 W n 160`,
`SatisfiesC2 W 160`, and `SatisfiesC3 W n`, with a unique subgroup of order `n`. -/
theorem witness_C1_C2_C3_cryptographic :
    ∃ (p n : ℕ) (_ : Fact p.Prime) (a b : ZMod p),
      let W := shortWeierstrass a b
      W.IsElliptic ∧
      SatisfiesC1 W n 160 ∧
      SatisfiesC2 W 160 ∧
      SatisfiesC3 W n ∧
      (∃! H : AddSubgroup W.toAffine.Point, Nat.card H = n) := by
  let n : ℕ := 93 * 2 ^ 170 + 1
  let p : ℕ := 6 * n + 1
  have hn : n.Prime := prime_cryptoPrimeN
  have hp : p.Prime := prime_cryptoPrimeP
  let _ : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by dsimp only [p, n]; norm_num
  have hD : (0 : ℤ) < 24 * (n : ℤ) := by positivity
  have h4p : 4 * (p : ℤ) = (2 : ℤ) ^ 2 + (24 * (n : ℤ)) * (1 : ℤ) ^ 2 := by
    dsimp only [p]; push_cast; ring
  obtain ⟨a, b, hEll, hcard_z⟩ := theorem_2_atkin_morain_shortWeierstrass hp5 hD h4p
  let W := shortWeierstrass a b
  have hcard : Nat.card W.toAffine.Point = 6 * n := by
    have : (Nat.card W.toAffine.Point : ℤ) = (6 * n : ℕ) := by
      rw [hcard_z]; dsimp only [p]; push_cast; ring
    exact_mod_cast this
  have h2_lt_n : 2 ^ 160 < n := by dsimp only [n]; norm_num
  have hC1 : SatisfiesC1 W n 160 :=
    (satisfiesC1_iff W n 160).mpr
      ⟨le_refl 160, hn, by rw [hcard]; exact dvd_mul_left n 6, h2_lt_n⟩
  have hC2 : SatisfiesC2 W 160 := by
    rw [satisfiesC2_iff]
    refine ⟨?_, ?_⟩
    · rw [Nat.card_zmod]
      exact Nat.le_log_of_pow_le (by norm_num) (by dsimp only [p, n]; norm_num)
    · rw [hcard, Nat.card_zmod]; dsimp only [p]; omega
  have hC3 : SatisfiesC3 W n := by
    rw [satisfiesC3_iff]
    refine ⟨hn, by rw [hcard]; exact dvd_mul_left n 6, ?_⟩
    rw [Nat.card_zmod]
    have hsq : (4 * Real.sqrt (p : ℝ)) ^ 2 < (n : ℝ) ^ 2 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [mul_pow, Real.sq_sqrt hp0]
      have hnat : 16 * p < n ^ 2 := by dsimp only [p, n]; norm_num
      exact_mod_cast hnat
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hsq, hn0, Real.sqrt_nonneg (p : ℝ)]
  exact ⟨p, n, ⟨hp⟩, a, b, hEll, hC1, hC2, hC3, unique_subgroup_of_C3 W hC3⟩

end Definition5AndWitnesses

end Papers.arxiv_2208_01634
