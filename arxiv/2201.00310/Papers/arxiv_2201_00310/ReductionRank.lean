module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Richa Sharma, "On a
   family of elliptic curves of rank at least $2$", arXiv:2201.00310,
   https://arxiv.org/abs/2201.00310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Index
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.KerReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Torsion.Free
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Mordell–Weil Finite Generation, Torsion Reduction, and Rank-Mod-2 Quotient

Formalizes the three classical background results cited in `arXiv:2201.00310v1`:
* Mordell–Weil finite generation over number fields (`main.tex`, Proposition in Section 2);
* Husemöller's theorem on the kernel of reduction on rational torsion (`main.tex`, `\ref{th1}`);
* Cremona's characterization of `E(ℚ) / 2E(ℚ)` when rational torsion is trivial
  (`main.tex`, `\ref{th2}`).

## Main declarations

* `Papers.arxiv_2201_00310.mordellWeil_fg_of_numberField`: finite generation of `W(K)` for any
  elliptic curve `W` over a number field `K`.
* `Papers.arxiv_2201_00310.mordellWeil_fg_shortWeierstrass`: finite generation for a short
  Weierstrass equation `y^2 = x^3 + b x + c` over a number field.
* `Papers.arxiv_2201_00310.isElliptic_integralModel_of_hasGoodReduction`: ellipticity of the
  integral model over a valuation subring under good reduction.
* `Papers.arxiv_2201_00310.torsionReductionHom`: restriction of `reductionHom` to rational
  torsion points.
* `Papers.arxiv_2201_00310.reductionHom_torsion_injective_of_odd`: injectivity of reduction on
  `E(ℚ)_tors` at an odd prime of good reduction.
* `Papers.arxiv_2201_00310.card_torsion_dvd_card_mod_of_odd`: divisibility of `#E(ℚ)_tors` by
  `#E(𝔽_p)` for an integral curve over `ℤ` with `p ∤ Δ` and `p ≠ 2`.
* `Papers.arxiv_2201_00310.natCard_ker_reductionHom_torsion_dvd_two`: at good reduction at `2`,
  the kernel of reduction on `E(ℚ)_tors` has order dividing `2` and is isomorphic to `ZMod 1` or
  `ZMod 2`.
* `Papers.arxiv_2201_00310.husemoller_torsion_reduction`: combined statement for good reduction
  at odd primes and at `2`.
* `Papers.arxiv_2201_00310.cremona_quotient_two_nsmul`: structure and cardinality of
  `E(ℚ) / 2E(ℚ)` when `E(ℚ)_tors` is trivial.

## Source correspondence

* Proposition 2.1 (Section 2, citing Silverman–Tate): `mordellWeil_fg_of_numberField`,
  `mordellWeil_fg_shortWeierstrass`.
* Theorem 3.2 (Section 3, citing Husemöller 1987):
  `reductionHom_torsion_injective_of_odd`, `card_torsion_dvd_card_mod_of_odd`,
  `natCard_ker_reductionHom_torsion_dvd_two`, `husemoller_torsion_reduction`.
* Theorem 5.1 (Section 5, citing Cremona 1997): `cremona_quotient_two_nsmul`.
-/

public section

namespace Papers.arxiv_2201_00310

open IsDedekindDomain IsLocalRing WeierstrassCurve

section MordellWeil

/-- The Mordell–Weil group `W(K)` of an elliptic curve over a number field `K` is finitely
generated. -/
theorem mordellWeil_fg_of_numberField {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] : AddGroup.FG W.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_numberField

/-- The group of `K`-rational points on a nonsingular short Weierstrass curve
`y^2 = x^3 + b x + c` over a number field `K` is finitely generated. -/
theorem mordellWeil_fg_shortWeierstrass {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {b c : K} (hbc : -(4 * b ^ 3 + 27 * c ^ 2) ≠ 0) :
    AddGroup.FG (⟨0, 0, 0, b, c⟩ : WeierstrassCurve K).toAffine.Point := by
  let W : WeierstrassCurve K := ⟨0, 0, 0, b, c⟩
  have hΔ : W.Δ ≠ 0 := by
    have h16 : (16 : K) ≠ 0 := by norm_num
    have hΔ_eq : W.Δ = 16 * -(4 * b ^ 3 + 27 * c ^ 2) := by
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ_eq]
    exact mul_ne_zero h16 hbc
  have _ : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
  exact mordellWeil_fg_of_numberField W

end MordellWeil

section TorsionReduction

private lemma natCast_notMem_asIdeal_pow_pred_of_odd {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) {v : HeightOneSpectrum ℤ} (hv : v.asIdeal = Ideal.span {(p : ℤ)}) :
    (q : ℤ) ∉ v.asIdeal ^ (q - 1) := by
  rw [hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro hdvd
  have hnat : p ^ (q - 1) ∣ q := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
  rcases eq_or_ne q 2 with rfl | hq2
  · have hnat' : p ∣ 2 := by simpa using hnat
    rcases (Nat.dvd_prime Nat.prime_two).mp hnat' with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hle : 2 ≤ q - 1 := by omega
    have hp2_dvd : p ^ 2 ∣ q := (Nat.pow_dvd_pow p hle).trans hnat
    have hp_dvd : p ∣ q := (dvd_pow_self p two_ne_zero).trans hp2_dvd
    have hpq : p = q := ((Nat.dvd_prime hq).mp hp_dvd).resolve_left hp.ne_one
    subst hpq
    have hle_pow : p ^ 2 ≤ p := Nat.le_of_dvd hq.pos hp2_dvd
    nlinarith [hq3]

private lemma natCast_notMem_asIdeal_pow_pred_of_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {v : HeightOneSpectrum ℤ} (hv : v.asIdeal = Ideal.span {(2 : ℤ)}) :
    (q : ℤ) ∉ v.asIdeal ^ (q - 1) := by
  rw [hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro hdvd
  have hnat : 2 ^ (q - 1) ∣ q := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h2_dvd : 2 ∣ q := (dvd_pow_self 2 (by omega : q - 1 ≠ 0)).trans hnat
  exact hq2 (((Nat.dvd_prime hq).mp h2_dvd).resolve_left (by decide)).symm

/-- Good reduction of a rational Weierstrass equation at `v` makes its integral model over the
valuation ring elliptic. -/
theorem isElliptic_integralModel_of_hasGoodReduction (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum ℤ)
    [hgood : E.HasGoodReduction (v.valuation ℚ).valuationSubring] :
    (integralModel (v.valuation ℚ).valuationSubring E.toAffine).IsElliptic :=
  ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ (v.valuation ℚ).valuationSubring E).mp hgood⟩

/-- The restriction of the reduction homomorphism at `v` to the rational torsion subgroup of a
curve with good reduction at `v`. -/
noncomputable def torsionReductionHom (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum ℤ)
    [E.HasGoodReduction (v.valuation ℚ).valuationSubring]
    [DecidableEq (ResidueField (v.valuation ℚ).valuationSubring)] :
    AddCommGroup.torsion E.toAffine.Point →+
      ((integralModel (v.valuation ℚ).valuationSubring E.toAffine).map
        (residue (v.valuation ℚ).valuationSubring)).toAffine.Point :=
  let _ : (integralModel (v.valuation ℚ).valuationSubring E.toAffine).IsElliptic :=
    isElliptic_integralModel_of_hasGoodReduction E v
  (Affine.Point.reductionHom (v.valuation ℚ) (W := E.toAffine)).comp
    (AddCommGroup.torsion E.toAffine.Point).subtype

theorem torsionReductionHom_def (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum ℤ)
    [E.HasGoodReduction (v.valuation ℚ).valuationSubring]
    [DecidableEq (ResidueField (v.valuation ℚ).valuationSubring)]
    [(integralModel (v.valuation ℚ).valuationSubring E.toAffine).IsElliptic] :
    torsionReductionHom E v =
      (Affine.Point.reductionHom (v.valuation ℚ) (W := E.toAffine)).comp
        (AddCommGroup.torsion E.toAffine.Point).subtype := by
  rfl

@[simp]
theorem torsionReductionHom_apply (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum ℤ)
    [E.HasGoodReduction (v.valuation ℚ).valuationSubring]
    [DecidableEq (ResidueField (v.valuation ℚ).valuationSubring)]
    [(integralModel (v.valuation ℚ).valuationSubring E.toAffine).IsElliptic]
    (P : AddCommGroup.torsion E.toAffine.Point) :
    torsionReductionHom E v P =
      Affine.Point.reductionHom (v.valuation ℚ) (W := E.toAffine) P.1 := by
  rfl

/-- At an odd prime `p` where `E` has good reduction, the restriction of the reduction
homomorphism to the rational torsion subgroup `E(ℚ)_tors` is injective. -/
theorem reductionHom_torsion_injective_of_odd (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(p : ℤ)})
    [E.HasGoodReduction (v.valuation ℚ).valuationSubring]
    [DecidableEq (ResidueField (v.valuation ℚ).valuationSubring)] :
    Function.Injective (torsionReductionHom E v) := by
  let _ : (integralModel (v.valuation ℚ).valuationSubring E.toAffine).IsElliptic :=
    isElliptic_integralModel_of_hasGoodReduction E v
  have hinj := Affine.Point.injOn_reductionHom_torsion v (W := E.toAffine)
    (fun q hq ↦ natCast_notMem_asIdeal_pow_pred_of_odd hp hp2 hq hv)
  intro P Q hPQ
  exact Subtype.ext (hinj P.2 Q.2 hPQ)

/-- For an integral Weierstrass equation over `ℤ` with good reduction at an odd prime `p`
(`¬ (p : ℤ) ∣ E₀.Δ`), the order of the rational torsion subgroup divides the number of points
of the reduced curve over `ZMod p`. -/
theorem card_torsion_dvd_card_mod_of_odd (E₀ : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ E₀.Δ) :
    Nat.card (AddCommGroup.torsion (E₀.baseChange ℚ).toAffine.Point) ∣
      Nat.card (E₀.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Int.natCast_ne_zero.mpr hp.ne_zero
  let v : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, Ideal.span_singleton_prime hp_int.ne_zero |>.mpr hp_int, hne⟩
  have hΔv : E₀.Δ ∉ v.asIdeal := by
    simpa [v, Ideal.mem_span_singleton] using hΔ
  have _ : (integralModel (v.valuation ℚ).valuationSubring (E₀.baseChange ℚ)).IsElliptic :=
    isElliptic_integralModel_baseChange E₀ v hΔv
  have hdvd := Affine.Point.card_torsion_dvd_card_reduction v (W := (E₀.baseChange ℚ).toAffine)
    (fun q hq ↦ natCast_notMem_asIdeal_pow_pred_of_odd hp hp2 hq rfl)
  rwa [card_point_reduction_baseChange E₀ v p rfl] at hdvd

/-- The reduced curve over `ZMod p` for a prime `p` has finitely many rational points. -/
theorem finite_point_mod (E₀ : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime) :
    Finite (E₀.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  have _ : Fact p.Prime := ⟨hp⟩
  let S := { xy : ZMod p × ZMod p //
    (E₀.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular xy.1 xy.2 }
  have _ : Finite S := Subtype.finite
  exact Finite.of_equiv (Option S)
    (E₀.map (Int.castRingHom (ZMod p))).toAffine.nonsingularPointEquiv.symm

section PrimeTwo

private lemma natCard_residueField_adicCompletionIntegers_two
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(2 : ℤ)}) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = 2 := by
  let e₁ : ℤ ⧸ Ideal.span {(2 : ℤ)} ≃+* ZMod 2 := Int.quotientSpanNatEquivZMod 2
  let e₂ : ℤ ⧸ v.asIdeal ≃+* ℤ ⧸ Ideal.span {(2 : ℤ)} := Ideal.quotEquivOfEq hv
  let e₃ : ℤ ⧸ v.asIdeal ≃+* ResidueField (v.adicCompletionIntegers ℚ) :=
    v.residueFieldEquivAdicCompletionIntegers
  have e : ResidueField (v.adicCompletionIntegers ℚ) ≃ ZMod 2 :=
    (e₃.symm.trans (e₂.trans e₁)).toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card 2]

private lemma span_two_adicCompletionIntegers_eq_maximalIdeal
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(2 : ℤ)}) :
    Ideal.span {(2 : v.adicCompletionIntegers ℚ)} =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
  have h := congrArg (Ideal.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))) hv
  rw [v.map_asIdeal_adicCompletionIntegers, Ideal.map_span, Set.image_singleton,
    map_ofNat] at h
  exact h.symm

private lemma eq_zero_of_mem_formalPointFiltration_two_of_nsmul_eq_zero
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(2 : ℤ)})
    (C : WeierstrassCurve (v.adicCompletionIntegers ℚ))
    [(C.baseChange (v.adicCompletion ℚ)).IsElliptic]
    [d : DecidableEq (v.adicCompletion ℚ)]
    {n : ℕ} (hn : n ≠ 0) {Q : (C.baseChange (v.adicCompletion ℚ)).toAffine.Point}
    (hQ : Q ∈ C.formalPointFiltration v 2) (hQn : n • Q = 0) : Q = 0 := by
  cases Subsingleton.elim d (fun a b ↦ Classical.propDecidable (a = b))
  classical
  have _ : IsLinearTopology (v.adicCompletionIntegers ℚ) (v.adicCompletionIntegers ℚ) :=
    v.isAdic_maximalIdeal_adicCompletionIntegers (K := ℚ) ▸
      Ideal.isLinearTopology (maximalIdeal (v.adicCompletionIntegers ℚ))
  have _ : Fact (IsAdic (maximalIdeal (v.adicCompletionIntegers ℚ))) :=
    ⟨v.isAdic_maximalIdeal_adicCompletionIntegers (K := ℚ)⟩
  have h2_ideal : Ideal.span {(2 : v.adicCompletionIntegers ℚ)} =
      maximalIdeal (v.adicCompletionIntegers ℚ) ^ 1 := by
    rw [pow_one]
    exact span_two_adicCompletionIntegers_eq_maximalIdeal v hv
  have h2_inj := FormalGroupPoint.nsmul_filtration_injective (W := C) h2_ideal (by omega : 1 < 2)
  induction n using Nat.strongRecOn generalizing Q with
  | ind n ih =>
    by_cases h2dvd : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2dvd
      have hm0 : m ≠ 0 := by rintro rfl; exact hn (mul_zero 2)
      have hm_lt : m < 2 * m := by omega
      have hmQ_mem : m • Q ∈ C.formalPointFiltration v 2 :=
        (C.formalPointFiltration v 2).nsmul_mem hQ m
      have h2mQ : 2 • (m • Q) = 0 := by
        rw [← mul_nsmul, mul_comm]
        exact hQn
      obtain ⟨t, ht_mem, ht_eq⟩ := (C.mem_formalPointFiltration_iff v 2 (m • Q)).mp hmQ_mem
      have h2t : 2 • (⟨t, FormalGroupPoint.mem_filtration.mpr ht_mem⟩ :
          FormalGroupPoint.filtration C (maximalIdeal (v.adicCompletionIntegers ℚ)) 2) = 0 := by
        apply Subtype.ext
        apply (C.formalPointHomAdicCompletion_injective v)
        rw [AddSubgroup.coe_nsmul, map_nsmul, ZeroMemClass.coe_zero, map_zero, ht_eq]
        exact h2mQ
      have ht0 : t = 0 := by
        have := h2_inj (a₁ := ⟨t, FormalGroupPoint.mem_filtration.mpr ht_mem⟩) (a₂ := 0)
          (by simpa using h2t)
        exact congrArg Subtype.val this
      have hmQ0 : m • Q = 0 := by
        rw [← ht_eq, ht0, map_zero]
      exact ih m hm_lt hm0 hQ hmQ0
    · refine C.eq_zero_of_mem_kerReduction_of_nsmul_eq_zero_of_forall_prime_dvd v hn ?_
        (C.formalPointFiltration_le_kerReduction v 2 hQ) hQn
      intro q hq hqn
      have hq2 : q ≠ 2 := fun h ↦ h2dvd (h ▸ hqn)
      exact natCast_notMem_asIdeal_pow_pred_of_two hq hq2 hv

private lemma xCoord_cast {F : Type*} [Field F] [DecidableEq F]
    {V₁ V₂ : WeierstrassCurve F} (h : V₁ = V₂) (Q : V₁.toAffine.Point) :
    (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h Q).xCoord = Q.xCoord := by
  subst h
  rfl

end PrimeTwo

/-- At `p = 2`, if `E` has good reduction at `2`, the kernel of the restriction of the reduction
homomorphism to `E(ℚ)_tors` has cardinality dividing `2`, and is isomorphic to `ZMod 1` or
`ZMod 2`. -/
theorem natCard_ker_reductionHom_torsion_dvd_two (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(2 : ℤ)})
    [hgood : E.HasGoodReduction (v.valuation ℚ).valuationSubring]
    [DecidableEq (ResidueField (v.valuation ℚ).valuationSubring)] :
    Nat.card (torsionReductionHom E v).ker ∣ 2 ∧
      (Nonempty ((torsionReductionHom E v).ker ≃+ ZMod 1) ∨
        Nonempty ((torsionReductionHom E v).ker ≃+ ZMod 2)) := by
  classical
  let coeHom : ℚ →+* v.adicCompletion ℚ :=
    { toFun := fun k ↦ (WithVal.toVal (v.valuation ℚ) k : v.adicCompletion ℚ)
      map_one' := HeightOneSpectrum.adicCompletion.coe_one ℚ v
      map_mul' := HeightOneSpectrum.adicCompletion.coe_mul ℚ v
      map_zero' := HeightOneSpectrum.adicCompletion.coe_zero ℚ v
      map_add' := HeightOneSpectrum.adicCompletion.coe_add ℚ v }
  have hval (a : ℚ) : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) a) = v.valuation ℚ a := by
    have heq : algebraMap ℚ (v.adicCompletion ℚ) = coeHom := Subsingleton.elim _ _
    rw [heq]
    exact v.valuedAdicCompletion_eq_valuation' a
  have _ : (integralModel (v.valuation ℚ).valuationSubring E.toAffine).IsElliptic :=
    isElliptic_integralModel_of_hasGoodReduction E v
  -- Transport the integral model from `(v.valuation ℚ).valuationSubring` to `O_v`.
  let φ : (v.valuation ℚ).valuationSubring →+* v.adicCompletionIntegers ℚ :=
    RingHom.codRestrict
      ((algebraMap ℚ (v.adicCompletion ℚ)).comp (v.valuation ℚ).valuationSubring.subtype)
      (v.adicCompletionIntegers ℚ).toSubring fun x ↦ by
        rw [RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype,
          ValuationSubring.mem_toSubring, HeightOneSpectrum.mem_adicCompletionIntegers]
        exact (hval (x : ℚ)).trans_le x.2
  let E_int : WeierstrassCurve (v.valuation ℚ).valuationSubring :=
    integralModel (v.valuation ℚ).valuationSubring E
  let C : WeierstrassCurve (v.adicCompletionIntegers ℚ) := E_int.map φ
  have hCE : E.map (algebraMap ℚ (v.adicCompletion ℚ)) =
      C.baseChange (v.adicCompletion ℚ) := by
    have hcomp : (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)).comp φ =
        (algebraMap ℚ (v.adicCompletion ℚ)).comp
          (algebraMap (v.valuation ℚ).valuationSubring ℚ) := by
      ext x
      rfl
    have hbase : E_int.baseChange ℚ = E :=
      baseChange_integralModel_eq (v.valuation ℚ).valuationSubring E
    calc E.map (algebraMap ℚ (v.adicCompletion ℚ))
        = (E_int.baseChange ℚ).map (algebraMap ℚ (v.adicCompletion ℚ)) := by rw [hbase]
      _ = E_int.map ((algebraMap ℚ (v.adicCompletion ℚ)).comp
            (algebraMap (v.valuation ℚ).valuationSubring ℚ)) := by
          rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      _ = E_int.map ((algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)).comp φ) := by
          rw [hcomp]
      _ = C.baseChange (v.adicCompletion ℚ) := by
          rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  have hC_ell : C.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff,
      show C.Δ = φ E_int.Δ from WeierstrassCurve.map_Δ E_int φ]
    have hΔ_unit : IsUnit E_int.Δ :=
      (hasGoodReduction_iff_isUnit_integralModel_Δ (v.valuation ℚ).valuationSubring E).mp hgood
    exact hΔ_unit.map φ
  have _ : (C.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs
      (C.map (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))).IsElliptic
  have _ : IsIntegral (v.adicCompletionIntegers ℚ) (C.baseChange (v.adicCompletion ℚ)) :=
    ⟨C, rfl⟩
  have _ : ((C.baseChange (v.adicCompletion ℚ)).integralModel
      (v.adicCompletionIntegers ℚ)).IsElliptic := by
    rw [integralModel_baseChange_self]
    exact hC_ell
  have _ : (integralModel
      (Valued.v : Valuation (v.adicCompletion ℚ) (WithZero (Multiplicative ℤ))).valuationSubring
      (C.baseChange (v.adicCompletion ℚ)).toAffine).IsElliptic :=
    inferInstanceAs (((C.baseChange (v.adicCompletion ℚ)).integralModel
      (v.adicCompletionIntegers ℚ)).IsElliptic)
  -- Embed `(torsionReductionHom E v).ker` into `AddCommGroup.torsion (C.kerReduction v)`.
  let castEquiv : (E.map (algebraMap ℚ (v.adicCompletion ℚ))).toAffine.Point ≃+
      (C.baseChange (v.adicCompletion ℚ)).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve (v.adicCompletion ℚ) ↦ V.toAffine.Point) hCE
  have hcast_inj : Function.Injective castEquiv := castEquiv.injective
  let mapAlongHom : E.toAffine.Point →+
      (E.map (algebraMap ℚ (v.adicCompletion ℚ))).toAffine.Point :=
    { toFun := Affine.Point.mapAlong (algebraMap ℚ (v.adicCompletion ℚ))
        (algebraMap ℚ (v.adicCompletion ℚ)).injective
      map_zero' := Affine.Point.mapAlong_zero _ _
      map_add' := fun P Q ↦ Affine.Point.mapAlong_add _ _ P Q }
  let mapToF_v : E.toAffine.Point →+ (C.baseChange (v.adicCompletion ℚ)).toAffine.Point :=
    castEquiv.toAddMonoidHom.comp mapAlongHom
  have hmap_inj : Function.Injective mapToF_v :=
    hcast_inj.comp
      (Affine.Point.mapAlong_injective _ (algebraMap ℚ (v.adicCompletion ℚ)).injective)
  have hmem_ker (P : (torsionReductionHom E v).ker) :
      mapToF_v P.1.1 ∈ C.kerReduction v := by
    rw [Affine.Point.mem_kerReduction_iff_reductionHom_eq_zero v C,
      Affine.Point.reductionHom_eq_zero_iff]
    have hred0 : Affine.Point.reductionHom (v.valuation ℚ) (W := E.toAffine) P.1.1 = 0 := P.2
    rcases (Affine.Point.reductionHom_eq_zero_iff (v.valuation ℚ) P.1.1).mp hred0 with
      hP0 | hx_lt
    · left
      rw [hP0, map_zero]
    · right
      dsimp only [mapToF_v, mapAlongHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [xCoord_cast hCE, Affine.Point.xCoord_mapAlong, hval]
      exact hx_lt
  let ι : (torsionReductionHom E v).ker →+ AddCommGroup.torsion (C.kerReduction v) :=
    { toFun := fun P ↦ ⟨⟨mapToF_v P.1.1, hmem_ker P⟩, by
        obtain ⟨n, hn_pos, hnP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp P.1.2
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩
        ext
        change n • mapToF_v P.1.1 = 0
        rw [← map_nsmul, hnP, map_zero]⟩
      map_zero' := by ext; simp
      map_add' := fun P Q ↦ by ext; simp }
  have hι_inj : Function.Injective ι := by
    intro P Q hPQ
    apply Subtype.ext
    apply Subtype.ext
    exact hmap_inj
      (congrArg (fun x ↦ (x.1 : (C.baseChange (v.adicCompletion ℚ)).toAffine.Point)) hPQ)
  have hdvd₁ : Nat.card (torsionReductionHom E v).ker ∣
      Nat.card (AddCommGroup.torsion (C.kerReduction v)) :=
    AddSubgroup.card_dvd_of_injective ι hι_inj
  -- Embed `AddCommGroup.torsion (C.kerReduction v)` into `C.kerReduction v ⧸ filtration 2`.
  let H : AddSubgroup (C.kerReduction v) :=
    (C.formalPointFiltration v 2).addSubgroupOf (C.kerReduction v)
  let qHom : AddCommGroup.torsion (C.kerReduction v) →+ C.kerReduction v ⧸ H :=
    (QuotientAddGroup.mk' H).comp (AddCommGroup.torsion (C.kerReduction v)).subtype
  have hqHom_inj : Function.Injective qHom := by
    refine (injective_iff_map_eq_zero qHom).mpr fun Q hQ ↦ ?_
    rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hQ
    obtain ⟨n, hn_pos, hnQ⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp Q.2
    have hQn0 : n • (Q.1 : (C.baseChange (v.adicCompletion ℚ)).toAffine.Point) = 0 := by
      have := congrArg
        (fun x : C.kerReduction v ↦ (x : (C.baseChange (v.adicCompletion ℚ)).toAffine.Point)) hnQ
      simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using this
    have hQ0 := eq_zero_of_mem_formalPointFiltration_two_of_nsmul_eq_zero v hv C hn_pos.ne' hQ hQn0
    exact Subtype.ext (Subtype.ext hQ0)
  have hdvd₂ : Nat.card (AddCommGroup.torsion (C.kerReduction v)) ∣
      Nat.card (C.kerReduction v ⧸ H) :=
    AddSubgroup.card_dvd_of_injective qHom hqHom_inj
  have hcard_quot : Nat.card (C.kerReduction v ⧸ H) = 2 := by
    rw [← AddSubgroup.index_eq_card]
    change (C.formalPointFiltration v 2).relIndex (C.kerReduction v) = 2
    rw [← C.formalPointFiltration_one v, show (2 : ℕ) = 1 + 1 from rfl,
      C.relIndex_formalPointFiltration v one_ne_zero 1, pow_one]
    exact natCard_residueField_adicCompletionIntegers_two v hv
  have hdvd : Nat.card (torsionReductionHom E v).ker ∣ 2 :=
    hdvd₁.trans (hdvd₂.trans (hcard_quot ▸ dvd_rfl))
  refine ⟨hdvd, ?_⟩
  have hfin_quot : Finite (C.kerReduction v ⧸ H) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_quot]; exact two_ne_zero)
  have hfin_tor : Finite (AddCommGroup.torsion (C.kerReduction v)) :=
    Finite.of_injective qHom hqHom_inj
  have hfin_ker : Finite (torsionReductionHom E v).ker :=
    Finite.of_injective ι hι_inj
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · left
    have _ : Subsingleton (torsionReductionHom E v).ker :=
      (Nat.card_eq_one_iff_exists.mp h1).elim fun a ha ↦ ⟨fun x y ↦ (ha x).trans (ha y).symm⟩
    exact ⟨{
      toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
  · right
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨addEquivOfPrimeCardEq h2 (by rw [Nat.card_eq_fintype_card, ZMod.card 2])⟩

/-- Husemöller's torsion-reduction theorem: for an elliptic curve `E` over `ℚ` with good
reduction at a prime `p`, the restriction of reduction modulo `p` to `E(ℚ)_tors` is injective if
`p ≠ 2`, and has kernel dividing `2` (isomorphic to `ZMod 1` or `ZMod 2`) if `p = 2`. -/
theorem husemoller_torsion_reduction (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(p : ℤ)})
    [E.HasGoodReduction (v.valuation ℚ).valuationSubring]
    [DecidableEq (ResidueField (v.valuation ℚ).valuationSubring)] :
    (p ≠ 2 → Function.Injective (torsionReductionHom E v)) ∧
      (p = 2 → Nat.card (torsionReductionHom E v).ker ∣ 2 ∧
        (Nonempty ((torsionReductionHom E v).ker ≃+ ZMod 1) ∨
          Nonempty ((torsionReductionHom E v).ker ≃+ ZMod 2))) :=
  ⟨fun hp2 ↦ reductionHom_torsion_injective_of_odd E hp hp2 v hv,
   fun hp2 ↦ natCard_ker_reductionHom_torsion_dvd_two E v (by rw [hv, hp2]; rfl)⟩

end TorsionReduction

section CremonaRankModTwo

open scoped DirectSum in
private lemma equiv_fin_int_of_fg_of_torsion_eq_bot {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] (htor : AddCommGroup.torsion G = ⊥) :
    Nonempty (G ≃+ (Fin (Module.finrank ℤ G) → ℤ)) := by
  obtain ⟨n, ι, _, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have _ (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have _ : Finite (⨁ i : ι, ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have _ : Subsingleton (⨁ i : ι, ZMod (p i ^ e i)) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun t ↦ ?_
    obtain ⟨k, hk_pos, hkt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite t)
    have hmem : eqv.symm (0, t) ∈ AddCommGroup.torsion G := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk_pos, ?_⟩
      rw [← map_nsmul, Prod.smul_mk, nsmul_zero, hkt, ← Prod.zero_eq_mk, map_zero]
    rw [htor, AddSubgroup.mem_bot] at hmem
    have h0 := congrArg eqv hmem
    rw [eqv.apply_symm_apply, map_zero] at h0
    exact congrArg Prod.snd h0
  let prodEquiv : (Fin n →₀ ℤ) × (⨁ i : ι, ZMod (p i ^ e i)) ≃+ (Fin n → ℤ) :=
    { toFun := fun x i ↦ x.1 i
      invFun := fun f ↦ (Finsupp.equivFunOnFinite.symm f, 0)
      left_inv := fun x ↦ Prod.ext (Finsupp.equivFunOnFinite.symm_apply_apply x.1)
        (Subsingleton.elim _ _)
      right_inv := fun f ↦ Finsupp.equivFunOnFinite.apply_symm_apply f
      map_add' := fun x y ↦ by ext i; simp }
  let gEquiv : G ≃+ (Fin n → ℤ) := eqv.trans prodEquiv
  have hrk : Module.finrank ℤ G = n := by
    rw [gEquiv.toIntLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  exact ⟨hrk ▸ gEquiv⟩

private lemma quotient_two_nsmul_equiv_of_addEquiv_fin_int {G : Type*} [AddCommGroup G]
    {r : ℕ} (e : G ≃+ (Fin r → ℤ)) :
    Nonempty ((G ⧸ (nsmulAddMonoidHom (α := G) 2).range) ≃+ (Fin r → ZMod 2)) := by
  let q : G →+ (Fin r → ZMod 2) :=
    { toFun := fun g i ↦ (e g i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun g₁ g₂ ↦ by ext i; simp }
  have hq_surj : Function.Surjective q := by
    intro f
    refine ⟨e.symm (fun i ↦ ((f i).val : ℤ)), ?_⟩
    ext i
    simp [q]
  have hq_ker : q.ker = (nsmulAddMonoidHom (α := G) 2).range := by
    ext g
    rw [AddMonoidHom.mem_ker, funext_iff]
    simp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · intro hdvd
      refine ⟨e.symm (fun i ↦ e g i / 2), ?_⟩
      apply e.injective
      rw [map_nsmul, e.apply_symm_apply]
      ext i
      simpa [nsmul_eq_mul] using Int.mul_ediv_cancel' (hdvd i)
    · rintro ⟨x, rfl⟩ i
      rw [map_nsmul]
      simp
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hq_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q hq_surj)⟩

/-- Cremona's theorem on `E(ℚ) / 2E(ℚ)`: if an elliptic curve `E` over `ℚ` has trivial rational
torsion, then `E(ℚ) / 2E(ℚ)` is an elementary abelian `2`-group of order `2 ^ r`, isomorphic to
`Fin r → ZMod 2`, where `r = Module.finrank ℤ E(ℚ)` is the Mordell–Weil rank. -/
theorem cremona_quotient_two_nsmul (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (htor : AddCommGroup.torsion E.toAffine.Point = ⊥) :
    (∀ x : E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) 2).range,
      (2 : ℕ) • x = 0) ∧
    Nat.card (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) 2).range) =
      2 ^ Module.finrank ℤ E.toAffine.Point ∧
    Nonempty ((E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) 2).range) ≃+
      (Fin (Module.finrank ℤ E.toAffine.Point) → ZMod 2)) := by
  have _ : AddGroup.FG E.toAffine.Point := mordellWeil_fg_of_numberField E
  obtain ⟨e⟩ := equiv_fin_int_of_fg_of_torsion_eq_bot htor
  obtain ⟨qEquiv⟩ := quotient_two_nsmul_equiv_of_addEquiv_fin_int e
  refine ⟨?_, ?_, ⟨qEquiv⟩⟩
  · intro x
    apply qEquiv.injective
    rw [map_nsmul, map_zero]
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
      Pi.zero_apply]
  · rw [← AddSubgroup.index_eq_card, AddSubgroup.index_range_nsmul_of_fg]
    have hker : (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker = ⊥ := by
      rw [AddSubgroup.eq_bot_iff_forall]
      intro P hP
      have htorP : P ∈ AddCommGroup.torsion E.toAffine.Point :=
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, Nat.zero_lt_two, hP⟩
      rwa [htor, AddSubgroup.mem_bot] at htorP
    rw [hker, Nat.card_eq_one_iff_exists.mpr ⟨0, fun x ↦ Subtype.ext x.2⟩, mul_one]

end CremonaRankModTwo

end Papers.arxiv_2201_00310
