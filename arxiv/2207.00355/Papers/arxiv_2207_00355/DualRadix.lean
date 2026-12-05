module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_00355.DualNumberSystem
public import Papers.arxiv_2207_00355.RadixEngine

/-!
# Dual Fundamental Domains and Radix Representations

This module formalizes Section 5 (*Radix representations*, Proposition 5.1  and
Theorem 5.1 ) of Sayed Kossentini, *Radix form in Hyperbolic and Dual numbers*
(`arXiv:2207.00355v1`) for the real dual numbers $\mathbb{A} = \mathrm{DualNumber}\,\mathbb{R}$
(`DualNumber ℝ`) and dual Gaussian integers $\mathcal{G}_{\mathbb{A}} = \mathbb{Z}[\varepsilon]$
(`DualNumber ℤ` and `Papers.arxiv_2207_00355.Dual.dualGaussianSubring`), proved under standard
Lean axioms.

Using the Euclidean operator Banach-lattice norm `rieszNorm` and the homeomorphic Banach lattice
algebra `RieszDualNumber`, we prove:

1. **Finite quotients and finiteness of complete residue systems**: for any `q` in `DualNumber ℤ`
   (or `dualGaussianSubring`) with nonzero scalar part, the quotient modulo `Ideal.span {q}` is
   finite and every complete residue system modulo `q` is finite.
2. **General Section 5 theorems**: for any number system `(q, 𝔑)` in `DualNumber ℤ` or
   `dualGaussianSubring` with `q.fst ≠ 0` and `rieszNorm (q⁻¹) < 1`, the fundamental domain in
   `DualNumber ℝ` (with its standard product topology) is compact, and every `z : DualNumber ℝ`
   admits a radix expansion `z = ∑ j, η_j q^j + ∑' i, μ_i (q^(i+1))⁻¹` with digits in `𝔑`.
3. **Unconditional canonical Section 5 theorems**: specializing to `(q, canonicalDigitSet q)`
   and `(q, gaussianSubringCanonicalDigitSet q)`, where `q.fst ≠ 0` and `rieszNorm (q⁻¹) < 1`
   follow automatically from `isNumberSystem_canonicalDigitSet_iff` (`a ≤ -2`).
4. **Concrete end-to-end dual radix benchmark**: `exists_radix_neg_two_add_eps` at base
   `q = -2 + ε`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2207_00355.Dual`:

- `finite_quotient_span_singleton_int`, `finite_of_isCompleteResidueSystem_dualNumberInt`,
  `finite_of_isCompleteResidueSystem_gaussianSubring`
- `isCompact_fundamentalDomain_dualNumberInt`, `exists_hasSum_radix_dualNumberInt`,
  `exists_radix_dualNumberInt`
- `isCompact_fundamentalDomain_gaussianSubring`, `exists_hasSum_radix_gaussianSubring`,
  `exists_radix_gaussianSubring`
- `isCompact_fundamentalDomain_canonicalDigitSet`,
  `isCompact_fundamentalDomain_gaussianSubringCanonicalDigitSet`,
  `exists_hasSum_radix_canonicalDigitSet`, `exists_radix_ringInverse_canonicalDigitSet`,
  `exists_radix_canonicalDigitSet`, `exists_hasSum_radix_gaussianSubringCanonicalDigitSet`,
  `exists_radix_ringInverse_gaussianSubringCanonicalDigitSet`,
  `exists_radix_gaussianSubringCanonicalDigitSet`
- `exists_radix_neg_two_add_eps`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.00355v1`), Section 5
(lines 370–429):
-  (eq. 5.1) and  (Proposition 5.1, lines 376–399):
  `isCompact_fundamentalDomain_dualNumberInt`, `isCompact_fundamentalDomain_gaussianSubring`,
  `isCompact_fundamentalDomain_canonicalDigitSet`,
  `isCompact_fundamentalDomain_gaussianSubringCanonicalDigitSet`.
-  (Theorem 5.1, eq. 5.2, lines 400–429):
  `exists_hasSum_radix_dualNumberInt`, `exists_radix_dualNumberInt`,
  `exists_hasSum_radix_gaussianSubring`, `exists_radix_gaussianSubring`,
  `exists_hasSum_radix_canonicalDigitSet`, `exists_radix_ringInverse_canonicalDigitSet`,
  `exists_radix_canonicalDigitSet`, `exists_hasSum_radix_gaussianSubringCanonicalDigitSet`,
  `exists_radix_ringInverse_gaussianSubringCanonicalDigitSet`,
  `exists_radix_gaussianSubringCanonicalDigitSet`, `exists_radix_neg_two_add_eps`.

## Formalization Notes

None. Theorem 4.1 (`isNumberSystem_canonicalDigitSet_iff`) holds literally for dual Gaussian
integer bases `q = a ± ε` with `a ≤ -2`, so Section 5's dual compactness and radix representation
results apply unconditionally to all canonical dual number systems as stated.
-/

public section

namespace Papers.arxiv_2207_00355.Dual

open TrivSqZeroExt DualNumber
open scoped Papers.arxiv_2207_00355.Dual

/-! ### 1. Finite Quotients and Finiteness of Complete Residue Systems -/

/-- For any dual Gaussian integer `q : DualNumber ℤ` with nonzero scalar part `q.fst ≠ 0`, the
quotient ring `DualNumber ℤ ⧸ Ideal.span {q}` is finite. -/
theorem finite_quotient_span_singleton_int {q : DualNumber ℤ} (hq : q.fst ≠ 0) :
    Finite (DualNumber ℤ ⧸ Ideal.span {q}) := by
  let N : ℕ := q.fst.natAbs ^ 2
  have hN_pos : 0 < N := sq_pos_of_pos (Int.natAbs_pos.mpr hq)
  have hN_int_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN_pos
  have hdvd_N : q ∣ (N : DualNumber ℤ) := by
    refine ⟨DualNumber.conj q, ?_⟩
    rw [DualNumber.mul_conj]
    ext
    · rw [fst_inl, fst_natCast]
      push_cast [N]
      exact sq_abs q.fst
    · simp
  let g : Fin N × Fin N → DualNumber ℤ ⧸ Ideal.span {q} :=
    fun p ↦ Ideal.Quotient.mk (Ideal.span {q}) (inl (p.1 : ℤ) + inr (p.2 : ℤ))
  refine Finite.of_surjective g fun x ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  let r₁ : ℤ := z.fst % (N : ℤ)
  let r₂ : ℤ := z.snd % (N : ℤ)
  have hr₁_0 : 0 ≤ r₁ := Int.emod_nonneg z.fst hN_int_pos.ne'
  have hr₂_0 : 0 ≤ r₂ := Int.emod_nonneg z.snd hN_int_pos.ne'
  have hr₁_lt : r₁.toNat < N := by
    have hlt : (r₁.toNat : ℤ) < (N : ℤ) := by
      rw [Int.toNat_of_nonneg hr₁_0]
      exact Int.emod_lt_of_pos z.fst hN_int_pos
    exact Int.ofNat_lt.mp hlt
  have hr₂_lt : r₂.toNat < N := by
    have hlt : (r₂.toNat : ℤ) < (N : ℤ) := by
      rw [Int.toNat_of_nonneg hr₂_0]
      exact Int.emod_lt_of_pos z.snd hN_int_pos
    exact Int.ofNat_lt.mp hlt
  refine ⟨(⟨r₁.toNat, hr₁_lt⟩, ⟨r₂.toNat, hr₂_lt⟩), ?_⟩
  dsimp only [g]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hsub : (inl (r₁.toNat : ℤ) + inr (r₂.toNat : ℤ) : DualNumber ℤ) - z =
      (N : DualNumber ℤ) * (inl (-(z.fst / (N : ℤ))) + inr (-(z.snd / (N : ℤ)))) := by
    have h1 : (r₁.toNat : ℤ) = r₁ := Int.toNat_of_nonneg hr₁_0
    have h2 : (r₂.toNat : ℤ) = r₂ := Int.toNat_of_nonneg hr₂_0
    ext
    · simp only [fst_sub, fst_add, fst_inl, fst_inr, add_zero, fst_mul, fst_natCast, h1]
      linarith [Int.mul_ediv_add_emod z.fst (N : ℤ)]
    · simp only [snd_sub, snd_add, snd_inl, snd_inr, zero_add, DualNumber.snd_mul, fst_natCast,
        snd_natCast, zero_mul, add_zero, h2]
      linarith [Int.mul_ediv_add_emod z.snd (N : ℤ)]
  rw [hsub]
  exact dvd_mul_of_dvd_left hdvd_N _

/-- Every complete residue system modulo `q` in `DualNumber ℤ` with `q.fst ≠ 0` is finite. -/
theorem finite_of_isCompleteResidueSystem_dualNumberInt {q : DualNumber ℤ}
    {𝔑 : Set (DualNumber ℤ)} (hCRS : IsCompleteResidueSystem q 𝔑) (hq : q.fst ≠ 0) :
    𝔑.Finite :=
  finite_of_isCompleteResidueSystem_of_finite_quotient hCRS
    (finite_quotient_span_singleton_int hq)

private lemma fst_dualNumberIntEquivGaussian_symm_ne_zero {q : dualGaussianSubring}
    (hq : (q : DualNumber ℝ).fst ≠ 0) :
    (dualNumberIntEquivGaussian.symm q).fst ≠ 0 := by
  let q₀ : DualNumber ℤ := dualNumberIntEquivGaussian.symm q
  have hq₀_eq : castDualNumberIntRingHom q₀ = (q : DualNumber ℝ) := by
    simpa only [coe_dualNumberIntEquivGaussian_apply] using
      congrArg Subtype.val (dualNumberIntEquivGaussian.apply_symm_apply q)
  have hfst : (q₀.fst : ℝ) ≠ 0 := by
    rw [← fst_castDualNumberIntRingHom, hq₀_eq]
    exact hq
  exact Int.cast_ne_zero.mp hfst

/-- Every complete residue system modulo `q` in `dualGaussianSubring` with
`(q : DualNumber ℝ).fst ≠ 0` is finite. -/
theorem finite_of_isCompleteResidueSystem_gaussianSubring {q : dualGaussianSubring}
    {𝔑 : Set dualGaussianSubring} (hCRS : IsCompleteResidueSystem q 𝔑)
    (hq : (q : DualNumber ℝ).fst ≠ 0) :
    𝔑.Finite := by
  let q₀ : DualNumber ℤ := dualNumberIntEquivGaussian.symm q
  have hq₀ : q₀.fst ≠ 0 := fst_dualNumberIntEquivGaussian_symm_ne_zero hq
  have hCRS₀ : IsCompleteResidueSystem q₀ (dualNumberIntEquivGaussian.symm '' 𝔑) :=
    (IsCompleteResidueSystem.map_ringEquiv dualNumberIntEquivGaussian.symm).mpr hCRS
  have hfin₀ : (dualNumberIntEquivGaussian.symm '' 𝔑).Finite :=
    finite_of_isCompleteResidueSystem_dualNumberInt hCRS₀ hq₀
  have himg : dualNumberIntEquivGaussian '' (dualNumberIntEquivGaussian.symm '' 𝔑) = 𝔑 := by
    rw [Set.image_image,
      show (fun x ↦ dualNumberIntEquivGaussian (dualNumberIntEquivGaussian.symm x)) = id from
        funext dualNumberIntEquivGaussian.apply_symm_apply,
      Set.image_id]
  rw [← himg]
  exact hfin₀.image dualNumberIntEquivGaussian

/-! ### 2. Topological Transport Helpers for `RieszDualNumber` -/

private lemma continuous_rieszRingEquiv :
    Continuous (RieszDualNumber.ofDualNumber.toRingEquiv : DualNumber ℝ → RieszDualNumber) := by
  have heq : (RieszDualNumber.ofDualNumber.toRingEquiv : DualNumber ℝ → RieszDualNumber) =
      RieszDualNumber.ofDualNumberHomeomorph :=
    funext fun z ↦ (RieszDualNumber.ofDualNumberHomeomorph_apply z).symm
  rw [heq]
  exact RieszDualNumber.ofDualNumberHomeomorph.continuous

private lemma continuous_rieszRingEquiv_symm :
    Continuous (RieszDualNumber.ofDualNumber.toRingEquiv.symm :
      RieszDualNumber → DualNumber ℝ) := by
  have heq : (RieszDualNumber.ofDualNumber.toRingEquiv.symm : RieszDualNumber → DualNumber ℝ) =
      RieszDualNumber.ofDualNumberHomeomorph.symm :=
    funext fun u ↦ (RieszDualNumber.ofDualNumberHomeomorph_symm_apply u).symm
  rw [heq]
  exact RieszDualNumber.ofDualNumberHomeomorph.symm.continuous

private lemma map_ringInverse_of_isUnit {H₁ H₂ F : Type*} [CommRing H₁] [CommRing H₂]
    [FunLike F H₁ H₂] [RingHomClass F H₁ H₂] (f : F) {u : H₁} (hu : IsUnit u) :
    f (Ring.inverse u) = Ring.inverse (f u) := by
  obtain ⟨v, rfl⟩ := hu
  let w : H₂ˣ := Units.map (RingHomClass.toRingHom f).toMonoidHom v
  have hw : (w : H₂) = f v := rfl
  have hwi : (↑w⁻¹ : H₂) = f (↑v⁻¹) := rfl
  rw [Ring.inverse_unit, ← hwi, ← hw, Ring.inverse_unit]

private lemma norm_ringInverse_ofDualNumber_lt_one {w : DualNumber ℝ} (hw : IsUnit w)
    (hr : rieszNorm (w⁻¹) < 1) :
    ‖Ring.inverse (RieszDualNumber.ofDualNumber.toRingEquiv w)‖ < 1 := by
  let e : DualNumber ℝ ≃+* RieszDualNumber := RieszDualNumber.ofDualNumber.toRingEquiv
  obtain ⟨u, rfl⟩ := hw
  let v : RieszDualNumberˣ := Units.map e.toMonoidHom u
  have hv_inv : Ring.inverse (e u) = e (Ring.inverse u) := by
    change Ring.inverse (v : RieszDualNumber) = e (Ring.inverse (u : DualNumber ℝ))
    rw [Ring.inverse_unit, Ring.inverse_unit]
    rfl
  rw [hv_inv, ringInverse_eq_inv]
  change ‖RieszDualNumber.ofDualNumber ((u : DualNumber ℝ)⁻¹)‖ < 1
  rwa [RieszDualNumber.norm_ofDualNumber]

private lemma image_val_dualNumberIntEquivGaussian (𝔑 : Set (DualNumber ℤ)) :
    Subtype.val '' (dualNumberIntEquivGaussian '' 𝔑) = castDualNumberIntRingHom '' 𝔑 := by
  rw [Set.image_image]
  rfl

/-! ### 3. General Section 5 Theorems for `DualNumber ℤ` and `dualGaussianSubring` -/

/-- For any number system `(q, 𝔑)` in `dualGaussianSubring` with `(q : DualNumber ℝ).fst ≠ 0` and
`rieszNorm ((q : DualNumber ℝ)⁻¹) < 1`, the fundamental domain in `DualNumber ℝ` (with its
standard product topology) is compact. -/
theorem isCompact_fundamentalDomain_gaussianSubring {q : dualGaussianSubring}
    {𝔑 : Set dualGaussianSubring} (hns : IsNumberSystem q 𝔑)
    (hq : (q : DualNumber ℝ).fst ≠ 0) (hr : rieszNorm ((q : DualNumber ℝ)⁻¹) < 1) :
    IsCompact (fundamentalDomain (q : DualNumber ℝ) (Subtype.val '' 𝔑)) := by
  let e : DualNumber ℝ ≃+* RieszDualNumber := RieszDualNumber.ofDualNumber.toRingEquiv
  have hu : IsUnit (q : DualNumber ℝ) := (isUnit_real_iff_fst_ne_zero _).mpr hq
  have hfin : 𝔑.Finite :=
    finite_of_isCompleteResidueSystem_gaussianSubring hns.isCompleteResidueSystem hq
  have huR : IsUnit (e (q : DualNumber ℝ)) := hu.map e
  have hrR : ‖Ring.inverse (e (q : DualNumber ℝ))‖ < 1 :=
    norm_ringInverse_ofDualNumber_lt_one hu hr
  have hfinR : (e '' (Subtype.val '' 𝔑)).Finite := (hfin.image Subtype.val).image e
  have hcompR : IsCompact (fundamentalDomain (e (q : DualNumber ℝ))
      (e '' (Subtype.val '' 𝔑))) :=
    isCompact_fundamentalDomain huR hrR hfinR
  rw [← image_fundamentalDomain_ringEquiv e continuous_rieszRingEquiv
    continuous_rieszRingEquiv_symm] at hcompR
  have himg : e.symm '' (e '' fundamentalDomain (q : DualNumber ℝ) (Subtype.val '' 𝔑)) =
      fundamentalDomain (q : DualNumber ℝ) (Subtype.val '' 𝔑) := by
    rw [Set.image_image, show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply,
      Set.image_id]
  rw [← himg]
  exact hcompR.image continuous_rieszRingEquiv_symm

/-- For any number system `(q, 𝔑)` in `dualGaussianSubring` with `(q : DualNumber ℝ).fst ≠ 0` and
`rieszNorm ((q : DualNumber ℝ)⁻¹) < 1`, every `z : DualNumber ℝ` admits a radix representation in
`HasSum` form. -/
theorem exists_hasSum_radix_gaussianSubring {q : dualGaussianSubring}
    {𝔑 : Set dualGaussianSubring} (hns : IsNumberSystem q 𝔑)
    (hq : (q : DualNumber ℝ).fst ≠ 0) (hr : rieszNorm ((q : DualNumber ℝ)⁻¹) < 1)
    (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → dualGaussianSubring) (μ : ℕ → dualGaussianSubring),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      HasSum (fun i : ℕ ↦ (μ i : DualNumber ℝ) * Ring.inverse ((q : DualNumber ℝ) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1), (η j : DualNumber ℝ) * (q : DualNumber ℝ) ^ (j : ℕ)) := by
  let e : DualNumber ℝ ≃+* RieszDualNumber := RieszDualNumber.ofDualNumber.toRingEquiv
  let ZR : Subring RieszDualNumber := dualGaussianSubring.map e.toRingHom
  have hclosedZR : IsClosed (ZR : Set RieszDualNumber) := by
    have hset : (ZR : Set RieszDualNumber) =
        RieszDualNumber.ofDualNumberHomeomorph '' (dualGaussianSubring : Set (DualNumber ℝ)) := by
      ext u
      simp only [ZR, RingEquiv.toRingHom_eq_coe, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦
          ⟨x, hx, (RieszDualNumber.ofDualNumberHomeomorph_apply x).trans hxu⟩,
        fun ⟨x, hx, hxu⟩ ↦
          ⟨x, hx, (RieszDualNumber.ofDualNumberHomeomorph_apply x).symm.trans hxu⟩⟩
    rw [hset]
    exact RieszDualNumber.ofDualNumberHomeomorph.isClosed_image.mpr isClosed_dualGaussianSubring
  have happroxZR : ∃ B : ℝ, ∀ w : RieszDualNumber, ∃ υ ∈ ZR, ‖w - υ‖ ≤ B := by
    refine ⟨√3, fun w ↦ ?_⟩
    obtain ⟨υ₀, hυ₀, _, _, _, _, hnorm⟩ :=
      exists_mem_dualGaussianSubring_and_sub_bounds (e.symm w)
    refine ⟨e υ₀, ⟨υ₀, hυ₀, rfl⟩, ?_⟩
    have hdiff : w - e υ₀ = RieszDualNumber.ofDualNumber (e.symm w - υ₀) := by
      change w - e υ₀ = e (e.symm w - υ₀)
      rw [map_sub, e.apply_symm_apply]
    rw [hdiff, RieszDualNumber.norm_ofDualNumber]
    exact hnorm
  let eZ : dualGaussianSubring ≃+* ZR :=
    Subring.equivMapOfInjective dualGaussianSubring e.toRingHom e.injective
  have heZ_coe : ∀ x : dualGaussianSubring, (eZ x : RieszDualNumber) = e (x : DualNumber ℝ) :=
    fun _ ↦ rfl
  have hnsZR : IsNumberSystem (eZ q) (eZ '' 𝔑) := (IsNumberSystem.map_ringEquiv eZ).mpr hns
  have hfin : 𝔑.Finite :=
    finite_of_isCompleteResidueSystem_gaussianSubring hns.isCompleteResidueSystem hq
  have hfinZR : (eZ '' 𝔑).Finite := hfin.image eZ
  have hu : IsUnit (q : DualNumber ℝ) := (isUnit_real_iff_fst_ne_zero _).mpr hq
  have huZR : IsUnit ((eZ q : ZR) : RieszDualNumber) := by
    rw [heZ_coe]
    exact hu.map e
  have hrZR : ‖Ring.inverse ((eZ q : ZR) : RieszDualNumber)‖ < 1 := by
    rw [heZ_coe]
    exact norm_ringInverse_ofDualNumber_lt_one hu hr
  obtain ⟨k, ηR, μR, hηR, hμR, hsumR⟩ :=
    exists_hasSum_radix hclosedZR happroxZR hnsZR hfinZR huZR hrZR (e z)
  let η : Fin (k + 1) → dualGaussianSubring := fun j ↦ eZ.symm (ηR j)
  let μ : ℕ → dualGaussianSubring := fun i ↦ eZ.symm (μR i)
  have hη : ∀ j, η j ∈ 𝔑 := by
    intro j
    obtain ⟨r, hr_mem, heq⟩ := hηR j
    simpa only [η, ← heq, eZ.symm_apply_apply] using hr_mem
  have hμ : ∀ i, μ i ∈ 𝔑 := by
    intro i
    obtain ⟨r, hr_mem, heq⟩ := hμR i
    simpa only [μ, ← heq, eZ.symm_apply_apply] using hr_mem
  have hcast_symm : ∀ u : ZR, e (eZ.symm u : DualNumber ℝ) = (u : RieszDualNumber) := fun u ↦ by
    rw [← heZ_coe, eZ.apply_symm_apply]
  refine ⟨k, η, μ, hη, hμ, ?_⟩
  have hmap := hsumR.map e.symm continuous_rieszRingEquiv_symm
  have htarget :
      e.symm (e z - ∑ j : Fin (k + 1), (ηR j : RieszDualNumber) *
        ((eZ q : ZR) : RieszDualNumber) ^ (j : ℕ)) =
        z - ∑ j : Fin (k + 1), (η j : DualNumber ℝ) * (q : DualNumber ℝ) ^ (j : ℕ) := by
    rw [heZ_coe q]
    simp only [η, ← hcast_symm, map_sub, map_sum, map_mul, map_pow, e.symm_apply_apply]
  rw [htarget] at hmap
  refine hmap.congr_fun fun i ↦ ?_
  rw [heZ_coe q]
  simp only [Function.comp_apply, μ, ← hcast_symm, map_mul]
  rw [← map_pow e, map_ringInverse_of_isUnit e.symm ((hu.pow (i + 1)).map e),
    e.symm_apply_apply, e.symm_apply_apply]

/-- For any number system `(q, 𝔑)` in `dualGaussianSubring` with `(q : DualNumber ℝ).fst ≠ 0` and
`rieszNorm ((q : DualNumber ℝ)⁻¹) < 1`, every `z : DualNumber ℝ` admits a radix expansion
`z = ∑ j, η_j q^j + ∑' i, μ_i (q^(i+1))⁻¹` with digits in `𝔑`. -/
theorem exists_radix_gaussianSubring {q : dualGaussianSubring}
    {𝔑 : Set dualGaussianSubring} (hns : IsNumberSystem q 𝔑)
    (hq : (q : DualNumber ℝ).fst ≠ 0) (hr : rieszNorm ((q : DualNumber ℝ)⁻¹) < 1)
    (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → dualGaussianSubring) (μ : ℕ → dualGaussianSubring),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      Summable (fun i : ℕ ↦ (μ i : DualNumber ℝ) * ((q : DualNumber ℝ) ^ (i + 1))⁻¹) ∧
      z = (∑ j : Fin (k + 1), (η j : DualNumber ℝ) * (q : DualNumber ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : DualNumber ℝ) * ((q : DualNumber ℝ) ^ (i + 1))⁻¹ := by
  obtain ⟨k, η, μ, hη, hμ, hsum⟩ := exists_hasSum_radix_gaussianSubring hns hq hr z
  have htsum := hsum.tsum_eq
  simp only [ringInverse_eq_inv] at htsum
  refine ⟨k, η, μ, hη, hμ, ?_, ?_⟩
  · simpa only [ringInverse_eq_inv] using hsum.summable
  · rw [htsum]
    ring

/-- For any number system `(q, 𝔑)` in `DualNumber ℤ` with `q.fst ≠ 0` and
`rieszNorm ((castDualNumberIntRingHom q)⁻¹) < 1`, the fundamental domain in `DualNumber ℝ`
(with its standard product topology) is compact. -/
theorem isCompact_fundamentalDomain_dualNumberInt {q : DualNumber ℤ}
    {𝔑 : Set (DualNumber ℤ)} (hns : IsNumberSystem q 𝔑) (hq : q.fst ≠ 0)
    (hr : rieszNorm ((castDualNumberIntRingHom q)⁻¹) < 1) :
    IsCompact (fundamentalDomain (castDualNumberIntRingHom q)
      (castDualNumberIntRingHom '' 𝔑)) := by
  have hnsG : IsNumberSystem (dualNumberIntEquivGaussian q)
      (dualNumberIntEquivGaussian '' 𝔑) :=
    (IsNumberSystem.map_ringEquiv dualNumberIntEquivGaussian).mpr hns
  have hfst : ((dualNumberIntEquivGaussian q : DualNumber ℝ)).fst ≠ 0 := by
    rw [coe_dualNumberIntEquivGaussian_apply, fst_castDualNumberIntRingHom]
    exact Int.cast_ne_zero.mpr hq
  rw [← coe_dualNumberIntEquivGaussian_apply q, ← image_val_dualNumberIntEquivGaussian 𝔑]
  exact isCompact_fundamentalDomain_gaussianSubring hnsG hfst
    (by rwa [coe_dualNumberIntEquivGaussian_apply])

/-- For any number system `(q, 𝔑)` in `DualNumber ℤ` with `q.fst ≠ 0` and
`rieszNorm ((castDualNumberIntRingHom q)⁻¹) < 1`, every real dual number `z : DualNumber ℝ`
admits a radix representation in `HasSum` form. -/
theorem exists_hasSum_radix_dualNumberInt {q : DualNumber ℤ}
    {𝔑 : Set (DualNumber ℤ)} (hns : IsNumberSystem q 𝔑) (hq : q.fst ≠ 0)
    (hr : rieszNorm ((castDualNumberIntRingHom q)⁻¹) < 1) (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → DualNumber ℤ) (μ : ℕ → DualNumber ℤ),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      HasSum (fun i : ℕ ↦
        castDualNumberIntRingHom (μ i) *
          Ring.inverse ((castDualNumberIntRingHom q) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1),
          castDualNumberIntRingHom (η j) * (castDualNumberIntRingHom q) ^ (j : ℕ)) := by
  have hnsG : IsNumberSystem (dualNumberIntEquivGaussian q)
      (dualNumberIntEquivGaussian '' 𝔑) :=
    (IsNumberSystem.map_ringEquiv dualNumberIntEquivGaussian).mpr hns
  have hfst : ((dualNumberIntEquivGaussian q : DualNumber ℝ)).fst ≠ 0 := by
    rw [coe_dualNumberIntEquivGaussian_apply, fst_castDualNumberIntRingHom]
    exact Int.cast_ne_zero.mpr hq
  obtain ⟨k, ηG, μG, hηG, hμG, hsum⟩ :=
    exists_hasSum_radix_gaussianSubring hnsG hfst
      (by rwa [coe_dualNumberIntEquivGaussian_apply]) z
  refine ⟨k, fun j ↦ dualNumberIntEquivGaussian.symm (ηG j),
    fun i ↦ dualNumberIntEquivGaussian.symm (μG i), ?_, ?_, ?_⟩
  · intro j
    obtain ⟨r, hr_mem, heq⟩ := hηG j
    simpa only [← heq, dualNumberIntEquivGaussian.symm_apply_apply] using hr_mem
  · intro i
    obtain ⟨r, hr_mem, heq⟩ := hμG i
    simpa only [← heq, dualNumberIntEquivGaussian.symm_apply_apply] using hr_mem
  · simpa only [← coe_dualNumberIntEquivGaussian_apply,
      dualNumberIntEquivGaussian.apply_symm_apply] using hsum

/-- For any number system `(q, 𝔑)` in `DualNumber ℤ` with `q.fst ≠ 0` and
`rieszNorm ((castDualNumberIntRingHom q)⁻¹) < 1`, every real dual number `z : DualNumber ℝ`
admits a radix expansion `z = ∑ j, η_j q^j + ∑' i, μ_i (q^(i+1))⁻¹` with digits in `𝔑`. -/
theorem exists_radix_dualNumberInt {q : DualNumber ℤ}
    {𝔑 : Set (DualNumber ℤ)} (hns : IsNumberSystem q 𝔑) (hq : q.fst ≠ 0)
    (hr : rieszNorm ((castDualNumberIntRingHom q)⁻¹) < 1) (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → DualNumber ℤ) (μ : ℕ → DualNumber ℤ),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      Summable (fun i : ℕ ↦
        castDualNumberIntRingHom (μ i) * ((castDualNumberIntRingHom q) ^ (i + 1))⁻¹) ∧
      z = (∑ j : Fin (k + 1),
          castDualNumberIntRingHom (η j) * (castDualNumberIntRingHom q) ^ (j : ℕ)) +
        ∑' i : ℕ, castDualNumberIntRingHom (μ i) *
          ((castDualNumberIntRingHom q) ^ (i + 1))⁻¹ := by
  obtain ⟨k, η, μ, hη, hμ, hsum⟩ := exists_hasSum_radix_dualNumberInt hns hq hr z
  have htsum := hsum.tsum_eq
  simp only [ringInverse_eq_inv] at htsum
  refine ⟨k, η, μ, hη, hμ, ?_, ?_⟩
  · simpa only [ringInverse_eq_inv] using hsum.summable
  · rw [htsum]
    ring

/-! ### 4. Unconditional Section 5 Theorems for Canonical Dual Number Systems -/

private lemma fst_ne_zero_and_rieszNorm_inv_lt_one_canonical {q : DualNumber ℤ}
    (hns : IsNumberSystem q (canonicalDigitSet q)) :
    q.fst ≠ 0 ∧ rieszNorm ((castDualNumberIntRingHom q)⁻¹) < 1 := by
  obtain ⟨a, ha, rfl | rfl⟩ := (isNumberSystem_canonicalDigitSet_iff q).mp hns
  · refine ⟨by simp only [fst_add, fst_intCast, fst_eps, add_zero, Int.cast_id]; omega, ?_⟩
    rw [map_add, castDualNumberIntRingHom_intCast, castDualNumberIntRingHom_eps]
    exact rieszNorm_inv_add_eps_lt_one ha
  · refine ⟨by simp only [fst_sub, fst_intCast, fst_eps, sub_zero, Int.cast_id]; omega, ?_⟩
    rw [map_sub, castDualNumberIntRingHom_intCast, castDualNumberIntRingHom_eps]
    exact rieszNorm_inv_sub_eps_lt_one ha

private lemma fst_ne_zero_and_rieszNorm_inv_lt_one_gaussianSubring {q : dualGaussianSubring}
    (hns : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) :
    (q : DualNumber ℝ).fst ≠ 0 ∧ rieszNorm ((q : DualNumber ℝ)⁻¹) < 1 := by
  obtain ⟨a, ha, hpos | hneg⟩ := (isNumberSystem_gaussianSubringCanonicalDigitSet_iff q).mp hns
  · rw [hpos]
    refine ⟨?_, rieszNorm_inv_add_eps_lt_one ha⟩
    simp only [fst_add, fst_intCast, fst_eps, add_zero, Int.cast_ne_zero]
    omega
  · rw [hneg]
    refine ⟨?_, rieszNorm_inv_sub_eps_lt_one ha⟩
    simp only [fst_sub, fst_intCast, fst_eps, sub_zero, Int.cast_ne_zero]
    omega

/-- For any canonical number system `(q, canonicalDigitSet q)` in `DualNumber ℤ`, the fundamental
domain in `DualNumber ℝ` (equipped with its standard product topology) is compact. -/
theorem isCompact_fundamentalDomain_canonicalDigitSet {q : DualNumber ℤ}
    (hns : IsNumberSystem q (canonicalDigitSet q)) :
    IsCompact (fundamentalDomain (castDualNumberIntRingHom q)
      (castDualNumberIntRingHom '' canonicalDigitSet q)) :=
  let ⟨hq, hr⟩ := fst_ne_zero_and_rieszNorm_inv_lt_one_canonical hns
  isCompact_fundamentalDomain_dualNumberInt hns hq hr

/-- For any canonical number system `(q, gaussianSubringCanonicalDigitSet q)` in
`dualGaussianSubring`, the fundamental domain in `DualNumber ℝ` is compact. -/
theorem isCompact_fundamentalDomain_gaussianSubringCanonicalDigitSet
    {q : dualGaussianSubring}
    (hns : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) :
    IsCompact (fundamentalDomain (q : DualNumber ℝ)
      (Subtype.val '' gaussianSubringCanonicalDigitSet q)) :=
  let ⟨hq, hr⟩ := fst_ne_zero_and_rieszNorm_inv_lt_one_gaussianSubring hns
  isCompact_fundamentalDomain_gaussianSubring hns hq hr

/-- For any canonical number system `(q, canonicalDigitSet q)` in `DualNumber ℤ`, every real dual
number `z : DualNumber ℝ` admits a radix representation in `HasSum` form. -/
theorem exists_hasSum_radix_canonicalDigitSet {q : DualNumber ℤ}
    (hns : IsNumberSystem q (canonicalDigitSet q)) (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → DualNumber ℤ) (μ : ℕ → DualNumber ℤ),
      (∀ j, η j ∈ canonicalDigitSet q) ∧ (∀ i, μ i ∈ canonicalDigitSet q) ∧
      HasSum (fun i : ℕ ↦
        castDualNumberIntRingHom (μ i) *
          Ring.inverse ((castDualNumberIntRingHom q) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1),
          castDualNumberIntRingHom (η j) * (castDualNumberIntRingHom q) ^ (j : ℕ)) :=
  let ⟨hq, hr⟩ := fst_ne_zero_and_rieszNorm_inv_lt_one_canonical hns
  exists_hasSum_radix_dualNumberInt hns hq hr z

/-- For any canonical number system `(q, canonicalDigitSet q)` in `DualNumber ℤ`, every real dual
number `z : DualNumber ℝ` admits a radix expansion with `Ring.inverse`. -/
theorem exists_radix_ringInverse_canonicalDigitSet {q : DualNumber ℤ}
    (hns : IsNumberSystem q (canonicalDigitSet q)) (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → DualNumber ℤ) (μ : ℕ → DualNumber ℤ),
      (∀ j, η j ∈ canonicalDigitSet q) ∧ (∀ i, μ i ∈ canonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        castDualNumberIntRingHom (μ i) *
          Ring.inverse ((castDualNumberIntRingHom q) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1),
          castDualNumberIntRingHom (η j) * (castDualNumberIntRingHom q) ^ (j : ℕ)) +
        ∑' i : ℕ, castDualNumberIntRingHom (μ i) *
          Ring.inverse ((castDualNumberIntRingHom q) ^ (i + 1)) := by
  obtain ⟨k, η, μ, hη, hμ, hsum⟩ := exists_hasSum_radix_canonicalDigitSet hns z
  exact ⟨k, η, μ, hη, hμ, hsum.summable, by rw [hsum.tsum_eq]; ring⟩

/-- For any canonical number system `(q, canonicalDigitSet q)` in `DualNumber ℤ`, every real dual
number `z : DualNumber ℝ` admits a radix expansion
`z = ∑ j, η_j q^j + ∑' i, μ_i (q^(i+1))⁻¹` with digits `η_j, μ_i ∈ canonicalDigitSet q`. -/
theorem exists_radix_canonicalDigitSet {q : DualNumber ℤ}
    (hns : IsNumberSystem q (canonicalDigitSet q)) (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → DualNumber ℤ) (μ : ℕ → DualNumber ℤ),
      (∀ j, η j ∈ canonicalDigitSet q) ∧ (∀ i, μ i ∈ canonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        castDualNumberIntRingHom (μ i) * ((castDualNumberIntRingHom q) ^ (i + 1))⁻¹) ∧
      z = (∑ j : Fin (k + 1),
          castDualNumberIntRingHom (η j) * (castDualNumberIntRingHom q) ^ (j : ℕ)) +
        ∑' i : ℕ, castDualNumberIntRingHom (μ i) *
          ((castDualNumberIntRingHom q) ^ (i + 1))⁻¹ :=
  let ⟨hq, hr⟩ := fst_ne_zero_and_rieszNorm_inv_lt_one_canonical hns
  exists_radix_dualNumberInt hns hq hr z

/-- For any canonical number system `(q, gaussianSubringCanonicalDigitSet q)` in
`dualGaussianSubring`, every `z : DualNumber ℝ` admits a radix representation in `HasSum` form. -/
theorem exists_hasSum_radix_gaussianSubringCanonicalDigitSet {q : dualGaussianSubring}
    (hns : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → dualGaussianSubring) (μ : ℕ → dualGaussianSubring),
      (∀ j, η j ∈ gaussianSubringCanonicalDigitSet q) ∧
      (∀ i, μ i ∈ gaussianSubringCanonicalDigitSet q) ∧
      HasSum (fun i : ℕ ↦
        (μ i : DualNumber ℝ) * Ring.inverse ((q : DualNumber ℝ) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1), (η j : DualNumber ℝ) * (q : DualNumber ℝ) ^ (j : ℕ)) :=
  let ⟨hq, hr⟩ := fst_ne_zero_and_rieszNorm_inv_lt_one_gaussianSubring hns
  exists_hasSum_radix_gaussianSubring hns hq hr z

/-- For any canonical number system `(q, gaussianSubringCanonicalDigitSet q)` in
`dualGaussianSubring`, every `z : DualNumber ℝ` admits a radix expansion with `Ring.inverse`. -/
theorem exists_radix_ringInverse_gaussianSubringCanonicalDigitSet {q : dualGaussianSubring}
    (hns : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → dualGaussianSubring) (μ : ℕ → dualGaussianSubring),
      (∀ j, η j ∈ gaussianSubringCanonicalDigitSet q) ∧
      (∀ i, μ i ∈ gaussianSubringCanonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        (μ i : DualNumber ℝ) * Ring.inverse ((q : DualNumber ℝ) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1), (η j : DualNumber ℝ) * (q : DualNumber ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : DualNumber ℝ) * Ring.inverse ((q : DualNumber ℝ) ^ (i + 1)) := by
  obtain ⟨k, η, μ, hη, hμ, hsum⟩ := exists_hasSum_radix_gaussianSubringCanonicalDigitSet hns z
  exact ⟨k, η, μ, hη, hμ, hsum.summable, by rw [hsum.tsum_eq]; ring⟩

/-- For any canonical number system `(q, gaussianSubringCanonicalDigitSet q)` in
`dualGaussianSubring`, every `z : DualNumber ℝ` admits a radix expansion
`z = ∑ j, η_j q^j + ∑' i, μ_i (q^(i+1))⁻¹`. -/
theorem exists_radix_gaussianSubringCanonicalDigitSet {q : dualGaussianSubring}
    (hns : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) (z : DualNumber ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → dualGaussianSubring) (μ : ℕ → dualGaussianSubring),
      (∀ j, η j ∈ gaussianSubringCanonicalDigitSet q) ∧
      (∀ i, μ i ∈ gaussianSubringCanonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦ (μ i : DualNumber ℝ) * ((q : DualNumber ℝ) ^ (i + 1))⁻¹) ∧
      z = (∑ j : Fin (k + 1), (η j : DualNumber ℝ) * (q : DualNumber ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : DualNumber ℝ) * ((q : DualNumber ℝ) ^ (i + 1))⁻¹ :=
  let ⟨hq, hr⟩ := fst_ne_zero_and_rieszNorm_inv_lt_one_gaussianSubring hns
  exists_radix_gaussianSubring hns hq hr z

/-! ### 5. Concrete End-to-End Dual Radix Benchmark -/

/-- Concrete end-to-end canonical radix benchmark at base `q = -2 + ε` in `DualNumber ℤ` with
digit set `{0, 1, 2, 3}`. -/
theorem exists_radix_neg_two_add_eps (z : DualNumber ℝ) :
    let q : DualNumber ℤ := (-2 : DualNumber ℤ) + DualNumber.eps
    ∃ (k : ℕ) (η : Fin (k + 1) → DualNumber ℤ) (μ : ℕ → DualNumber ℤ),
      (∀ j, η j ∈ canonicalDigitSet q) ∧ (∀ i, μ i ∈ canonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        castDualNumberIntRingHom (μ i) * ((castDualNumberIntRingHom q) ^ (i + 1))⁻¹) ∧
      z = (∑ j : Fin (k + 1),
          castDualNumberIntRingHom (η j) * (castDualNumberIntRingHom q) ^ (j : ℕ)) +
        ∑' i : ℕ, castDualNumberIntRingHom (μ i) *
          ((castDualNumberIntRingHom q) ^ (i + 1))⁻¹ :=
  exists_radix_canonicalDigitSet isNumberSystem_canonicalDigitSet_neg_two_add_eps z

end Papers.arxiv_2207_00355.Dual
