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

public import Papers.arxiv_2207_00355.DualOrder
public import Papers.arxiv_2207_00355.HyperbolicCanonicalSystem
public import Papers.arxiv_2207_00355.RadixEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Positive Cone Bridge, Fundamental Domains, and Radix Representations

This module formalizes the hyperbolic positive-cone bridge from Subsection 2.1
and Section 5 (*Radix representations*, Proposition 5.1  and Theorem 5.1
) of Sayed Kossentini, *Radix form in Hyperbolic and Dual numbers*
(`arXiv:2207.00355v1`) for the hyperbolic numbers $\mathbb{D} = \mathrm{SplitComplex}\,\mathbb{R}$
over the hyperbolic integers $\mathcal{Z}_h$ (`hyperbolicInts`) and hyperbolic Gaussian integers
$\mathcal{G}_{\mathbb{D}}$ (`SplitComplex ℤ` and `hyperbolicGaussianSubring`), proved under
standard Lean axioms.

Using the Banach-lattice norm `hyperbolicNorm` and the homeomorphic Banach lattice $f$-algebra
`RieszSplitComplex`, we prove:

1. **Positive-cone bridge**: `nonneg_iff_mem_planarCone` identifying `0 ≤ (z : SplitComplex ℝ)`
   with `(z.re, z.im) ∈ Dual.planarCone (-1 : ℝ) (1 : ℝ)`.
2. **Finite quotients and finiteness of complete residue systems**: finiteness of complete residue
   systems in `hyperbolicInts`, `SplitComplex ℤ` (via finiteness of
   `SplitComplex ℤ ⧸ Ideal.span {q}`), and `hyperbolicGaussianSubring`.
3. **General Section 5 theorems**: for any number system `(q, 𝔑)` in `hyperbolicInts`,
   `hyperbolicGaussianSubring`, or `SplitComplex ℤ` with `q ≤ -2`, the fundamental domain in
   `SplitComplex ℝ` (equipped with its canonical Euclidean topology) is compact, and every
   `z : SplitComplex ℝ` admits a radix expansion
   `z = ∑ j, η_j q^j + ∑' i, μ_i q^{-(i+1)}` with digits in `𝔑`.
4. **Unconditional Section 5 theorems**: specialization to all order-interval and canonical number
   systems `(q, hyperbolicDigitSet q)`, `(q, canonicalDigitSet q)`,
   `(q, gaussCanonicalDigitSet q)`, and `(q, gaussianSubringCanonicalDigitSet q)`.
5. **Concrete end-to-end hyperbolic radix benchmarks**: `exists_radix_neg_two`,
   `exists_radix_neg_two_e₁_sub_three_e₂`, and `exists_radix_neg_three_add_omega`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2207_00355.Hyperbolic`:

- `nonneg_iff_mem_planarCone`
- `finite_of_isCompleteResidueSystem_hyperbolicInts`, `finite_quotient_span_singleton_int`,
  `finite_of_isCompleteResidueSystem_splitComplexInt`,
  `finite_of_isCompleteResidueSystem_gaussianSubring`
- `isCompact_fundamentalDomain_hyperbolicInts`, `exists_hasSum_radix_hyperbolicInts`,
  `exists_radix_hyperbolicInts`
- `isCompact_fundamentalDomain_gaussianSubring`, `exists_hasSum_radix_gaussianSubring`,
  `exists_radix_gaussianSubring`
- `isCompact_fundamentalDomain_splitComplexInt`, `exists_hasSum_radix_splitComplexInt`,
  `exists_radix_splitComplexInt`
- `isCompact_fundamentalDomain_hyperbolicDigitSet`, `exists_radix_hyperbolicDigitSet`,
  `isCompact_fundamentalDomain_canonicalDigitSet`, `exists_radix_canonicalDigitSet`,
  `isCompact_fundamentalDomain_gaussCanonicalDigitSet`, `exists_radix_gaussCanonicalDigitSet`,
  `isCompact_fundamentalDomain_gaussianSubringCanonicalDigitSet`,
  `exists_radix_gaussianSubringCanonicalDigitSet`
- `exists_radix_neg_two`, `exists_radix_neg_two_e₁_sub_three_e₂`,
  `exists_radix_neg_three_add_omega`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.00355v1`), Subsection 2.1
(line 124) and Section 5 (lines 370–429):
-  bridge $\mathbb{D}^+ = \{x + \mathbf{j}y : (x, y) \in P_{-1}^1\}$ (line 124):
  `nonneg_iff_mem_planarCone`.
-  (Proposition 5.1, lines 376–399): `isCompact_fundamentalDomain_hyperbolicInts`,
  `isCompact_fundamentalDomain_gaussianSubring`, `isCompact_fundamentalDomain_splitComplexInt`,
  `isCompact_fundamentalDomain_hyperbolicDigitSet`, `isCompact_fundamentalDomain_canonicalDigitSet`,
  `isCompact_fundamentalDomain_gaussCanonicalDigitSet`,
  `isCompact_fundamentalDomain_gaussianSubringCanonicalDigitSet`.
-  (Theorem 5.1, eq. 5.2, lines 400–429): `exists_hasSum_radix_hyperbolicInts`,
  `exists_radix_hyperbolicInts`, `exists_hasSum_radix_gaussianSubring`,
  `exists_radix_gaussianSubring`, `exists_hasSum_radix_splitComplexInt`,
  `exists_radix_splitComplexInt`, `exists_radix_hyperbolicDigitSet`,
  `exists_radix_canonicalDigitSet`, `exists_radix_gaussCanonicalDigitSet`,
  `exists_radix_gaussianSubringCanonicalDigitSet`, `exists_radix_neg_two`,
  `exists_radix_neg_two_e₁_sub_three_e₂`, `exists_radix_neg_three_add_omega`.

## Formalization Notes

None. Whenever `(q, 𝔑)` is a hyperbolic order-interval or canonical number system (under the sharp
characterizations of Theorems 3.1, 3.2, and 3.3), the condition `q ≤ -2` holds automatically, so
the Section 5 compactness and radix representation theorems apply unconditionally.
-/

public section

namespace Papers.arxiv_2207_00355.Hyperbolic

open SplitComplex
open scoped QuadraticAlgebra Papers.arxiv_2207_00355.Hyperbolic

/-! ### 1. Hyperbolic Positive Cone Bridge to Wickstead's Planar Cone -/

/-- A hyperbolic number `z : SplitComplex ℝ` lies in the positive cone `0 ≤ z` if and only if its
coordinate pair `(z.re, z.im)` belongs to `Dual.planarCone (-1 : ℝ) (1 : ℝ)`. -/
theorem nonneg_iff_mem_planarCone (z : SplitComplex ℝ) :
    0 ≤ z ↔ (z.re, z.im) ∈ Dual.planarCone (-1 : ℝ) (1 : ℝ) := by
  rw [nonneg_iff_re_and_im, Dual.mem_planarCone_coe_coe]
  simp [one_mul]

/-! ### 2. Finite Quotients and Finiteness of Complete Residue Systems -/

/-- Every complete residue system modulo `q` in `hyperbolicInts` with `intNorm q ≠ 0` is finite. -/
theorem finite_of_isCompleteResidueSystem_hyperbolicInts {q : hyperbolicInts}
    {𝔑 : Set hyperbolicInts} (hCRS : IsCompleteResidueSystem q 𝔑) (hq : intNorm q ≠ 0) :
    𝔑.Finite :=
  finite_of_isCompleteResidueSystem_of_finite_quotient hCRS (finite_quotient_span_singleton hq)

private lemma intNorm_ne_zero_of_le_neg_two {q : hyperbolicInts} (hq : q ≤ -2) :
    intNorm q ≠ 0 := by
  have hu : IsUnit (q : SplitComplex ℝ) :=
    isUnit_of_le_neg_two ((le_hyperbolicInts_iff_coe q (-2)).mp hq)
  have hnorm_real : QuadraticAlgebra.norm (q : SplitComplex ℝ) ≠ 0 :=
    (isUnit_real_iff_norm_ne_zero _).mp hu
  rw [← cast_intNorm] at hnorm_real
  exact Int.cast_ne_zero.mp hnorm_real

/-- For any `q : SplitComplex ℤ` with `QuadraticAlgebra.norm q ≠ 0`, the quotient ring
`SplitComplex ℤ ⧸ Ideal.span {q}` is finite. -/
theorem finite_quotient_span_singleton_int {q : SplitComplex ℤ}
    (hq : QuadraticAlgebra.norm q ≠ 0) :
    Finite (SplitComplex ℤ ⧸ Ideal.span {q}) := by
  let n : ℤ := QuadraticAlgebra.norm q
  let N : ℕ := n.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hq
  have hN_int_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN_pos
  have hq_star : q * star q = (n : SplitComplex ℤ) := by
    have hn_val : n = q.re ^ 2 - q.im ^ 2 := norm_eq_re_sq_sub_im_sq q
    ext <;> simp [hn_val, sq] <;> ring
  have hdvd_N : q ∣ (N : SplitComplex ℤ) := by
    rcases Int.natAbs_eq n with hn_eq | hn_neg
    · refine ⟨star q, ?_⟩
      rw [hq_star, hn_eq, Int.cast_natCast]
    · refine ⟨-star q, ?_⟩
      rw [mul_neg, hq_star, hn_neg, Int.cast_neg, Int.cast_natCast, neg_neg]
  let g : Fin N × Fin N → SplitComplex ℤ ⧸ Ideal.span {q} :=
    fun p ↦ Ideal.Quotient.mk (Ideal.span {q}) ⟨(p.1 : ℤ), (p.2 : ℤ)⟩
  refine Finite.of_surjective g fun x ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  let r₁ : ℤ := z.re % (N : ℤ)
  let r₂ : ℤ := z.im % (N : ℤ)
  have hr₁_0 : 0 ≤ r₁ := Int.emod_nonneg z.re hN_int_pos.ne'
  have hr₂_0 : 0 ≤ r₂ := Int.emod_nonneg z.im hN_int_pos.ne'
  have hr₁_lt : r₁.toNat < N := by
    have hlt : (r₁.toNat : ℤ) < (N : ℤ) := by
      rw [Int.toNat_of_nonneg hr₁_0]
      exact Int.emod_lt_of_pos z.re hN_int_pos
    exact Int.ofNat_lt.mp hlt
  have hr₂_lt : r₂.toNat < N := by
    have hlt : (r₂.toNat : ℤ) < (N : ℤ) := by
      rw [Int.toNat_of_nonneg hr₂_0]
      exact Int.emod_lt_of_pos z.im hN_int_pos
    exact Int.ofNat_lt.mp hlt
  refine ⟨(⟨r₁.toNat, hr₁_lt⟩, ⟨r₂.toNat, hr₂_lt⟩), ?_⟩
  dsimp only [g]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hsub : (⟨(r₁.toNat : ℤ), (r₂.toNat : ℤ)⟩ : SplitComplex ℤ) - z =
      (N : SplitComplex ℤ) * ⟨-(z.re / (N : ℤ)), -(z.im / (N : ℤ))⟩ := by
    have h1 : (r₁.toNat : ℤ) = r₁ := Int.toNat_of_nonneg hr₁_0
    have h2 : (r₂.toNat : ℤ) = r₂ := Int.toNat_of_nonneg hr₂_0
    ext
    · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, h1]
      linarith [Int.mul_ediv_add_emod z.re (N : ℤ)]
    · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, zero_mul, add_zero, h2]
      linarith [Int.mul_ediv_add_emod z.im (N : ℤ)]
  rw [hsub]
  exact dvd_mul_of_dvd_left hdvd_N _

/-- Every complete residue system modulo `q` in `SplitComplex ℤ` with `QuadraticAlgebra.norm q ≠ 0`
is finite. -/
theorem finite_of_isCompleteResidueSystem_splitComplexInt {q : SplitComplex ℤ}
    {𝔑 : Set (SplitComplex ℤ)} (hCRS : IsCompleteResidueSystem q 𝔑)
    (hq : QuadraticAlgebra.norm q ≠ 0) :
    𝔑.Finite :=
  finite_of_isCompleteResidueSystem_of_finite_quotient hCRS
    (finite_quotient_span_singleton_int hq)

/-- Every complete residue system modulo `q` in `hyperbolicGaussianSubring` with
`QuadraticAlgebra.norm (q : SplitComplex ℝ) ≠ 0` is finite. -/
theorem finite_of_isCompleteResidueSystem_gaussianSubring {q : hyperbolicGaussianSubring}
    {𝔑 : Set hyperbolicGaussianSubring} (hCRS : IsCompleteResidueSystem q 𝔑)
    (hq : QuadraticAlgebra.norm (q : SplitComplex ℝ) ≠ 0) :
    𝔑.Finite := by
  let q₀ : SplitComplex ℤ := splitComplexIntEquivGaussian.symm q
  have hq₀_eq : castSplitComplexIntRingHom q₀ = (q : SplitComplex ℝ) := by
    simpa only [coe_splitComplexIntEquivGaussian] using
      congrArg Subtype.val (splitComplexIntEquivGaussian.apply_symm_apply q)
  have hnorm₀ : QuadraticAlgebra.norm q₀ ≠ 0 := by
    rw [← hq₀_eq, norm_castSplitComplexIntRingHom] at hq
    exact Int.cast_ne_zero.mp hq
  have hCRS₀ : IsCompleteResidueSystem q₀ (splitComplexIntEquivGaussian.symm '' 𝔑) :=
    (IsCompleteResidueSystem.map_ringEquiv splitComplexIntEquivGaussian.symm).mpr hCRS
  have hfin₀ : (splitComplexIntEquivGaussian.symm '' 𝔑).Finite :=
    finite_of_isCompleteResidueSystem_splitComplexInt hCRS₀ hnorm₀
  have himg : splitComplexIntEquivGaussian '' (splitComplexIntEquivGaussian.symm '' 𝔑) = 𝔑 := by
    rw [Set.image_image,
      show (fun x ↦ splitComplexIntEquivGaussian (splitComplexIntEquivGaussian.symm x)) = id from
        funext splitComplexIntEquivGaussian.apply_symm_apply,
      Set.image_id]
  rw [← himg]
  exact hfin₀.image splitComplexIntEquivGaussian

/-! ### 3. Topological Transport Helpers for `RieszSplitComplex` -/

private lemma continuous_rieszRingEquiv :
    Continuous
      (RieszSplitComplex.ofSplitComplex.toRingEquiv : SplitComplex ℝ → RieszSplitComplex) := by
  have heq :
      (RieszSplitComplex.ofSplitComplex.toRingEquiv : SplitComplex ℝ → RieszSplitComplex) =
        RieszSplitComplex.ofSplitComplexHomeomorph :=
    funext fun z ↦ (RieszSplitComplex.ofSplitComplexHomeomorph_apply z).symm
  rw [heq]
  exact RieszSplitComplex.ofSplitComplexHomeomorph.continuous

private lemma continuous_rieszRingEquiv_symm :
    Continuous
      (RieszSplitComplex.ofSplitComplex.toRingEquiv.symm :
        RieszSplitComplex → SplitComplex ℝ) := by
  have heq :
      (RieszSplitComplex.ofSplitComplex.toRingEquiv.symm :
        RieszSplitComplex → SplitComplex ℝ) =
        RieszSplitComplex.ofSplitComplexHomeomorph.symm :=
    funext fun u ↦ (RieszSplitComplex.ofSplitComplexHomeomorph_symm_apply u).symm
  rw [heq]
  exact RieszSplitComplex.ofSplitComplexHomeomorph.symm.continuous

private lemma map_ringInverse_of_isUnit {H₁ H₂ F : Type*} [CommRing H₁] [CommRing H₂]
    [FunLike F H₁ H₂] [RingHomClass F H₁ H₂] (f : F) {u : H₁} (hu : IsUnit u) :
    f (Ring.inverse u) = Ring.inverse (f u) := by
  obtain ⟨v, rfl⟩ := hu
  let w : H₂ˣ := Units.map (RingHomClass.toRingHom f).toMonoidHom v
  have hw : (w : H₂) = f v := rfl
  have hwi : (↑w⁻¹ : H₂) = f (↑v⁻¹) := rfl
  rw [Ring.inverse_unit, ← hwi, ← hw, Ring.inverse_unit]

private lemma norm_ringInverse_ofSplitComplex_lt_one {w : SplitComplex ℝ} (hw : IsUnit w)
    (hr : hyperbolicNorm (Ring.inverse w) < 1) :
    ‖Ring.inverse (RieszSplitComplex.ofSplitComplex.toRingEquiv w)‖ < 1 := by
  let e : SplitComplex ℝ ≃+* RieszSplitComplex := RieszSplitComplex.ofSplitComplex.toRingEquiv
  rw [← map_ringInverse_of_isUnit e hw]
  change ‖RieszSplitComplex.ofSplitComplex (Ring.inverse w)‖ < 1
  rwa [RieszSplitComplex.norm_ofSplitComplex]

private lemma isCompact_fundamentalDomain_splitComplex
    {q : SplitComplex ℝ} {𝔑 : Set (SplitComplex ℝ)} (hq : q ≤ -2) (hfin : 𝔑.Finite) :
    IsCompact (fundamentalDomain q 𝔑) := by
  let e : SplitComplex ℝ ≃+* RieszSplitComplex := RieszSplitComplex.ofSplitComplex.toRingEquiv
  have hu : IsUnit q := isUnit_of_le_neg_two hq
  have hr : hyperbolicNorm (Ring.inverse q) < 1 :=
    hyperbolicNorm_ringInverse_lt_one_of_le_neg_two hq
  have huR : IsUnit (e q) := hu.map e
  have hrR : ‖Ring.inverse (e q)‖ < 1 := norm_ringInverse_ofSplitComplex_lt_one hu hr
  have hfinR : (e '' 𝔑).Finite := hfin.image e
  have hcompR : IsCompact (fundamentalDomain (e q) (e '' 𝔑)) :=
    isCompact_fundamentalDomain huR hrR hfinR
  rw [← image_fundamentalDomain_ringEquiv e continuous_rieszRingEquiv
    continuous_rieszRingEquiv_symm] at hcompR
  have himg : e.symm '' (e '' fundamentalDomain q 𝔑) = fundamentalDomain q 𝔑 := by
    rw [Set.image_image, show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply,
      Set.image_id]
  rw [← himg]
  exact hcompR.image continuous_rieszRingEquiv_symm

private lemma exists_hasSum_radix_splitComplex
    {Z : Subring (SplitComplex ℝ)} (hclosed : IsClosed (Z : Set (SplitComplex ℝ)))
    (happrox : ∃ B : ℝ, ∀ w : SplitComplex ℝ, ∃ υ ∈ Z, hyperbolicNorm (w - υ) ≤ B)
    {q : Z} {𝔑 : Set Z} (hns : IsNumberSystem q 𝔑) (hfin : 𝔑.Finite)
    (hq : (q : SplitComplex ℝ) ≤ -2) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → Z) (μ : ℕ → Z),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      HasSum (fun i : ℕ ↦ (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) := by
  let e : SplitComplex ℝ ≃+* RieszSplitComplex := RieszSplitComplex.ofSplitComplex.toRingEquiv
  let ZR : Subring RieszSplitComplex := Z.map e.toRingHom
  have hclosedZR : IsClosed (ZR : Set RieszSplitComplex) := by
    have hset : (ZR : Set RieszSplitComplex) =
        RieszSplitComplex.ofSplitComplexHomeomorph '' (Z : Set (SplitComplex ℝ)) := by
      ext u
      simp only [ZR, RingEquiv.toRingHom_eq_coe, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦
          ⟨x, hx, (RieszSplitComplex.ofSplitComplexHomeomorph_apply x).trans hxu⟩,
        fun ⟨x, hx, hxu⟩ ↦
          ⟨x, hx, (RieszSplitComplex.ofSplitComplexHomeomorph_apply x).symm.trans hxu⟩⟩
    rw [hset]
    exact RieszSplitComplex.ofSplitComplexHomeomorph.isClosed_image.mpr hclosed
  have happroxZR : ∃ B : ℝ, ∀ w : RieszSplitComplex, ∃ υ ∈ ZR, ‖w - υ‖ ≤ B := by
    obtain ⟨B, hB⟩ := happrox
    refine ⟨B, fun w ↦ ?_⟩
    obtain ⟨υ₀, hυ₀, hnorm⟩ := hB (e.symm w)
    refine ⟨e υ₀, ⟨υ₀, hυ₀, rfl⟩, ?_⟩
    have hdiff : w - e υ₀ = RieszSplitComplex.ofSplitComplex (e.symm w - υ₀) := by
      change w - e υ₀ = e (e.symm w - υ₀)
      rw [map_sub, e.apply_symm_apply]
    rw [hdiff, RieszSplitComplex.norm_ofSplitComplex]
    exact hnorm
  let eZ : Z ≃+* ZR := Subring.equivMapOfInjective Z e.toRingHom e.injective
  have heZ_coe : ∀ x : Z, (eZ x : RieszSplitComplex) = e (x : SplitComplex ℝ) := fun _ ↦ rfl
  have hnsZR : IsNumberSystem (eZ q) (eZ '' 𝔑) := (IsNumberSystem.map_ringEquiv eZ).mpr hns
  have hfinZR : (eZ '' 𝔑).Finite := hfin.image eZ
  have hu : IsUnit (q : SplitComplex ℝ) := isUnit_of_le_neg_two hq
  have hr : hyperbolicNorm (Ring.inverse (q : SplitComplex ℝ)) < 1 :=
    hyperbolicNorm_ringInverse_lt_one_of_le_neg_two hq
  have huZR : IsUnit ((eZ q : ZR) : RieszSplitComplex) := by
    rw [heZ_coe]
    exact hu.map e
  have hrZR : ‖Ring.inverse ((eZ q : ZR) : RieszSplitComplex)‖ < 1 := by
    rw [heZ_coe]
    exact norm_ringInverse_ofSplitComplex_lt_one hu hr
  obtain ⟨k, ηR, μR, hηR, hμR, hsumR⟩ :=
    exists_hasSum_radix hclosedZR happroxZR hnsZR hfinZR huZR hrZR (e z)
  let η : Fin (k + 1) → Z := fun j ↦ eZ.symm (ηR j)
  let μ : ℕ → Z := fun i ↦ eZ.symm (μR i)
  have hη : ∀ j, η j ∈ 𝔑 := by
    intro j
    obtain ⟨r, hr_mem, heq⟩ := hηR j
    simpa only [η, ← heq, eZ.symm_apply_apply] using hr_mem
  have hμ : ∀ i, μ i ∈ 𝔑 := by
    intro i
    obtain ⟨r, hr_mem, heq⟩ := hμR i
    simpa only [μ, ← heq, eZ.symm_apply_apply] using hr_mem
  have hcast_symm : ∀ u : ZR, e (eZ.symm u : SplitComplex ℝ) = (u : RieszSplitComplex) :=
    fun u ↦ by rw [← heZ_coe, eZ.apply_symm_apply]
  refine ⟨k, η, μ, hη, hμ, ?_⟩
  have hmap := hsumR.map e.symm continuous_rieszRingEquiv_symm
  have htarget :
      e.symm (e z - ∑ j : Fin (k + 1), (ηR j : RieszSplitComplex) *
        ((eZ q : ZR) : RieszSplitComplex) ^ (j : ℕ)) =
        z - ∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ) := by
    rw [heZ_coe q]
    simp only [η, ← hcast_symm, map_sub, map_sum, map_mul, map_pow, e.symm_apply_apply]
  rw [htarget] at hmap
  refine hmap.congr_fun fun i ↦ ?_
  rw [heZ_coe q]
  simp only [Function.comp_apply, μ, ← hcast_symm, map_mul]
  rw [← map_pow e, map_ringInverse_of_isUnit e.symm ((hu.pow (i + 1)).map e),
    e.symm_apply_apply, e.symm_apply_apply]

/-! ### 4. General Section 5 Theorems for `hyperbolicInts`, `hyperbolicGaussianSubring`, and
`SplitComplex ℤ` -/

/-- For any number system `(q, 𝔑)` in `hyperbolicInts` with `q ≤ -2`, the fundamental domain in
`SplitComplex ℝ` is compact. -/
theorem isCompact_fundamentalDomain_hyperbolicInts {q : hyperbolicInts}
    {𝔑 : Set hyperbolicInts} (hns : IsNumberSystem q 𝔑) (hq : q ≤ -2) :
    IsCompact (fundamentalDomain (q : SplitComplex ℝ) (Subtype.val '' 𝔑)) :=
  isCompact_fundamentalDomain_splitComplex ((le_hyperbolicInts_iff_coe q (-2)).mp hq)
    ((finite_of_isCompleteResidueSystem_hyperbolicInts hns.isCompleteResidueSystem
      (intNorm_ne_zero_of_le_neg_two hq)).image Subtype.val)

private lemma exists_bounded_approx_hyperbolicInts :
    ∃ B : ℝ, ∀ w : SplitComplex ℝ, ∃ υ ∈ hyperbolicInts, hyperbolicNorm (w - υ) ≤ B :=
  ⟨1, fun w ↦
    let ⟨υ, hυ, _, _, hn⟩ := exists_mem_hyperbolicInts_and_sub_mem_Icc_and_norm_le_one w
    ⟨υ, hυ, hn⟩⟩

/-- For any number system `(q, 𝔑)` in `hyperbolicInts` with `q ≤ -2`, every hyperbolic number
`z : SplitComplex ℝ` admits a radix representation in `HasSum` form. -/
theorem exists_hasSum_radix_hyperbolicInts {q : hyperbolicInts}
    {𝔑 : Set hyperbolicInts} (hns : IsNumberSystem q 𝔑) (hq : q ≤ -2)
    (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicInts) (μ : ℕ → hyperbolicInts),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      HasSum (fun i : ℕ ↦
        (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) :=
  exists_hasSum_radix_splitComplex isClosed_hyperbolicInts exists_bounded_approx_hyperbolicInts hns
    (finite_of_isCompleteResidueSystem_hyperbolicInts hns.isCompleteResidueSystem
      (intNorm_ne_zero_of_le_neg_two hq))
    ((le_hyperbolicInts_iff_coe q (-2)).mp hq) z

/-- For any number system `(q, 𝔑)` in `hyperbolicInts` with `q ≤ -2`, every hyperbolic number
`z : SplitComplex ℝ` admits a radix expansion `z = ∑ j, η_j q^j + ∑' i, μ_i q^{-(i+1)}` with
digits `η_j, μ_i ∈ 𝔑`. -/
theorem exists_radix_hyperbolicInts {q : hyperbolicInts}
    {𝔑 : Set hyperbolicInts} (hns : IsNumberSystem q 𝔑) (hq : q ≤ -2)
    (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicInts) (μ : ℕ → hyperbolicInts),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      Summable (fun i : ℕ ↦
        (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)) := by
  obtain ⟨k, η, μ, hη, hμ, hsum⟩ := exists_hasSum_radix_hyperbolicInts hns hq z
  exact ⟨k, η, μ, hη, hμ, hsum.summable, by rw [hsum.tsum_eq]; ring⟩

/-- For any number system `(q, 𝔑)` in `hyperbolicGaussianSubring` with
`(q : SplitComplex ℝ) ≤ -2`, the fundamental domain in `SplitComplex ℝ` is compact. -/
theorem isCompact_fundamentalDomain_gaussianSubring {q : hyperbolicGaussianSubring}
    {𝔑 : Set hyperbolicGaussianSubring} (hns : IsNumberSystem q 𝔑)
    (hq : (q : SplitComplex ℝ) ≤ -2) :
    IsCompact (fundamentalDomain (q : SplitComplex ℝ) (Subtype.val '' 𝔑)) := by
  have hu : IsUnit (q : SplitComplex ℝ) := isUnit_of_le_neg_two hq
  have hfin : 𝔑.Finite :=
    finite_of_isCompleteResidueSystem_gaussianSubring hns.isCompleteResidueSystem
      ((isUnit_real_iff_norm_ne_zero _).mp hu)
  exact isCompact_fundamentalDomain_splitComplex hq (hfin.image Subtype.val)

/-- For any number system `(q, 𝔑)` in `hyperbolicGaussianSubring` with
`(q : SplitComplex ℝ) ≤ -2`, every `z : SplitComplex ℝ` admits a radix representation in `HasSum`
form. -/
theorem exists_hasSum_radix_gaussianSubring {q : hyperbolicGaussianSubring}
    {𝔑 : Set hyperbolicGaussianSubring} (hns : IsNumberSystem q 𝔑)
    (hq : (q : SplitComplex ℝ) ≤ -2) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicGaussianSubring)
        (μ : ℕ → hyperbolicGaussianSubring),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      HasSum (fun i : ℕ ↦
        (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) := by
  have hu : IsUnit (q : SplitComplex ℝ) := isUnit_of_le_neg_two hq
  have hfin : 𝔑.Finite :=
    finite_of_isCompleteResidueSystem_gaussianSubring hns.isCompleteResidueSystem
      ((isUnit_real_iff_norm_ne_zero _).mp hu)
  exact exists_hasSum_radix_splitComplex isClosed_hyperbolicGaussianSubring
    ⟨2, exists_mem_hyperbolicGaussianSubring_and_norm_sub_le⟩ hns hfin hq z

/-- For any number system `(q, 𝔑)` in `hyperbolicGaussianSubring` with
`(q : SplitComplex ℝ) ≤ -2`, every `z : SplitComplex ℝ` admits a radix expansion
`z = ∑ j, η_j q^j + ∑' i, μ_i q^{-(i+1)}` with digits `η_j, μ_i ∈ 𝔑`. -/
theorem exists_radix_gaussianSubring {q : hyperbolicGaussianSubring}
    {𝔑 : Set hyperbolicGaussianSubring} (hns : IsNumberSystem q 𝔑)
    (hq : (q : SplitComplex ℝ) ≤ -2) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicGaussianSubring)
        (μ : ℕ → hyperbolicGaussianSubring),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      Summable (fun i : ℕ ↦
        (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)) := by
  obtain ⟨k, η, μ, hη, hμ, hsum⟩ := exists_hasSum_radix_gaussianSubring hns hq z
  exact ⟨k, η, μ, hη, hμ, hsum.summable, by rw [hsum.tsum_eq]; ring⟩

private lemma image_val_splitComplexIntEquivGaussian (𝔑 : Set (SplitComplex ℤ)) :
    Subtype.val '' (splitComplexIntEquivGaussian '' 𝔑) = castSplitComplexIntRingHom '' 𝔑 := by
  rw [Set.image_image]
  simp only [coe_splitComplexIntEquivGaussian]

/-- For any number system `(q, 𝔑)` in `SplitComplex ℤ` with `castSplitComplexIntRingHom q ≤ -2`,
the fundamental domain in `SplitComplex ℝ` is compact. -/
theorem isCompact_fundamentalDomain_splitComplexInt {q : SplitComplex ℤ}
    {𝔑 : Set (SplitComplex ℤ)} (hns : IsNumberSystem q 𝔑)
    (hq : castSplitComplexIntRingHom q ≤ -2) :
    IsCompact (fundamentalDomain (castSplitComplexIntRingHom q)
      (castSplitComplexIntRingHom '' 𝔑)) := by
  have hnsG : IsNumberSystem (splitComplexIntEquivGaussian q)
      (splitComplexIntEquivGaussian '' 𝔑) :=
    (IsNumberSystem.map_ringEquiv splitComplexIntEquivGaussian).mpr hns
  rw [← coe_splitComplexIntEquivGaussian q, ← image_val_splitComplexIntEquivGaussian 𝔑]
  exact isCompact_fundamentalDomain_gaussianSubring hnsG
    (by rwa [coe_splitComplexIntEquivGaussian])

/-- For any number system `(q, 𝔑)` in `SplitComplex ℤ` with `castSplitComplexIntRingHom q ≤ -2`,
every `z : SplitComplex ℝ` admits a radix representation in `HasSum` form. -/
theorem exists_hasSum_radix_splitComplexInt {q : SplitComplex ℤ}
    {𝔑 : Set (SplitComplex ℤ)} (hns : IsNumberSystem q 𝔑)
    (hq : castSplitComplexIntRingHom q ≤ -2) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → SplitComplex ℤ) (μ : ℕ → SplitComplex ℤ),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      HasSum (fun i : ℕ ↦
        castSplitComplexIntRingHom (μ i) *
          Ring.inverse ((castSplitComplexIntRingHom q) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1),
          castSplitComplexIntRingHom (η j) * (castSplitComplexIntRingHom q) ^ (j : ℕ)) := by
  have hnsG : IsNumberSystem (splitComplexIntEquivGaussian q)
      (splitComplexIntEquivGaussian '' 𝔑) :=
    (IsNumberSystem.map_ringEquiv splitComplexIntEquivGaussian).mpr hns
  obtain ⟨k, ηG, μG, hηG, hμG, hsum⟩ :=
    exists_hasSum_radix_gaussianSubring hnsG (by rwa [coe_splitComplexIntEquivGaussian]) z
  refine ⟨k, fun j ↦ splitComplexIntEquivGaussian.symm (ηG j),
    fun i ↦ splitComplexIntEquivGaussian.symm (μG i),
    fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · obtain ⟨r, hr, heq⟩ := hηG j
    simpa only [← heq, splitComplexIntEquivGaussian.symm_apply_apply] using hr
  · obtain ⟨r, hr, heq⟩ := hμG i
    simpa only [← heq, splitComplexIntEquivGaussian.symm_apply_apply] using hr
  · have hcast : ∀ u : hyperbolicGaussianSubring,
        castSplitComplexIntRingHom (splitComplexIntEquivGaussian.symm u) =
          (u : SplitComplex ℝ) := fun u ↦ by
      simpa only [coe_splitComplexIntEquivGaussian] using
        congrArg Subtype.val (splitComplexIntEquivGaussian.apply_symm_apply u)
    simpa only [hcast, coe_splitComplexIntEquivGaussian] using hsum

/-- For any number system `(q, 𝔑)` in `SplitComplex ℤ` with `castSplitComplexIntRingHom q ≤ -2`,
every `z : SplitComplex ℝ` admits a radix expansion
`z = ∑ j, η_j q^j + ∑' i, μ_i q^{-(i+1)}` with digits `η_j, μ_i ∈ 𝔑`. -/
theorem exists_radix_splitComplexInt {q : SplitComplex ℤ}
    {𝔑 : Set (SplitComplex ℤ)} (hns : IsNumberSystem q 𝔑)
    (hq : castSplitComplexIntRingHom q ≤ -2) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → SplitComplex ℤ) (μ : ℕ → SplitComplex ℤ),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      Summable (fun i : ℕ ↦
        castSplitComplexIntRingHom (μ i) *
          Ring.inverse ((castSplitComplexIntRingHom q) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1),
          castSplitComplexIntRingHom (η j) * (castSplitComplexIntRingHom q) ^ (j : ℕ)) +
        ∑' i : ℕ, castSplitComplexIntRingHom (μ i) *
          Ring.inverse ((castSplitComplexIntRingHom q) ^ (i + 1)) := by
  obtain ⟨k, η, μ, hη, hμ, hsum⟩ := exists_hasSum_radix_splitComplexInt hns hq z
  exact ⟨k, η, μ, hη, hμ, hsum.summable, by rw [hsum.tsum_eq]; ring⟩

/-! ### 5. Unconditional Section 5 Theorems for Order-Interval and Canonical Systems -/

/-- Unconditional compactness of the fundamental domain for any order-interval number system
`(q, hyperbolicDigitSet q)` in `hyperbolicInts`. -/
theorem isCompact_fundamentalDomain_hyperbolicDigitSet {q : hyperbolicInts}
    (hns : IsNumberSystem q (hyperbolicDigitSet q)) :
    IsCompact (fundamentalDomain (q : SplitComplex ℝ)
      (Subtype.val '' hyperbolicDigitSet q)) :=
  isCompact_fundamentalDomain_hyperbolicInts hns
    ((isNumberSystem_hyperbolicDigitSet_iff q).mp hns)

/-- Unconditional radix representation in `SplitComplex ℝ` for any order-interval number system
`(q, hyperbolicDigitSet q)` in `hyperbolicInts`. -/
theorem exists_radix_hyperbolicDigitSet {q : hyperbolicInts}
    (hns : IsNumberSystem q (hyperbolicDigitSet q)) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicInts) (μ : ℕ → hyperbolicInts),
      (∀ j, η j ∈ hyperbolicDigitSet q) ∧ (∀ i, μ i ∈ hyperbolicDigitSet q) ∧
      Summable (fun i : ℕ ↦
        (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)) :=
  exists_radix_hyperbolicInts hns ((isNumberSystem_hyperbolicDigitSet_iff q).mp hns) z

/-- Unconditional compactness of the fundamental domain for any canonical number system
`(q, canonicalDigitSet q)` in `hyperbolicInts`. -/
theorem isCompact_fundamentalDomain_canonicalDigitSet {q : hyperbolicInts}
    (hns : IsNumberSystem q (canonicalDigitSet q)) :
    IsCompact (fundamentalDomain (q : SplitComplex ℝ)
      (Subtype.val '' canonicalDigitSet q)) :=
  isCompact_fundamentalDomain_hyperbolicInts hns
    ((isNumberSystem_canonicalDigitSet_iff q).mp hns).1

/-- Unconditional radix representation in `SplitComplex ℝ` for any canonical number system
`(q, canonicalDigitSet q)` in `hyperbolicInts`. -/
theorem exists_radix_canonicalDigitSet {q : hyperbolicInts}
    (hns : IsNumberSystem q (canonicalDigitSet q)) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicInts) (μ : ℕ → hyperbolicInts),
      (∀ j, η j ∈ canonicalDigitSet q) ∧ (∀ i, μ i ∈ canonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)) :=
  exists_radix_hyperbolicInts hns ((isNumberSystem_canonicalDigitSet_iff q).mp hns).1 z

private lemma cast_le_neg_two_of_isNumberSystem_gaussCanonicalDigitSet {q : SplitComplex ℤ}
    (hns : IsNumberSystem q (gaussCanonicalDigitSet q)) :
    castSplitComplexIntRingHom q ≤ -2 := by
  let qG : hyperbolicGaussianSubring := splitComplexIntEquivGaussian q
  have hnsG : IsNumberSystem qG (gaussianSubringCanonicalDigitSet qG) := by
    rw [gaussianSubringCanonicalDigitSet_def]
    simpa only [qG, splitComplexIntEquivGaussian.symm_apply_apply] using
      (IsNumberSystem.map_ringEquiv splitComplexIntEquivGaussian).mpr hns
  simpa only [qG, coe_splitComplexIntEquivGaussian] using
    coe_le_neg_two_of_isNumberSystem_gaussianSubringCanonicalDigitSet hnsG

/-- Unconditional compactness of the fundamental domain for any canonical number system
`(q, gaussCanonicalDigitSet q)` in `SplitComplex ℤ`. -/
theorem isCompact_fundamentalDomain_gaussCanonicalDigitSet {q : SplitComplex ℤ}
    (hns : IsNumberSystem q (gaussCanonicalDigitSet q)) :
    IsCompact (fundamentalDomain (castSplitComplexIntRingHom q)
      (castSplitComplexIntRingHom '' gaussCanonicalDigitSet q)) :=
  isCompact_fundamentalDomain_splitComplexInt hns
    (cast_le_neg_two_of_isNumberSystem_gaussCanonicalDigitSet hns)

/-- Unconditional radix representation in `SplitComplex ℝ` for any canonical number system
`(q, gaussCanonicalDigitSet q)` in `SplitComplex ℤ`. -/
theorem exists_radix_gaussCanonicalDigitSet {q : SplitComplex ℤ}
    (hns : IsNumberSystem q (gaussCanonicalDigitSet q)) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → SplitComplex ℤ) (μ : ℕ → SplitComplex ℤ),
      (∀ j, η j ∈ gaussCanonicalDigitSet q) ∧ (∀ i, μ i ∈ gaussCanonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        castSplitComplexIntRingHom (μ i) *
          Ring.inverse ((castSplitComplexIntRingHom q) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1),
          castSplitComplexIntRingHom (η j) * (castSplitComplexIntRingHom q) ^ (j : ℕ)) +
        ∑' i : ℕ, castSplitComplexIntRingHom (μ i) *
          Ring.inverse ((castSplitComplexIntRingHom q) ^ (i + 1)) :=
  exists_radix_splitComplexInt hns (cast_le_neg_two_of_isNumberSystem_gaussCanonicalDigitSet hns) z

/-- Unconditional compactness of the fundamental domain for any canonical number system
`(q, gaussianSubringCanonicalDigitSet q)` in `hyperbolicGaussianSubring`. -/
theorem isCompact_fundamentalDomain_gaussianSubringCanonicalDigitSet
    {q : hyperbolicGaussianSubring}
    (hns : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) :
    IsCompact (fundamentalDomain (q : SplitComplex ℝ)
      (Subtype.val '' gaussianSubringCanonicalDigitSet q)) :=
  isCompact_fundamentalDomain_gaussianSubring hns
    (coe_le_neg_two_of_isNumberSystem_gaussianSubringCanonicalDigitSet hns)

/-- Unconditional radix representation in `SplitComplex ℝ` for any canonical number system
`(q, gaussianSubringCanonicalDigitSet q)` in `hyperbolicGaussianSubring`. -/
theorem exists_radix_gaussianSubringCanonicalDigitSet {q : hyperbolicGaussianSubring}
    (hns : IsNumberSystem q (gaussianSubringCanonicalDigitSet q)) (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicGaussianSubring)
        (μ : ℕ → hyperbolicGaussianSubring),
      (∀ j, η j ∈ gaussianSubringCanonicalDigitSet q) ∧
      (∀ i, μ i ∈ gaussianSubringCanonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)) :=
  exists_radix_gaussianSubring hns
    (coe_le_neg_two_of_isNumberSystem_gaussianSubringCanonicalDigitSet hns) z

/-! ### 6. Concrete End-to-End Hyperbolic Radix Benchmarks -/

/-- Concrete end-to-end radix benchmark at base `q = -2` in `hyperbolicInts` with four-element
idempotent digit set `hyperbolicDigitSet (-2) = {0, 1, e₁Int, e₂Int}`. -/
theorem exists_radix_neg_two (z : SplitComplex ℝ) :
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicInts) (μ : ℕ → hyperbolicInts),
      (∀ j, η j ∈ hyperbolicDigitSet (-2)) ∧ (∀ i, μ i ∈ hyperbolicDigitSet (-2)) ∧
      Summable (fun i : ℕ ↦ (μ i : SplitComplex ℝ) *
        Ring.inverse (((-2 : hyperbolicInts) : SplitComplex ℝ) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1),
          (η j : SplitComplex ℝ) * ((-2 : hyperbolicInts) : SplitComplex ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : SplitComplex ℝ) *
          Ring.inverse (((-2 : hyperbolicInts) : SplitComplex ℝ) ^ (i + 1)) :=
  exists_radix_hyperbolicDigitSet isNumberSystem_hyperbolicDigitSet_neg_two z

/-- Concrete end-to-end canonical radix benchmark at base `q = -2 • e₁Int - 3 • e₂Int` in
`hyperbolicInts` with digit set `{0, 1, 2, 3, 4, 5}`. -/
theorem exists_radix_neg_two_e₁_sub_three_e₂ (z : SplitComplex ℝ) :
    let q : hyperbolicInts := -2 • e₁Int - 3 • e₂Int
    ∃ (k : ℕ) (η : Fin (k + 1) → hyperbolicInts) (μ : ℕ → hyperbolicInts),
      (∀ j, η j ∈ canonicalDigitSet q) ∧ (∀ i, μ i ∈ canonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1), (η j : SplitComplex ℝ) * (q : SplitComplex ℝ) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : SplitComplex ℝ) * Ring.inverse ((q : SplitComplex ℝ) ^ (i + 1)) :=
  exists_radix_canonicalDigitSet isNumberSystem_canonicalDigitSet_example z

/-- Concrete end-to-end canonical radix benchmark at base `q = -3 + ω` in `SplitComplex ℤ` with
digit set `{0, 1, ..., 7}`. -/
theorem exists_radix_neg_three_add_omega (z : SplitComplex ℝ) :
    let q : SplitComplex ℤ := (-3 : SplitComplex ℤ) + QuadraticAlgebra.omega
    ∃ (k : ℕ) (η : Fin (k + 1) → SplitComplex ℤ) (μ : ℕ → SplitComplex ℤ),
      (∀ j, η j ∈ gaussCanonicalDigitSet q) ∧ (∀ i, μ i ∈ gaussCanonicalDigitSet q) ∧
      Summable (fun i : ℕ ↦
        castSplitComplexIntRingHom (μ i) *
          Ring.inverse ((castSplitComplexIntRingHom q) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1),
          castSplitComplexIntRingHom (η j) * (castSplitComplexIntRingHom q) ^ (j : ℕ)) +
        ∑' i : ℕ, castSplitComplexIntRingHom (μ i) *
          Ring.inverse ((castSplitComplexIntRingHom q) ^ (i + 1)) :=
  exists_radix_gaussCanonicalDigitSet isNumberSystem_gaussCanonicalDigitSet_neg_three_add_omega z

end Papers.arxiv_2207_00355.Hyperbolic
