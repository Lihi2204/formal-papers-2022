module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v2), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2211_05645.Defs

import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Different Generators of the Same Ideal (Section 2.1–2.4)

This module formalizes the first half of Section 2 of Julia Lindberg and Jose Israel Rodriguez,
"Invariants of SDP exactness in quadratic programming" (`arXiv:2211.05645v2`), under standard Lean
axioms:

1. **Linear-span invariance**: `spectrahedralShadow_subset_of_range_subset_span`,
   `spectrahedralShadow_eq_of_span_eq`, `sdpExactRegion_subset_of_range_subset_span`, and
   `sdpExactRegion_eq_of_span_eq`.
2. **Ideal–Variety correspondence and Zariski–Krull dimension bridge**:
   `complexPolyIdeal_eq_of_polyIdeal_eq`, `complexVariety_eq_iff_radical_eq`,
   `complexVarietyDim_eq_ringKrullDim_quotient`, `ringKrullDim_quotient_complexPolyIdeal`,
   `complexPolyIdeal_height_add_complexVarietyDim`, and
   `complexPolyIdeal_ne_top_and_height_eq_of_complexVarietyDim_eq`.
3. **Example 2.1 (`\label{ex:1}`)**: ideal equality `ex1_polyIdeal_eq`, real variety evaluation,
   exact $2 \times 2$ LMI characterizations `ex1_mem_sdpExactRegion_F_iff` and
   `ex1_mem_sdpExactRegion_G_iff`, separation witness `ex1_sdpExactRegion_ne`, and degree-two
   homogeneous component dimension `ex1_deg2_complexVarietyDim_eq_one`.
4. **Proposition 2.3 (`\label{thm:sdp_under_linear}`)**: subspace equality
   `span_eq_of_subset_span_of_polyIdeal_eq`, full-rank matrix representation
   `exists_matrix_rank_eq_of_subset_span_of_polyIdeal_eq`, exact-region invariance
   `sdpExactRegion_eq_of_subset_span`, and sharpness counterexample
   `sdpExactRegion_ne_of_subset_span_without_dim`.

## Main declarations

- `Papers.«arxiv-2211.05645».spectrahedralShadow_subset_of_range_subset_span`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow_eq_of_span_eq`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_subset_of_range_subset_span`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_eq_of_span_eq`.
- `Papers.«arxiv-2211.05645».complexPolyIdeal_eq_of_polyIdeal_eq`,
  `Papers.«arxiv-2211.05645».complexVariety_eq_iff_radical_eq`,
  `Papers.«arxiv-2211.05645».complexVarietyDim_eq_ringKrullDim_quotient`,
  `Papers.«arxiv-2211.05645».ringKrullDim_quotient_complexPolyIdeal`,
  `Papers.«arxiv-2211.05645».complexPolyIdeal_height_add_complexVarietyDim`,
  `Papers.«arxiv-2211.05645».complexPolyIdeal_ne_top_and_height_eq_of_complexVarietyDim_eq`.
- `Papers.«arxiv-2211.05645».ex1F`, `Papers.«arxiv-2211.05645».ex1G`,
  `Papers.«arxiv-2211.05645».ex1_polyIdeal_eq`, `Papers.«arxiv-2211.05645».ex1_realVariety_eq`,
  `Papers.«arxiv-2211.05645».ex1_mem_sdpExactRegion_F_iff`,
  `Papers.«arxiv-2211.05645».ex1_mem_sdpExactRegion_G_iff`,
  `Papers.«arxiv-2211.05645».ex1_sdpExactRegion_ne`,
  `Papers.«arxiv-2211.05645».ex1_deg2_complexVarietyDim_eq_one`.
- `Papers.«arxiv-2211.05645».span_eq_of_subset_span_of_polyIdeal_eq`,
  `Papers.«arxiv-2211.05645».linearIndependent_of_complexVarietyDim_eq`,
  `Papers.«arxiv-2211.05645».exists_matrix_rank_eq_of_subset_span_of_polyIdeal_eq`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow_eq_of_subset_span`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_eq_of_subset_span`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_ne_of_subset_span_without_dim`.

## Source correspondence

Compiled source: `arXiv:2211.05645v2` (`revision1-arxiv.tex`):
- Linear-span invariance (Section 2, lines 354–364):
  `spectrahedralShadow_subset_of_range_subset_span`, `spectrahedralShadow_eq_of_span_eq`,
  `sdpExactRegion_subset_of_range_subset_span`, `sdpExactRegion_eq_of_span_eq`.
- Ideal–Variety correspondence and affine Krull dimension (Section 2, lines 365–376):
  `complexPolyIdeal_eq_of_polyIdeal_eq`, `complexVariety_eq_iff_radical_eq`,
  `complexVarietyDim_eq_ringKrullDim_quotient`, `ringKrullDim_quotient_complexPolyIdeal`,
  `complexPolyIdeal_height_add_complexVarietyDim`,
  `complexPolyIdeal_ne_top_and_height_eq_of_complexVarietyDim_eq`.
- `\label{ex:1}` (Example 2.1 and line 524 remark, Section 2, lines 377–405, 524):
  `ex1F`, `ex1G`, `ex1_polyIdeal_eq`, `ex1_realVariety_eq`, `ex1_mem_sdpExactRegion_F_iff`,
  `ex1_mem_sdpExactRegion_G_iff`, `ex1_sdpExactRegion_ne`, `ex1_deg2_complexVarietyDim_eq_one`.
- `\label{thm:sdp_under_linear}` (Proposition 2.3 and lines 427/446 full-rank remark, Section 2,
  lines 410–449): `span_eq_of_subset_span_of_polyIdeal_eq`,
  `linearIndependent_of_complexVarietyDim_eq`,
  `exists_matrix_rank_eq_of_subset_span_of_polyIdeal_eq`,
  `spectrahedralShadow_eq_of_subset_span`, `sdpExactRegion_eq_of_subset_span`,
  `sdpExactRegion_ne_of_subset_span_without_dim`.
-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2211_05645

/-! ### 1. Linear-span invariance of SDP exact regions -/

section SpanInvariance

/-- If `x ∈ realVariety G → x ∈ realVariety F` and every generator `G j` lies in the `ℝ`-linear
span of `Set.range F`, then `spectrahedralShadow G x ⊆ spectrahedralShadow F x`. -/
theorem spectrahedralShadow_subset_of_range_subset_span {n m k : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} (hxV : x ∈ realVariety G → x ∈ realVariety F)
    (hspan : ∀ j : Fin k, G j ∈ Submodule.span ℝ (Set.range F)) :
    spectrahedralShadow G x ⊆ spectrahedralShadow F x := by
  classical
  rintro ⟨C, c⟩ hG
  rw [mem_spectrahedralShadow_iff] at hG ⊢
  obtain ⟨hxG, mu, hpos, hstat⟩ := hG
  have hL_ex : ∀ j : Fin k, ∃ cL : Fin m → ℝ, G j = ∑ i : Fin m, cL i • F i := fun j ↦ by
    have hj := hspan j
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    obtain ⟨cL, hcL⟩ := hj
    exact ⟨cL, hcL.symm⟩
  choose L hL using hL_ex
  let lam : Fin m → ℝ := fun i ↦ ∑ j : Fin k, mu j * L j i
  have hQ : lagrangianHessian F C lam = lagrangianHessian G C mu := by
    ext a b
    rw [lagrangianHessian_apply, lagrangianHessian_apply]
    congr 1
    have hmat : ∀ j : Fin k,
        (quadMatrix (G j)).toMatrix a b = ∑ i : Fin m, L j i * (quadMatrix (F i)).toMatrix a b :=
      fun j ↦ by
        rw [hL j, map_sum, map_sum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hmat, Finset.mul_sum, lam, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : ∑ i : Fin m, lam i • quadLinear (F i) = ∑ j : Fin k, mu j • quadLinear (G j) := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hvec : ∀ j : Fin k,
        quadLinear (G j) a = ∑ i : Fin m, L j i * quadLinear (F i) a := fun j ↦ by
      rw [hL j, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hvec, Finset.mul_sum, lam, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hxV hxG, lam, hQ ▸ hpos, ?_⟩
  rw [hQ, hlin]
  exact hstat

/-- If `realVariety G ⊆ realVariety F` and every generator `G j` lies in the `ℝ`-linear span of
`Set.range F`, then `sdpExactRegion G ⊆ sdpExactRegion F`. -/
theorem sdpExactRegion_subset_of_range_subset_span {n m k : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ}
    (hV : realVariety G ⊆ realVariety F)
    (hspan : ∀ j : Fin k, G j ∈ Submodule.span ℝ (Set.range F)) :
    sdpExactRegion G ⊆ sdpExactRegion F := by
  rintro ⟨C, c⟩ hG
  rw [sdpExactRegion_eq_iUnion_spectrahedralShadow] at hG ⊢
  rw [Set.mem_iUnion₂] at hG ⊢
  obtain ⟨x, hxG, hshadow⟩ := hG
  exact ⟨x, hV hxG, spectrahedralShadow_subset_of_range_subset_span (fun h ↦ hV h) hspan hshadow⟩

/-- Systems `F` and `G` whose generators span the same `ℝ`-subspace define the same spectrahedral
shadow at every point `x : Fin n → ℝ`. -/
theorem spectrahedralShadow_eq_of_span_eq {n m k : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ}
    (hspan : Submodule.span ℝ (Set.range F) = Submodule.span ℝ (Set.range G))
    (x : Fin n → ℝ) :
    spectrahedralShadow F x = spectrahedralShadow G x := by
  have hG_in_F : ∀ j : Fin k, G j ∈ Submodule.span ℝ (Set.range F) := fun j ↦
    hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  have hF_in_G : ∀ i : Fin m, F i ∈ Submodule.span ℝ (Set.range G) := fun i ↦
    hspan.symm ▸ Submodule.subset_span ⟨i, rfl⟩
  have hxV : x ∈ realVariety F ↔ x ∈ realVariety G := by
    simp only [mem_realVariety_iff]
    constructor
    · intro hx j
      have hj := hG_in_F j
      rw [Submodule.mem_span_range_iff_exists_fun] at hj
      obtain ⟨cL, hcL⟩ := hj
      rw [← hcL, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, hx i, mul_zero]
    · intro hx i
      have hi := hF_in_G i
      rw [Submodule.mem_span_range_iff_exists_fun] at hi
      obtain ⟨cL, hcL⟩ := hi
      rw [← hcL, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, hx j, mul_zero]
  exact Set.Subset.antisymm
    (spectrahedralShadow_subset_of_range_subset_span hxV.mp hF_in_G)
    (spectrahedralShadow_subset_of_range_subset_span hxV.mpr hG_in_F)

/-- Systems `F` and `G` whose generators span the same `ℝ`-subspace define the same SDP exact
region. -/
theorem sdpExactRegion_eq_of_span_eq {n m k : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ}
    (hspan : Submodule.span ℝ (Set.range F) = Submodule.span ℝ (Set.range G)) :
    sdpExactRegion F = sdpExactRegion G := by
  ext ⟨C, c⟩
  simp only [sdpExactRegion_eq_iUnion_spectrahedralShadow, Set.mem_iUnion]
  constructor
  · rintro ⟨x, _, hmem⟩
    rw [spectrahedralShadow_eq_of_span_eq hspan x] at hmem
    exact ⟨x, (mem_spectrahedralShadow_iff.mp hmem).1, hmem⟩
  · rintro ⟨x, _, hmem⟩
    rw [← spectrahedralShadow_eq_of_span_eq hspan x] at hmem
    exact ⟨x, (mem_spectrahedralShadow_iff.mp hmem).1, hmem⟩

end SpanInvariance

/-! ### 2. Zariski dimension and Krull dimension bridge -/

section DimensionBridge

private lemma isIrreducible_subtype_affineZariski {K σ : Type*} [Field K] {S : Set (σ → K)}
    {A : Set S} :
    @IsIrreducible S
        (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K σ)) A ↔
      @IsIrreducible (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
        (Subtype.val '' A) := by
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  constructor
  · intro hA
    exact hA.image Subtype.val continuous_subtype_val.continuousOn
  · intro hA
    refine ⟨?_, ?_⟩
    · obtain ⟨_, x, hx, rfl⟩ := hA.nonempty
      exact ⟨x, hx⟩
    · intro u v hu v_open hAu hAv
      obtain ⟨u', hu', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hu
      obtain ⟨v', hv', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 v_open
      obtain ⟨x, hxA, hxu⟩ := hAu
      obtain ⟨y, hyA, hyv⟩ := hAv
      obtain ⟨z, ⟨⟨w, hwA, rfl⟩, hzu, hzv⟩⟩ := hA.isPreirreducible u' v' hu' hv'
        ⟨x.1, ⟨x, hxA, rfl⟩, hxu⟩ ⟨y.1, ⟨y, hyA, rfl⟩, hyv⟩
      exact ⟨w, hwA, hzu, hzv⟩

/-- Passing to the radical of an ideal preserves the Krull dimension of the quotient ring. -/
theorem ringKrullDim_quotient_radical {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) := by
  have hnil : nilradical (R ⧸ I) = I.radical.map (Ideal.Quotient.mk I) := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [mem_nilradical]
    simp only [IsNilpotent, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨r, Ideal.mem_radical_iff.mpr ⟨k, hk⟩, rfl⟩, ?_⟩
    rintro ⟨s, hs, hrs⟩
    have hsub : s - r ∈ I := Ideal.Quotient.eq.mp hrs
    have hsr : r ∈ I.radical := by
      have : r = s - (s - r) := by ring
      rw [this]
      exact I.radical.sub_mem hs (Ideal.le_radical hsub)
    exact Ideal.mem_radical_iff.mp hsr
  have e : ((R ⧸ I) ⧸ nilradical (R ⧸ I)) ≃+* (R ⧸ I.radical) :=
    (Ideal.quotEquivOfEq hnil).trans (DoubleQuot.quotQuotEquivQuotOfLE Ideal.le_radical)
  rw [← TauCeti.ringKrullDim_quotient_nilradical (R ⧸ I)]
  exact ringKrullDim_eq_of_ringEquiv e.symm

/-- The affine Zariski Krull dimension `complexVarietyDim F` equals the ring-theoretic Krull
dimension of the complex coordinate ring `MvPolynomial (Fin n) ℂ ⧸ complexPolyIdeal F`. -/
theorem complexVarietyDim_eq_ringKrullDim_quotient {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℝ) :
    complexVarietyDim F = ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ complexPolyIdeal F) := by
  let _ : TopologicalSpace (Fin n → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ (Fin n)
  let I : Ideal (MvPolynomial (Fin n) ℂ) := complexPolyIdeal F
  rw [complexVarietyDim_def]
  refine le_antisymm ?_ ?_
  · have hle := AlgebraicGeometry.topologicalKrullDim_subspace_le_ringKrullDim_quotient
      (K := ℂ) (τ := Fin n) (complexVariety F)
    have hvan :
        MvPolynomial.vanishingIdeal ℂ (complexVariety F) = (complexPolyIdeal F).radical := by
      rw [complexVariety_eq_zeroLocus_complexPolyIdeal,
        MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    rw [hvan, ringKrullDim_quotient_radical] at hle
    exact hle
  · rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun c ↦ ?_
    let P : Fin (c.length + 1) → Ideal (MvPolynomial (Fin n) ℂ) := fun k ↦
      (c k).asIdeal.comap (Ideal.Quotient.mk I)
    have hP_prime : ∀ k, (P k).IsPrime := fun k ↦ Ideal.comap_isPrime _ _
    have hP_ge : ∀ k, I ≤ P k := fun k ↦
      Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
    have hP_strict : StrictMono P := fun a b hab ↦ by
      have hc : (c a).asIdeal < (c b).asIdeal := c.strictMono hab
      refine lt_of_le_of_ne (Ideal.comap_mono hc.le) fun heq ↦ hc.ne ?_
      have hmap := congrArg (Ideal.map (Ideal.Quotient.mk I)) heq
      rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
      exact congrArg PrimeSpectrum.asIdeal (PrimeSpectrum.ext hmap)
    let Z : Fin (c.length + 1) → Set (Fin n → ℂ) := fun k ↦ MvPolynomial.zeroLocus ℂ (P k)
    have hZ_sub : ∀ k, Z k ⊆ complexVariety F := fun k ↦ by
      rw [complexVariety_eq_zeroLocus_complexPolyIdeal]
      exact MvPolynomial.zeroLocus_anti_mono (hP_ge k)
    have hZ_van : ∀ k, MvPolynomial.vanishingIdeal ℂ (Z k) = P k := fun k ↦ by
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, (hP_prime k).isRadical.radical]
    have hZ_irr : ∀ k, IsIrreducible (Z k) := fun k ↦
      AlgebraicGeometry.isIrreducible_affineZariski_of_zeroLocus_isPrime (hP_prime k) (hZ_van k)
    let W : Fin (c.length + 1) → TopologicalSpace.IrreducibleCloseds (complexVariety F) :=
      fun k ↦
        ⟨((↑) : complexVariety F → Fin n → ℂ) ⁻¹' Z (Fin.rev k),
          isIrreducible_subtype_affineZariski.mpr (by
            rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (hZ_sub (Fin.rev k))]
            exact hZ_irr (Fin.rev k)),
          (AlgebraicGeometry.isClosed_affineZariski_zeroLocus (P (Fin.rev k))).preimage
            continuous_subtype_val⟩
    have hW_strict : StrictMono W := fun a b hab ↦ by
      have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
      have hP_lt : P (Fin.rev b) < P (Fin.rev a) := hP_strict hrev
      refine lt_of_le_of_ne ?_ fun heq ↦ hP_lt.ne ?_
      · intro x hx
        exact MvPolynomial.zeroLocus_anti_mono hP_lt.le hx
      · have himg : Z (Fin.rev a) = Z (Fin.rev b) := by
          have hset := congrArg (fun S : TopologicalSpace.IrreducibleCloseds (complexVariety F) ↦
            Subtype.val '' (S : Set (complexVariety F))) heq
          have himg_of : ∀ k,
              Subtype.val '' ((W k : TopologicalSpace.IrreducibleCloseds (complexVariety F)) :
                Set (complexVariety F)) = Z (Fin.rev k) := fun k ↦ by
            change Subtype.val '' (Subtype.val ⁻¹' Z (Fin.rev k)) = Z (Fin.rev k)
            rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (hZ_sub (Fin.rev k))]
          simpa only [himg_of] using hset
        rw [← hZ_van (Fin.rev b), ← hZ_van (Fin.rev a), himg]
    let c' : LTSeries (TopologicalSpace.IrreducibleCloseds (complexVariety F)) :=
      ⟨c.length, W, fun k ↦ hW_strict Fin.castSucc_lt_succ⟩
    exact Order.LTSeries.length_le_krullDim c'

/-- Systems generating the same real ideal generate the same complexified ideal. -/
theorem complexPolyIdeal_eq_of_polyIdeal_eq {n m k : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ}
    (h : polyIdeal F = polyIdeal G) :
    complexPolyIdeal F = complexPolyIdeal G := by
  rw [complexPolyIdeal_def, complexPolyIdeal_def, h]

/-- Systems generating the same complexified ideal cut out the same complex variety. -/
theorem complexVariety_eq_of_complexPolyIdeal_eq {n m k : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ}
    (h : complexPolyIdeal F = complexPolyIdeal G) :
    complexVariety F = complexVariety G := by
  rw [complexVariety_eq_zeroLocus_complexPolyIdeal, complexVariety_eq_zeroLocus_complexPolyIdeal, h]

/-- Hilbert's Nullstellensatz (Ideal–Variety Correspondence) for polynomial systems over `ℂ`:
`complexVariety F = complexVariety G` if and only if `complexPolyIdeal F` and `complexPolyIdeal G`
have the same radical. -/
theorem complexVariety_eq_iff_radical_eq {n m k : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ} :
    complexVariety F = complexVariety G ↔
      (complexPolyIdeal F).radical = (complexPolyIdeal G).radical := by
  have hrad_loc : ∀ I : Ideal (MvPolynomial (Fin n) ℂ),
      MvPolynomial.zeroLocus ℂ I.radical = MvPolynomial.zeroLocus ℂ I := fun I ↦ by
    ext x
    simp only [MvPolynomial.mem_zeroLocus_iff]
    refine ⟨fun hx p hp ↦ hx p (Ideal.le_radical hp), fun hx p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := Ideal.mem_radical_iff.mp hp
    have h0 : (MvPolynomial.aeval x p) ^ r = 0 := by
      rw [← map_pow]
      exact hx (p ^ r) hr
    exact eq_zero_of_pow_eq_zero h0
  constructor
  · intro hV
    have hvan := congrArg (MvPolynomial.vanishingIdeal ℂ) hV
    simpa only [complexVariety_eq_zeroLocus_complexPolyIdeal,
      MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] using hvan
  · intro hrad
    rw [complexVariety_eq_zeroLocus_complexPolyIdeal, complexVariety_eq_zeroLocus_complexPolyIdeal,
      ← hrad_loc (complexPolyIdeal F), ← hrad_loc (complexPolyIdeal G), hrad]

/-- Systems generating the same real ideal have the same complex variety dimension. -/
theorem complexVarietyDim_eq_of_polyIdeal_eq {n m k : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ}
    (h : polyIdeal F = polyIdeal G) :
    complexVarietyDim F = complexVarietyDim G := by
  rw [complexVarietyDim_eq_ringKrullDim_quotient, complexVarietyDim_eq_ringKrullDim_quotient,
    complexPolyIdeal_eq_of_polyIdeal_eq h]

/-- `ℂ ⊗[ℝ] (ℝ[x] ⧸ polyIdeal F) ≃ₐ[ℂ] ℂ[x] ⧸ complexPolyIdeal F`. -/
noncomputable def complexTensorQuotientAlgEquiv {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℝ) :
    (ℂ ⊗[ℝ] (MvPolynomial (Fin n) ℝ ⧸ polyIdeal F)) ≃ₐ[ℂ]
      (MvPolynomial (Fin n) ℂ ⧸ complexPolyIdeal F) := by
  let R := MvPolynomial (Fin n) ℝ
  let S := MvPolynomial (Fin n) ℂ
  let I : Ideal R := polyIdeal F
  let J : Ideal S := complexPolyIdeal F
  let eTensor : (ℂ ⊗[ℝ] (R ⧸ I)) ≃ₐ[ℂ]
      ((ℂ ⊗[ℝ] R) ⧸ I.map (Algebra.TensorProduct.includeRight (A := ℂ) (R := ℝ))) :=
    Algebra.TensorProduct.tensorQuotientEquiv (R := ℝ) ℂ R ℂ I
  let eBase : (ℂ ⊗[ℝ] R) ≃ₐ[ℂ] S := MvPolynomial.algebraTensorAlgEquiv ℝ ℂ
  have hmap : (I.map (Algebra.TensorProduct.includeRight (A := ℂ) (R := ℝ))).map
      (eBase : (ℂ ⊗[ℝ] R) →+* S) = J := by
    have hcomp : (eBase : (ℂ ⊗[ℝ] R) →+* S).comp
        (Algebra.TensorProduct.includeRight (A := ℂ) (R := ℝ)).toRingHom =
        MvPolynomial.map (algebraMap ℝ ℂ) := by
      refine RingHom.ext fun p ↦ ?_
      change eBase (1 ⊗ₜ[ℝ] p) = MvPolynomial.map (algebraMap ℝ ℂ) p
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    change (I.map (Algebra.TensorProduct.includeRight (A := ℂ) (R := ℝ)).toRingHom).map
      (eBase : (ℂ ⊗[ℝ] R) →+* S) = J
    rw [Ideal.map_map, hcomp]
    exact (complexPolyIdeal_def F).symm
  let eQuot : ((ℂ ⊗[ℝ] R) ⧸
      I.map (Algebra.TensorProduct.includeRight (A := ℂ) (R := ℝ))) ≃ₐ[ℂ] (S ⧸ J) :=
    { __ := Ideal.quotientEquiv _ _ eBase.toRingEquiv hmap.symm
      commutes' := fun z ↦ by
        change Ideal.Quotient.mk J (eBase (algebraMap ℂ (ℂ ⊗[ℝ] R) z)) = algebraMap ℂ (S ⧸ J) z
        rw [eBase.commutes]
        rfl }
  exact eTensor.trans eQuot

/-- Complexifying the coordinate ring preserves Krull dimension. -/
theorem ringKrullDim_quotient_complexPolyIdeal {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℝ) :
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ complexPolyIdeal F) =
      ringKrullDim (MvPolynomial (Fin n) ℝ ⧸ polyIdeal F) := by
  have : Algebra.FiniteType ℝ (MvPolynomial (Fin n) ℝ ⧸ polyIdeal F) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℝ _)
  rw [← ringKrullDim_eq_of_ringEquiv (complexTensorQuotientAlgEquiv F).toRingEquiv,
    TauCeti.ringKrullDim_tensorProduct_field_of_finiteType]

/-- For any field `K` and any proper ideal `I ≠ ⊤` of `MvPolynomial (Fin n) K`,
`I.height + ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = n`. -/
theorem mvPolynomial_height_add_ringKrullDim_quotient {K : Type*} [Field K] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : I ≠ ⊤) :
    (I.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) K ⧸ I) =
      (n : WithBot ℕ∞) := by
  let A := MvPolynomial (Fin n) K
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hle_A : ringKrullDim (A ⧸ I) ≤ (n : WithBot ℕ∞) := by
    calc ringKrullDim (A ⧸ I) ≤ ringKrullDim A := ringKrullDim_quotient_le I
      _ = (n : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨d_val, hd_val⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ I)))
  have hd_lt_top : d_val ≠ ⊤ := fun htop ↦ by
    have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by rw [← htop, hd_val]; exact hle_A
    exact absurd (ENat.natCast_lt_top n) (not_lt.mpr (WithBot.coe_le_coe.mp this))
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hd_lt_top
  have hdim_d : ringKrullDim (A ⧸ I) = (d : WithBot ℕ∞) := hd_val.symm
  obtain ⟨c, hc_len⟩ := Order.le_krullDim_iff.mp (hdim_d.ge : (d : WithBot ℕ∞) ≤ _)
  let Q0 : Ideal A := (c.head).asIdeal.comap (Ideal.Quotient.mk I)
  have hIQ0 : I ≤ Q0 := Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
  obtain ⟨P, hP_min, hPQ0⟩ := Ideal.exists_minimalPrimes_le hIQ0
  have hP_prime : P.IsPrime := hP_min.1.1
  have hP_dim : ringKrullDim (A ⧸ P) = (d : WithBot ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rw [← hdim_d]
      exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hP_min.1.2)
    · let Q : Fin (c.length + 1) → Ideal A := fun k ↦ (c k).asIdeal.comap (Ideal.Quotient.mk I)
      have hQ_le : ∀ k, P ≤ Q k := fun k ↦
        hPQ0.trans (Ideal.comap_mono (c.monotone (Fin.zero_le k)))
      have hQ_strict : StrictMono Q := fun a b hab ↦ by
        have hc_lt : (c a).asIdeal < (c b).asIdeal := c.strictMono hab
        refine lt_of_le_of_ne (Ideal.comap_mono hc_lt.le) fun heq ↦ hc_lt.ne ?_
        have hmap := congrArg (Ideal.map (Ideal.Quotient.mk I)) heq
        rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
        exact congrArg PrimeSpectrum.asIdeal (PrimeSpectrum.ext hmap)
      let Q' : Fin (c.length + 1) → PrimeSpectrum (A ⧸ P) := fun k ↦
        ⟨(Q k).map (Ideal.Quotient.mk P), Ideal.isPrime_map_quotientMk_of_isPrime (hQ_le k)⟩
      have hQ'_strict : StrictMono Q' := fun a b hab ↦ by
        change (Q a).map (Ideal.Quotient.mk P) < (Q b).map (Ideal.Quotient.mk P)
        have hlt := hQ_strict hab
        refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne ?_
        have hpre := congrArg (Ideal.comap (Ideal.Quotient.mk P)) heq
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
          sup_eq_left.mpr (hQ_le a), sup_eq_left.mpr (hQ_le b)] at hpre
        exact hpre
      let c' : LTSeries (PrimeSpectrum (A ⧸ P)) :=
        ⟨c.length, Q', fun k ↦ hQ'_strict Fin.castSucc_lt_succ⟩
      calc (d : WithBot ℕ∞) = (c'.length : WithBot ℕ∞) := by rw [← hc_len]
        _ ≤ ringKrullDim (A ⧸ P) := Order.LTSeries.length_le_krullDim c'
  have hdimA : ringKrullDim A = (n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcat_P : (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = (n : WithBot ℕ∞) := by
    rw [← hdimA]
    exact Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
  have hI_ht : I.height = P.height := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.height_eq_inf_minimalPrimes]
      exact iInf₂_le P hP_min
    · conv_rhs => rw [Ideal.height_eq_inf_minimalPrimes]
      refine le_iInf₂ fun P' hP' ↦ ?_
      have := hP'.1.1
      have hcat_P' : (P'.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P') = (n : WithBot ℕ∞) := by
        rw [← hdimA]
        exact Ideal.height_add_ringKrullDim_quotient_of_finiteType K P'
      have hdim_le : ringKrullDim (A ⧸ P') ≤ ringKrullDim (A ⧸ P) := by
        rw [hP_dim, ← hdim_d]
        exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hP'.1.2)
      have hP'_ne_top : P'.height ≠ ⊤ := Ideal.height_ne_top hP'.1.1.ne_top
      have hP_ne_top : P.height ≠ ⊤ := Ideal.height_ne_top hP_prime.ne_top
      lift P'.height to ℕ using hP'_ne_top with k'
      lift P.height to ℕ using hP_ne_top with k
      rw [hP_dim] at hcat_P
      have hk : k + d = n := by exact_mod_cast hcat_P
      obtain ⟨d', hd'⟩ : ∃ d' : ℕ, ringKrullDim (A ⧸ P') = d' := by
        have : Nontrivial (A ⧸ P') := Ideal.Quotient.nontrivial_iff.mpr hP'.1.1.ne_top
        obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp
          (ne_bot_of_le_ne_bot WithBot.zero_ne_bot
            (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ P')))
        have hu_top : u ≠ ⊤ := fun ht ↦ by
          have htop_eq : ((k' : ℕ∞) + (⊤ : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
            rw [← ht, hu]
            exact hcat_P'
          simp only [← WithBot.coe_add, add_top] at htop_eq
          exact (ENat.natCast_lt_top n).ne (WithBot.coe_inj.mp htop_eq).symm
        obtain ⟨d', rfl⟩ := ENat.ne_top_iff_exists.mp hu_top
        exact ⟨d', hu.symm⟩
      rw [hd'] at hcat_P'
      rw [hd', hP_dim] at hdim_le
      have hk' : k' + d' = n := by exact_mod_cast hcat_P'
      have hd_le : d' ≤ d := by exact_mod_cast hdim_le
      exact_mod_cast (by omega : k ≤ k')
  rw [hI_ht, hdim_d, ← hP_dim, hcat_P]

/-- When `complexPolyIdeal F ≠ ⊤`, `height(complexPolyIdeal F) + complexVarietyDim F = n`. -/
theorem complexPolyIdeal_height_add_complexVarietyDim {n m : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hF : complexPolyIdeal F ≠ ⊤) :
    ((complexPolyIdeal F).height : WithBot ℕ∞) + complexVarietyDim F = (n : WithBot ℕ∞) := by
  rw [complexVarietyDim_eq_ringKrullDim_quotient]
  exact mvPolynomial_height_add_ringKrullDim_quotient hF

/-- If `m ≤ n` and `complexVarietyDim F = n - m`, then `complexPolyIdeal F` is proper and has
Krull height `m`. -/
theorem complexPolyIdeal_ne_top_and_height_eq_of_complexVarietyDim_eq {n m : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hmn : m ≤ n)
    (hdim : complexVarietyDim F = ((n - m : ℕ) : WithBot ℕ∞)) :
    complexPolyIdeal F ≠ ⊤ ∧ (complexPolyIdeal F).height = (m : ℕ∞) := by
  have hne : complexPolyIdeal F ≠ ⊤ := fun htop ↦ by
    have : Subsingleton (MvPolynomial (Fin n) ℂ ⧸ complexPolyIdeal F) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    have hbot : complexVarietyDim F = ⊥ := by
      rw [complexVarietyDim_eq_ringKrullDim_quotient]
      exact ringKrullDim_eq_bot_of_subsingleton
    rw [hdim] at hbot
    exact WithBot.coe_ne_bot hbot
  refine ⟨hne, ?_⟩
  let d : ℕ := n - m
  have hsum := complexPolyIdeal_height_add_complexVarietyDim hne
  rw [hdim, show ((n - m : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) from rfl] at hsum
  have hht_ne_top : (complexPolyIdeal F).height ≠ ⊤ := Ideal.height_ne_top hne
  lift (complexPolyIdeal F).height to ℕ using hht_ne_top with h
  have h_nat : h + d = n := by exact_mod_cast hsum
  exact_mod_cast (by omega : h = m)

end DimensionBridge

/-! ### 3. Example 2.1 (`\label{ex:1}`) -/

section Example21

open MvPolynomial

/-- Helper: quotienting `ℂ[x₀, x₁]` by `⟨x₀⟩` gives Krull dimension `1` and a prime ideal. -/
private lemma ideal_span_X0_fin2_isPrime_and_dim :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℂ)}).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℂ)}) = 1 := by
  let ev : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := aeval ![0, X 0]
  let incl : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := rename fun _ ↦ 1
  have hdiff : ∀ p : MvPolynomial (Fin 2) ℂ,
      p - incl (ev p) ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℂ)} := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ev, incl]
    | add p q hp hq =>
      simpa only [map_add, add_sub_add_comm] using Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      revert i
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · have h0 : p * X 0 - incl (ev (p * X 0)) = p * X 0 := by simp [ev]
        rw [h0]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_singleton _))
      · have h1 : p * X 1 - incl (ev (p * X 1)) = (p - incl (ev p)) * X 1 := by
          simp [ev, incl, sub_mul]
        rw [h1]
        exact Ideal.mul_mem_right _ _ hp
  have hker : RingHom.ker ev.toRingHom = Ideal.span {(X 0 : MvPolynomial (Fin 2) ℂ)} := by
    refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr fun _ h ↦ ?_)
    · have hp0 : ev p = 0 := RingHom.mem_ker.mp hp
      simpa [hp0] using hdiff p
    · rw [Set.mem_singleton_iff.mp h]
      simp [ev]
  have hsurj : Function.Surjective ev.toRingHom := fun q ↦ by
    refine ⟨incl q, ?_⟩
    have hcomp : ev.comp incl = AlgHom.id ℂ (MvPolynomial (Fin 1) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      simp [ev, incl]
    exact DFunLike.congr_fun hcomp q
  let e : (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℂ)}) ≃+*
      MvPolynomial (Fin 1) ℂ :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hprime : (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℂ)}).IsPrime :=
    hker ▸ RingHom.ker_isPrime ev.toRingHom
  have hdim :
      ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℂ)}) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  exact ⟨hprime, hdim⟩

/-- Two-generator quadratic polynomial system $F = (x_1^2 - 1, x_1 x_2 - 1)$ in
$\mathbb{R}[x_1, x_2]$. -/
noncomputable def ex1F : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 ^ 2 - 1, X 0 * X 1 - 1]

/-- Two-generator quadratic polynomial system $G = (x_1 x_2 - x_2^2, x_2^2 - 1)$ in
$\mathbb{R}[x_1, x_2]$. -/
noncomputable def ex1G : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 * X 1 - X 1 ^ 2, X 1 ^ 2 - 1]

/-- Definitional formula for `ex1F`. -/
lemma ex1F_def : ex1F = ![X 0 ^ 2 - 1, X 0 * X 1 - 1] := (rfl)

/-- Definitional formula for `ex1G`. -/
lemma ex1G_def : ex1G = ![X 0 * X 1 - X 1 ^ 2, X 1 ^ 2 - 1] := (rfl)

/-- The quadratic systems `ex1F` and `ex1G` generate the same ideal
$\mathcal{I}(F) = \mathcal{I}(G)$. -/
theorem ex1_polyIdeal_eq : polyIdeal ex1F = polyIdeal ex1G := by
  refine le_antisymm (polyIdeal_le_iff.mpr ?_) (polyIdeal_le_iff.mpr ?_)
  · rw [Fin.forall_fin_two]
    refine ⟨mem_polyIdeal_iff_exists_fin.mpr ⟨![(X 0 + X 1) * X 1, 1 - X 0 ^ 2 + X 1 ^ 2], ?_⟩,
      mem_polyIdeal_iff_exists_fin.mpr ⟨![1, 1], ?_⟩⟩
    · rw [Fin.sum_univ_two, ex1F_def, ex1G_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [Fin.sum_univ_two, ex1F_def, ex1G_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · rw [Fin.forall_fin_two]
    refine ⟨mem_polyIdeal_iff_exists_fin.mpr ⟨![X 1 ^ 2, -(X 0 * X 1)], ?_⟩,
      mem_polyIdeal_iff_exists_fin.mpr ⟨![-(X 1 ^ 2), X 0 * X 1 + 1], ?_⟩⟩
    · rw [Fin.sum_univ_two, ex1F_def, ex1G_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [Fin.sum_univ_two, ex1F_def, ex1G_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- The real varieties of `ex1F` and `ex1G` both equal `{![1, 1], ![-1, -1]}`. -/
theorem ex1_realVariety_eq :
    realVariety ex1F = realVariety ex1G ∧
      realVariety ex1F = {![1, 1], ![-1, -1]} := by
  refine ⟨realVariety_eq_of_polyIdeal_eq ex1_polyIdeal_eq, ?_⟩
  ext x
  rw [mem_realVariety_iff, Fin.forall_fin_two]
  simp only [ex1F_def, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
    map_pow, map_mul, map_one, eval_X, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx0, hx1⟩
    rcases sq_eq_one_iff.mp hx0 with h1 | hm1
    · left; ext i; fin_cases i
      · exact h1
      · simpa [h1] using hx1
    · right; ext i; fin_cases i
      · exact hm1
      · exact (by nlinarith : x 1 = -1)
  · rintro (rfl | rfl) <;> norm_num

private lemma half_mul_two_C : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

private lemma ex1F0_eq_quadPoly :
    ex1F 0 = quadPoly !![(1 : ℝ), 0; 0, 0] 0 (-1) := by
  rw [ex1F_def, quadPoly_def]
  simp [Fin.sum_univ_two]
  ring

private lemma ex1F1_eq_quadPoly :
    ex1F 1 = quadPoly !![(0 : ℝ), 1 / 2; 1 / 2, 0] 0 (-1) := by
  rw [ex1F_def, quadPoly_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.of_apply,
    Pi.zero_apply, mul_zero, map_zero, zero_mul, add_zero, Finset.sum_const_zero, map_neg, map_one]
  calc X 0 * X 1 - 1
    _ = X 0 * X 1 * ((C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2) - 1 := by
      rw [half_mul_two_C, mul_one]
    _ = _ := by ring

private lemma ex1G0_eq_quadPoly :
    ex1G 0 = quadPoly !![(0 : ℝ), 1 / 2; 1 / 2, -1] 0 0 := by
  rw [ex1G_def, quadPoly_def]
  simp only [Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one,
    Pi.zero_apply, mul_zero, map_zero, zero_mul, add_zero, Finset.sum_const_zero, map_neg, map_one]
  calc X 0 * X 1 - X 1 ^ 2
    _ = X 0 * X 1 * ((C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2) - X 1 ^ 2 := by
      rw [half_mul_two_C, mul_one]
    _ = _ := by ring

private lemma ex1G1_eq_quadPoly :
    ex1G 1 = quadPoly !![(0 : ℝ), 0; 0, 1] 0 (-1) := by
  rw [ex1G_def, quadPoly_def]
  simp [Fin.sum_univ_two]
  ring

private lemma ex1F_quadLinear_zero (i : Fin 2) : quadLinear (ex1F i) = 0 := by
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨by rw [ex1F0_eq_quadPoly, quadLinear_quadPoly],
    by rw [ex1F1_eq_quadPoly, quadLinear_quadPoly]⟩

private lemma ex1G_quadLinear_zero (i : Fin 2) : quadLinear (ex1G i) = 0 := by
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨by rw [ex1G0_eq_quadPoly, quadLinear_quadPoly],
    by rw [ex1G1_eq_quadPoly, quadLinear_quadPoly]⟩

private noncomputable def ex1F0_symm : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm !![1, 0; 0, 0] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

private noncomputable def ex1F1_symm : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm !![0, 1 / 2; 1 / 2, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

private lemma ex1F_quadMatrix_zero_mat :
    (quadMatrix (ex1F 0)).toMatrix = !![(1 : ℝ), 0; 0, 0] := by
  change (quadMatrix (ex1F 0)).toMatrix = ex1F0_symm.toMatrix
  rw [ex1F0_eq_quadPoly]
  exact congrArg Matrix.SymmFrobenius.toMatrix (quadMatrix_quadPoly ex1F0_symm 0 (-1))

private lemma ex1F_quadMatrix_one_mat :
    (quadMatrix (ex1F 1)).toMatrix = !![(0 : ℝ), 1 / 2; 1 / 2, 0] := by
  change (quadMatrix (ex1F 1)).toMatrix = ex1F1_symm.toMatrix
  rw [ex1F1_eq_quadPoly]
  exact congrArg Matrix.SymmFrobenius.toMatrix (quadMatrix_quadPoly ex1F1_symm 0 (-1))

private lemma ex1G_quadMatrix_zero_mat :
    (quadMatrix (ex1G 0)).toMatrix = !![(0 : ℝ), 1 / 2; 1 / 2, -1] := by
  let A : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm !![0, 1 / 2; 1 / 2, -1]
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  change (quadMatrix (ex1G 0)).toMatrix = A.toMatrix
  rw [ex1G0_eq_quadPoly]
  exact congrArg Matrix.SymmFrobenius.toMatrix (quadMatrix_quadPoly A 0 0)

private lemma ex1G_quadMatrix_one_mat :
    (quadMatrix (ex1G 1)).toMatrix = !![(0 : ℝ), 0; 0, 1] := by
  let A : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm !![0, 0; 0, 1] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  change (quadMatrix (ex1G 1)).toMatrix = A.toMatrix
  rw [ex1G1_eq_quadPoly]
  exact congrArg Matrix.SymmFrobenius.toMatrix (quadMatrix_quadPoly A 0 (-1))

private lemma ex1F_hessian_eq (C : Matrix.SymmFrobenius (Fin 2)) (lam : Fin 2 → ℝ) :
    lagrangianHessian ex1F C lam =
      !![C.toMatrix 0 0 - lam 0, C.toMatrix 0 1 - lam 1 / 2;
         C.toMatrix 0 1 - lam 1 / 2, C.toMatrix 1 1] := by
  ext i j
  rw [lagrangianHessian_apply, Fin.sum_univ_two, ex1F_quadMatrix_zero_mat, ex1F_quadMatrix_one_mat]
  fin_cases i <;> fin_cases j <;> simp [C.toMatrix_apply_comm 1 0] <;> ring

private lemma ex1G_hessian_eq (C : Matrix.SymmFrobenius (Fin 2)) (lam : Fin 2 → ℝ) :
    lagrangianHessian ex1G C lam =
      !![C.toMatrix 0 0, C.toMatrix 0 1 - lam 0 / 2;
         C.toMatrix 0 1 - lam 0 / 2, C.toMatrix 1 1 + lam 0 - lam 1] := by
  ext i j
  rw [lagrangianHessian_apply, Fin.sum_univ_two, ex1G_quadMatrix_zero_mat, ex1G_quadMatrix_one_mat]
  fin_cases i <;> fin_cases j <;> simp [C.toMatrix_apply_comm 1 0] <;> ring

/-- Exact $2 \times 2$ linear matrix inequality characterization of `sdpExactRegion ex1F`. -/
theorem ex1_mem_sdpExactRegion_F_iff (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    (C, c) ∈ sdpExactRegion ex1F ↔
      (!![-c 0 + c 1 + C.toMatrix 1 1, -c 1 - C.toMatrix 1 1;
           -c 1 - C.toMatrix 1 1, C.toMatrix 1 1]).PosDef ∨
        (!![c 0 - c 1 + C.toMatrix 1 1, c 1 - C.toMatrix 1 1;
            c 1 - C.toMatrix 1 1, C.toMatrix 1 1]).PosDef := by
  rw [mem_sdpExactRegion_iff]
  constructor
  · rintro ⟨x, hx, lam, hpos, hstat⟩
    have hx_mem : x = ![1, 1] ∨ x = ![-1, -1] := by
      rw [ex1_realVariety_eq.2] at hx; exact hx
    have hstat' : c + (lagrangianHessian ex1F C lam).mulVec x = 0 := by
      simpa [ex1F_quadLinear_zero] using hstat
    rw [ex1F_hessian_eq] at hpos hstat'
    have h0 := congrFun hstat' 0
    have h1 := congrFun hstat' 1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply] at h0 h1
    rcases hx_mem with rfl | rfl
    · left
      convert hpos using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢ <;> linarith
    · right
      convert hpos using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢ <;> linarith
  · rintro (hpos | hpos)
    · let lam : Fin 2 → ℝ :=
        ![C.toMatrix 0 0 + c 0 - c 1 - C.toMatrix 1 1,
          2 * (C.toMatrix 0 1 + c 1 + C.toMatrix 1 1)]
      refine ⟨![1, 1], by rw [ex1_realVariety_eq.2]; simp, lam, ?_, ?_⟩
      · rw [ex1F_hessian_eq]
        convert hpos using 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [lam] <;> ring
      · simp only [ex1F_quadLinear_zero, smul_zero, Finset.sum_const_zero, sub_zero,
          ex1F_hessian_eq]
        ext i; fin_cases i <;> simp [lam] <;> ring
    · let lam : Fin 2 → ℝ :=
        ![C.toMatrix 0 0 - c 0 + c 1 - C.toMatrix 1 1,
          2 * (C.toMatrix 0 1 - c 1 + C.toMatrix 1 1)]
      refine ⟨![-1, -1], by rw [ex1_realVariety_eq.2]; simp, lam, ?_, ?_⟩
      · rw [ex1F_hessian_eq]
        convert hpos using 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [lam] <;> ring
      · simp only [ex1F_quadLinear_zero, smul_zero, Finset.sum_const_zero, sub_zero,
          ex1F_hessian_eq]
        ext i; fin_cases i <;> simp [lam] <;> ring

/-- Exact $2 \times 2$ linear matrix inequality characterization of `sdpExactRegion ex1G`. -/
theorem ex1_mem_sdpExactRegion_G_iff (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    (C, c) ∈ sdpExactRegion ex1G ↔
      (!![C.toMatrix 0 0, -c 0 - C.toMatrix 0 0;
          -c 0 - C.toMatrix 0 0, c 0 + C.toMatrix 0 0 - c 1]).PosDef ∨
        (!![C.toMatrix 0 0, c 0 - C.toMatrix 0 0;
            c 0 - C.toMatrix 0 0, -c 0 + C.toMatrix 0 0 + c 1]).PosDef := by
  rw [mem_sdpExactRegion_iff]
  constructor
  · rintro ⟨x, hx, lam, hpos, hstat⟩
    have hx_mem : x = ![1, 1] ∨ x = ![-1, -1] := by
      rw [← ex1_realVariety_eq.1, ex1_realVariety_eq.2] at hx; exact hx
    have hstat' : c + (lagrangianHessian ex1G C lam).mulVec x = 0 := by
      simpa [ex1G_quadLinear_zero] using hstat
    rw [ex1G_hessian_eq] at hpos hstat'
    have h0 := congrFun hstat' 0
    have h1 := congrFun hstat' 1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply] at h0 h1
    rcases hx_mem with rfl | rfl
    · left
      convert hpos using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢ <;> linarith
    · right
      convert hpos using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢ <;> linarith
  · rintro (hpos | hpos)
    · let lam : Fin 2 → ℝ :=
        ![2 * (C.toMatrix 0 1 + c 0 + C.toMatrix 0 0),
          C.toMatrix 1 1 + 2 * (C.toMatrix 0 1 + c 0 + C.toMatrix 0 0) -
            (c 0 + C.toMatrix 0 0 - c 1)]
      refine ⟨![1, 1], by rw [← ex1_realVariety_eq.1, ex1_realVariety_eq.2]; simp, lam, ?_, ?_⟩
      · rw [ex1G_hessian_eq]
        convert hpos using 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [lam] <;> ring
      · simp only [ex1G_quadLinear_zero, smul_zero, Finset.sum_const_zero, sub_zero,
          ex1G_hessian_eq]
        ext i; fin_cases i <;> simp [lam] <;> ring
    · let lam : Fin 2 → ℝ :=
        ![2 * (C.toMatrix 0 1 - c 0 + C.toMatrix 0 0),
          C.toMatrix 1 1 + 2 * (C.toMatrix 0 1 - c 0 + C.toMatrix 0 0) -
            (-c 0 + C.toMatrix 0 0 + c 1)]
      refine ⟨![-1, -1], by rw [← ex1_realVariety_eq.1, ex1_realVariety_eq.2]; simp, lam, ?_, ?_⟩
      · rw [ex1G_hessian_eq]
        convert hpos using 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [lam] <;> ring
      · simp only [ex1G_quadLinear_zero, smul_zero, Finset.sum_const_zero, sub_zero,
          ex1G_hessian_eq]
        ext i; fin_cases i <;> simp [lam] <;> ring

/-- Explicit separation witness: $C = \mathrm{diag}(1, 0)$ and $c = (-1, -1)$ belong to
`sdpExactRegion ex1G \ sdpExactRegion ex1F`, so `sdpExactRegion ex1F ≠ sdpExactRegion ex1G`. -/
theorem ex1_sdpExactRegion_ne :
    let C : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm !![1, 0; 0, 0]
        (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    let c : Fin 2 → ℝ := ![-1, -1]
    (C, c) ∈ sdpExactRegion ex1G ∧ (C, c) ∉ sdpExactRegion ex1F ∧
      sdpExactRegion ex1F ≠ sdpExactRegion ex1G := by
  intro C c
  have hC : C.toMatrix = !![1, 0; 0, 0] := Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
  have hG : (C, c) ∈ sdpExactRegion ex1G := by
    rw [ex1_mem_sdpExactRegion_G_iff]
    left
    have h1 : !![C.toMatrix 0 0, -c 0 - C.toMatrix 0 0;
        -c 0 - C.toMatrix 0 0, c 0 + C.toMatrix 0 0 - c 1] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hC, c]
    rw [h1]
    exact Matrix.PosDef.one
  have hF : (C, c) ∉ sdpExactRegion ex1F := by
    rw [ex1_mem_sdpExactRegion_F_iff]
    rintro (hpos | hpos)
    · have hd := hpos.diag_pos (i := 1)
      simp [hC] at hd
    · have hd := hpos.diag_pos (i := 1)
      simp [hC] at hd
  exact ⟨hG, hF, fun heq ↦ hF (heq ▸ hG)⟩

/-- The homogeneous degree-two components of `ex1F` cut out a complex variety of dimension `1`. -/
theorem ex1_deg2_complexVarietyDim_eq_one :
    complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (ex1F i)) = 1 := by
  let q : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i ↦ MvPolynomial.homogeneousComponent 2 (ex1F i)
  change complexVarietyDim q = 1
  rw [complexVarietyDim_eq_ringKrullDim_quotient, ← ringKrullDim_quotient_radical]
  have hq0 : q 0 = X 0 ^ 2 := by
    change homogeneousComponent 2 (ex1F 0) = X 0 ^ 2
    rw [homogeneousComponent_two_eq_quadPoly, ex1F_quadMatrix_zero_mat, quadPoly_def]
    simp [Fin.sum_univ_two]
    ring
  have hq1 : q 1 = X 0 * X 1 := by
    change homogeneousComponent 2 (ex1F 1) = X 0 * X 1
    rw [homogeneousComponent_two_eq_quadPoly, ex1F_quadMatrix_one_mat, quadPoly_def]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, mul_zero, map_zero, zero_mul, add_zero, Finset.sum_const_zero]
    calc (0 : MvPolynomial (Fin 2) ℝ) + C (1 / 2) * X 0 * X 1 + C (1 / 2) * X 1 * X 0
      _ = X 0 * X 1 * ((C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2) := by ring
      _ = X 0 * X 1 := by rw [half_mul_two_C, mul_one]
  obtain ⟨hprime, hdim⟩ := ideal_span_X0_fin2_isPrime_and_dim
  have hrad : (complexPolyIdeal q).radical = Ideal.span {X 0} := by
    refine le_antisymm ?_ ?_
    · rw [← hprime.isRadical.radical]
      refine Ideal.radical_mono ?_
      rw [complexPolyIdeal_eq_span_range, Ideal.span_le, Set.range_subset_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [hq0, map_pow, map_X, pow_two]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [hq1, map_mul, map_X, map_X]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_radical_iff]
      refine ⟨2, ?_⟩
      rw [complexPolyIdeal_eq_span_range]
      refine Ideal.subset_span ⟨0, ?_⟩
      simp [hq0]
  rw [hrad, hdim]

end Example21

/-! ### 4. Proposition 2.3 (`\label{thm:sdp_under_linear}`) -/

section Proposition23

/-- Under `m ≤ n`, `complexVarietyDim F = n - m`, `∀ j, G j ∈ Submodule.span ℝ (Set.range F)`,
and `polyIdeal F = polyIdeal G`, the `ℝ`-linear spans of `F` and `G` coincide and both have
`ℝ`-vector-space dimension `m`. -/
theorem span_eq_of_subset_span_of_polyIdeal_eq {n m N : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hmn : m ≤ n)
    (hdim : complexVarietyDim F = ((n - m : ℕ) : WithBot ℕ∞))
    (hspan : ∀ j : Fin N, G j ∈ Submodule.span ℝ (Set.range F))
    (hId : polyIdeal F = polyIdeal G) :
    Submodule.span ℝ (Set.range F) = Submodule.span ℝ (Set.range G) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range F)) = m := by
  let VF : Submodule ℝ (MvPolynomial (Fin n) ℝ) := Submodule.span ℝ (Set.range F)
  let VG : Submodule ℝ (MvPolynomial (Fin n) ℝ) := Submodule.span ℝ (Set.range G)
  have _ : Module.Finite ℝ VF := Module.Finite.span_of_finite ℝ (Set.finite_range F)
  have _ : Module.Finite ℝ VG := Module.Finite.span_of_finite ℝ (Set.finite_range G)
  have hVG_le_VF : VG ≤ VF := Submodule.span_le.mpr (Set.range_subset_iff.mpr hspan)
  have hVF_le : Module.finrank ℝ VF ≤ m := by
    classical
    calc Module.finrank ℝ VF ≤ (Set.range F).toFinset.card := finrank_span_le_card (Set.range F)
      _ = (Finset.univ.image F).card := by rw [Set.toFinset_range]
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Finset.card_fin m
  let r := Module.finrank ℝ VG
  let b : Module.Basis (Fin r) ℝ VG := Module.finBasis ℝ VG
  let B : Fin r → MvPolynomial (Fin n) ℝ := fun k ↦ (b k : MvPolynomial (Fin n) ℝ)
  have hIB : polyIdeal B = polyIdeal G := by
    refine le_antisymm (polyIdeal_le_iff.mpr fun k ↦ ?_) (polyIdeal_le_iff.mpr fun j ↦ ?_)
    · have hk : B k ∈ Submodule.span ℝ (Set.range G) := (b k).2
      rw [Submodule.mem_span_range_iff_exists_fun] at hk
      obtain ⟨c, hc⟩ := hk
      refine mem_polyIdeal_iff_exists_fin.mpr ⟨fun j ↦ MvPolynomial.C (c j), ?_⟩
      simpa only [MvPolynomial.smul_eq_C_mul] using hc.symm
    · let gj : VG := ⟨G j, Submodule.subset_span ⟨j, rfl⟩⟩
      have hrepr := congrArg Subtype.val (b.sum_repr gj)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
      refine mem_polyIdeal_iff_exists_fin.mpr ⟨fun k ↦ MvPolynomial.C (b.repr gj k), ?_⟩
      simpa only [MvPolynomial.smul_eq_C_mul] using hrepr.symm
  obtain ⟨hF_ne, hF_ht⟩ := complexPolyIdeal_ne_top_and_height_eq_of_complexVarietyDim_eq hmn hdim
  have hCB : complexPolyIdeal B = complexPolyIdeal F :=
    complexPolyIdeal_eq_of_polyIdeal_eq (hIB.trans hId.symm)
  let BC : Fin r → MvPolynomial (Fin n) ℂ := fun k ↦ MvPolynomial.map (algebraMap ℝ ℂ) (B k)
  have hBC_span : Ideal.span (Set.range BC) = complexPolyIdeal F := by
    rw [← complexPolyIdeal_eq_span_range B, hCB]
  have hht_le : (complexPolyIdeal F).height ≤ (r : ℕ∞) := by
    classical
    let s : Finset (MvPolynomial (Fin n) ℂ) := Finset.univ.image BC
    let sSet : Set (MvPolynomial (Fin n) ℂ) := (s : Set (MvPolynomial (Fin n) ℂ))
    have hs_coe : sSet = Set.range BC := by
      simp [sSet, s]
    rw [← hBC_span, ← hs_coe]
    have hncard : (Ideal.span sSet).height ≤ (sSet.ncard : ℕ∞) :=
      Ideal.height_span_le_ncard_of_span_ne_top s.finite_toSet
        (by rw [hs_coe, hBC_span]; exact hF_ne)
    have hr_le : sSet.ncard ≤ r := by
      rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans_eq (Finset.card_fin r)
    exact hncard.trans (by exact_mod_cast hr_le)
  have hm_le_r : m ≤ r := by
    rw [hF_ht] at hht_le
    exact_mod_cast hht_le
  have hr_le_VF : r ≤ Module.finrank ℝ VF := Submodule.finrank_mono hVG_le_VF
  have hVF_eq_m : Module.finrank ℝ VF = m := by omega
  have hr_eq_VF : Module.finrank ℝ VG = Module.finrank ℝ VF := by omega
  exact ⟨(Submodule.eq_of_le_of_finrank_eq hVG_le_VF hr_eq_VF).symm, hVF_eq_m⟩

/-- If `m ≤ n` and `complexVarietyDim F = n - m`, then the generators `F : Fin m → ℝ[x]` are
`ℝ`-linearly independent. -/
theorem linearIndependent_of_complexVarietyDim_eq {n m : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hmn : m ≤ n)
    (hdim : complexVarietyDim F = ((n - m : ℕ) : WithBot ℕ∞)) :
    LinearIndependent ℝ F := by
  have hfin := (span_eq_of_subset_span_of_polyIdeal_eq hmn hdim
    (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) rfl).2
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact hfin.symm

/-- Under `m ≤ n`, `complexVarietyDim F = n - m`, `∀ j, G j ∈ Submodule.span ℝ (Set.range F)`,
and `polyIdeal F = polyIdeal G`, there exists a matrix `L : Matrix (Fin N) (Fin m) ℝ` of full
column rank `L.rank = m` (hence `m ≤ N`) such that `G j = ∑ i, L j i • F i` for all `j`. -/
theorem exists_matrix_rank_eq_of_subset_span_of_polyIdeal_eq {n m N : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hmn : m ≤ n)
    (hdim : complexVarietyDim F = ((n - m : ℕ) : WithBot ℕ∞))
    (hspan : ∀ j : Fin N, G j ∈ Submodule.span ℝ (Set.range F))
    (hId : polyIdeal F = polyIdeal G) :
    ∃ L : Matrix (Fin N) (Fin m) ℝ,
      L.rank = m ∧ m ≤ N ∧ ∀ j : Fin N, G j = ∑ i : Fin m, L j i • F i := by
  classical
  obtain ⟨hV_eq, hVF_dim⟩ := span_eq_of_subset_span_of_polyIdeal_eq hmn hdim hspan hId
  have hL_ex : ∀ j : Fin N, ∃ row : Fin m → ℝ, G j = ∑ i : Fin m, row i • F i := fun j ↦ by
    have hj := hspan j
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    obtain ⟨row, hrow⟩ := hj
    exact ⟨row, hrow.symm⟩
  choose L hL using hL_ex
  let M : Matrix (Fin N) (Fin m) ℝ := Matrix.of L
  have hM_eq : ∀ j : Fin N, G j = ∑ i : Fin m, M j i • F i := hL
  have hcomp :
      (Fintype.linearCombination ℝ F).comp Mᵀ.mulVecLin = Fintype.linearCombination ℝ G := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [hM_eq, Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]
  have hrange :
      Submodule.span ℝ (Set.range G) =
        Submodule.map (Fintype.linearCombination ℝ F) (LinearMap.range Mᵀ.mulVecLin) := by
    rw [← Fintype.range_linearCombination ℝ G, ← hcomp, LinearMap.range_comp]
  have hVG_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range G)) = m := hV_eq ▸ hVF_dim
  have hm_le_rank : m ≤ M.rank := by
    calc m = Module.finrank ℝ (Submodule.span ℝ (Set.range G)) := hVG_dim.symm
      _ = Module.finrank ℝ
            (Submodule.map (Fintype.linearCombination ℝ F) (LinearMap.range Mᵀ.mulVecLin)) := by
          rw [hrange]
      _ ≤ Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) :=
          Submodule.finrank_map_le _ _
      _ = Mᵀ.rank := rfl
      _ = M.rank := Matrix.rank_transpose M
  have hrank_le_m : M.rank ≤ m := Matrix.rank_le_width M
  have hrank_eq : M.rank = m := le_antisymm hrank_le_m hm_le_rank
  have hm_le_N : m ≤ N := hrank_eq ▸ Matrix.rank_le_height M
  exact ⟨M, hrank_eq, hm_le_N, hM_eq⟩

/-- If `m ≤ n`, `complexVarietyDim F = n - m`, every `G j` lies in the `ℝ`-linear span of `F`, and
`polyIdeal F = polyIdeal G`, then `spectrahedralShadow F x = spectrahedralShadow G x` for every
`x : Fin n → ℝ`. -/
theorem spectrahedralShadow_eq_of_subset_span {n m N : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hmn : m ≤ n)
    (hdim : complexVarietyDim F = ((n - m : ℕ) : WithBot ℕ∞))
    (hspan : ∀ j : Fin N, G j ∈ Submodule.span ℝ (Set.range F))
    (hId : polyIdeal F = polyIdeal G) (x : Fin n → ℝ) :
    spectrahedralShadow F x = spectrahedralShadow G x :=
  spectrahedralShadow_eq_of_span_eq
    (span_eq_of_subset_span_of_polyIdeal_eq hmn hdim hspan hId).1 x

/-- If `m ≤ n`, `complexVarietyDim F = n - m`, every `G j` is an `ℝ`-linear combination of `F`,
and `polyIdeal F = polyIdeal G`, then `sdpExactRegion F = sdpExactRegion G`. -/
theorem sdpExactRegion_eq_of_subset_span {n m N : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hmn : m ≤ n)
    (hdim : complexVarietyDim F = ((n - m : ℕ) : WithBot ℕ∞))
    (hspan : ∀ j : Fin N, G j ∈ Submodule.span ℝ (Set.range F))
    (hId : polyIdeal F = polyIdeal G) :
    sdpExactRegion F = sdpExactRegion G :=
  sdpExactRegion_eq_of_span_eq
    (span_eq_of_subset_span_of_polyIdeal_eq hmn hdim hspan hId).1

/-- Sharpness when the dimension hypothesis `complexVarietyDim F = n - m` is omitted: for
$n = 2, m = 2, N = 1$, $F = (x_1 - x_2, x_1^2 - x_2^2)$ and $G = (x_1 - x_2)$ lie in
$\mathbb{R}[x_1, x_2]_{\le 2}$, satisfy $G_j \in \mathrm{span}_{\mathbb{R}}(F)$ and
$\mathcal{I}(F) = \mathcal{I}(G)$, yet $\dim(\mathcal{V}_{\mathbb{C}}(F)) = 1 \ne 0$ and
$\mathcal{R}_F \ne \mathcal{R}_G$. -/
theorem sdpExactRegion_ne_of_subset_span_without_dim :
    let F : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2]
    let G : Fin 1 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0 - MvPolynomial.X 1]
    (∀ i : Fin 2, (F i).totalDegree ≤ 2) ∧
      (∀ j : Fin 1, (G j).totalDegree ≤ 2) ∧
      (∀ j : Fin 1, G j ∈ Submodule.span ℝ (Set.range F)) ∧
      polyIdeal F = polyIdeal G ∧
      complexVarietyDim F = 1 ∧
      sdpExactRegion F ≠ sdpExactRegion G := by
  intro F G
  have hF0 : F 0 = quadPoly 0 ![(1 / 2 : ℝ), -(1 / 2 : ℝ)] 0 := by
    rw [quadPoly_def]
    simp only [F, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.zero_apply, map_zero, zero_mul,
      add_zero, Finset.sum_const_zero, Matrix.cons_val_one]
    calc (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.X 1
      _ = MvPolynomial.C (2 * (1 / 2 : ℝ)) * MvPolynomial.X 0 +
            MvPolynomial.C (2 * -(1 / 2 : ℝ)) * MvPolynomial.X 1 := by
          have hpos : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
          have hneg : (2 * -(1 / 2 : ℝ)) = -1 := by norm_num
          rw [hpos, hneg, map_one, map_neg, map_one]
          ring
      _ = _ := by ring
  have hF1 : F 1 = quadPoly !![(1 : ℝ), 0; 0, -1] 0 0 := by
    rw [quadPoly_def]
    simp [F, Fin.sum_univ_two]
    ring
  have hF_deg : ∀ i : Fin 2, (F i).totalDegree ≤ 2 := by
    rw [Fin.forall_fin_two]
    exact ⟨hF0 ▸ totalDegree_quadPoly_le _ _ _, hF1 ▸ totalDegree_quadPoly_le _ _ _⟩
  have hG_deg : ∀ j : Fin 1, (G j).totalDegree ≤ 2 := fun j ↦ by
    fin_cases j
    change (F 0).totalDegree ≤ 2
    exact hF_deg 0
  have hspan : ∀ j : Fin 1, G j ∈ Submodule.span ℝ (Set.range F) := fun j ↦ by
    fin_cases j
    exact Submodule.subset_span ⟨0, rfl⟩
  have hId : polyIdeal F = polyIdeal G := by
    refine le_antisymm (polyIdeal_le_iff.mpr ?_) (polyIdeal_le_iff.mpr fun j ↦ ?_)
    · rw [Fin.forall_fin_two]
      refine ⟨mem_polyIdeal_iff_exists_fin.mpr ⟨![1], ?_⟩,
        mem_polyIdeal_iff_exists_fin.mpr ⟨![MvPolynomial.X 0 + MvPolynomial.X 1], ?_⟩⟩
      · simp [F, G]
      · simp only [Fin.sum_univ_one, F, G, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    · fin_cases j
      exact mem_polyIdeal_self F 0
  have hdim : complexVarietyDim F = 1 := by
    rw [complexVarietyDim_eq_of_polyIdeal_eq hId, complexVarietyDim_eq_ringKrullDim_quotient]
    let I : Ideal (MvPolynomial (Fin 2) ℂ) := complexPolyIdeal G
    have hI_eq :
        I = Ideal.span {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)} := by
      rw [show I = _ from complexPolyIdeal_eq_span_range G]
      have hrng : (Set.range fun j : Fin 1 ↦ MvPolynomial.map (algebraMap ℝ ℂ) (G j)) =
          {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)} := by
        ext p
        simp [G]
      rw [hrng]
    let ev : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0]
    let incl : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.rename fun _ ↦ 0
    have hdiff : ∀ p : MvPolynomial (Fin 2) ℂ, p - incl (ev p) ∈ I := by
      intro p
      rw [hI_eq]
      induction p using MvPolynomial.induction_on with
      | C a => simp [ev, incl]
      | add p q hp hq =>
        simpa only [map_add, add_sub_add_comm] using Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        revert i
        rw [Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · have h0 : p * MvPolynomial.X 0 - incl (ev (p * MvPolynomial.X 0)) =
              (p - incl (ev p)) * MvPolynomial.X 0 := by
            simp [ev, incl, sub_mul]
          rw [h0]
          exact Ideal.mul_mem_right _ _ hp
        · have h1 : p * MvPolynomial.X 1 - incl (ev (p * MvPolynomial.X 1)) =
              (p - incl (ev p)) * MvPolynomial.X 1 -
                incl (ev p) * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
            simp [ev, incl]
            ring
          rw [h1]
          exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hp)
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
    have hker : RingHom.ker ev.toRingHom = I := by
      refine le_antisymm (fun p hp ↦ ?_) ?_
      · have hp0 : ev p = 0 := RingHom.mem_ker.mp hp
        simpa [hp0] using hdiff p
      · rw [hI_eq, Ideal.span_le, Set.singleton_subset_iff]
        simp [ev]
    have hsurj : Function.Surjective ev.toRingHom := fun q ↦ by
      refine ⟨incl q, ?_⟩
      have hcomp : ev.comp incl = AlgHom.id ℂ (MvPolynomial (Fin 1) ℂ) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        simp [ev, incl]
      exact DFunLike.congr_fun hcomp q
    let e : (MvPolynomial (Fin 2) ℂ ⧸ I) ≃+* MvPolynomial (Fin 1) ℂ :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hne : sdpExactRegion F ≠ sdpExactRegion G := by
    let C : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm !![(0 : ℝ), 0; 0, 2]
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let A1 : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm !![(1 : ℝ), 0; 0, -1]
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    have hC_mat : C.toMatrix = !![(0 : ℝ), 0; 0, 2] :=
      Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
    have hA1_mat : A1.toMatrix = !![(1 : ℝ), 0; 0, -1] :=
      Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
    have hQF1 : (quadMatrix (F 1)).toMatrix = A1.toMatrix := by
      rw [hF1]
      exact congrArg Matrix.SymmFrobenius.toMatrix (quadMatrix_quadPoly A1 0 0)
    have hLF1 : quadLinear (F 1) = 0 := by
      rw [hF1, quadLinear_quadPoly]
    have hQG0 : (quadMatrix (G 0)).toMatrix = 0 := by
      change (quadMatrix (F 0)).toMatrix = 0
      rw [hF0]
      exact congrArg Matrix.SymmFrobenius.toMatrix
        (quadMatrix_quadPoly (0 : Matrix.SymmFrobenius (Fin 2)) _ 0)
    have hQF0 : (quadMatrix (F 0)).toMatrix = 0 := hQG0
    have hmemF : (C, (0 : Fin 2 → ℝ)) ∈ sdpExactRegion F := by
      rw [mem_sdpExactRegion_iff]
      refine ⟨0, ?_, ![0, -1], ?_, ?_⟩
      · rw [mem_realVariety_iff, Fin.forall_fin_two]
        simp [F]
      · have hH : lagrangianHessian F C ![0, -1] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j
          rw [lagrangianHessian_apply, Fin.sum_univ_two, hQF0, hQF1, hC_mat, hA1_mat]
          fin_cases i <;> fin_cases j <;> simp
          norm_num
        rw [hH]
        exact Matrix.PosDef.one
      · simp [Fin.sum_univ_two, hLF1]
    have hnotG : (C, (0 : Fin 2 → ℝ)) ∉ sdpExactRegion G := by
      rw [mem_sdpExactRegion_iff]
      rintro ⟨x, _, lam, hpos, _⟩
      have hH : lagrangianHessian G C lam = C.toMatrix := by
        ext i j
        rw [lagrangianHessian_apply, Fin.sum_univ_one, hQG0]
        simp
      rw [hH] at hpos
      have hd := hpos.diag_pos (i := 0)
      simp [hC_mat] at hd
    exact fun heq ↦ hnotG (heq ▸ hmemF)
  exact ⟨hF_deg, hG_deg, hspan, hId, hdim, hne⟩

end Proposition23

end Papers.arxiv_2211_05645
