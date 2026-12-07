module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
public import PaperLib.RingTheory.CoreInverse.PseudoCore
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import Papers.arxiv_2209_10124.Basic

/-!
# C*-Algebraic and Hilbert-Space Equivalence of Drazin and Pseudo-Core Invertibility

Formalizes under standard Lean axioms the C\*-algebraic Kaplansky orthogonalization bridge showing
that in any unital complex `CStarAlgebra` equipped with `[PartialOrder A]` and
`[StarOrderedRing A]` — and in particular in the operator algebra `H →L[ℂ] H` of bounded linear
operators on a complex Hilbert space `H` — an element is pseudo-core invertible if and only if it
is Drazin invertible (and core invertible if and only if it is group invertible), and hence
pseudo-core invertibility is invariant under adjoints.

## Main declarations

- `Papers.arxiv_2209_10124.isDrazinInvertible_star_iff`,
  `Papers.arxiv_2209_10124.drazinInverse_star`,
  `Papers.arxiv_2209_10124.drazinSpectralIdempotent_star`: `*`-involution invariance of Drazin
  invertibility in any unital `StarRing`.
- `Papers.arxiv_2209_10124.isOneThreeInvertible_of_isGroupInvertible_cstar`: in a unital complex
  `CStarAlgebra` with `[PartialOrder A] [StarOrderedRing A]`, every group-invertible element `a`
  admits a `{1,3}`-inverse `d * kaplanskyOrthogonalize (a * d)`.
- `Papers.arxiv_2209_10124.isDrazinInvertible_iff_isPseudoCoreInvertible_cstar`,
  `Papers.arxiv_2209_10124.isGroupInvertible_iff_isCoreInvertible_cstar`,
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_star_iff_cstar`: C\*-algebraic equivalences.
- `Papers.arxiv_2209_10124.isDrazinInvertible_iff_isPseudoCoreInvertible`,
  `Papers.arxiv_2209_10124.isGroupInvertible_iff_isCoreInvertible`,
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_adjoint_iff`,
  `Papers.arxiv_2209_10124.drazinInverse_adjoint`,
  `Papers.arxiv_2209_10124.posDrazinIndex_adjoint`,
  `Papers.arxiv_2209_10124.drazinSpectralIdempotent_adjoint`: Hilbert-space specializations for
  Section 4 of `arXiv:2209.10124v1`.

## Source correspondence

- Supports the Section 4 adjoint duality (`main.tex`, line 497) and block-operator reductions in
  `main.tex` (lines 443–657).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing CStarAlgebra ContinuousLinearMap

section StarDrazin

variable {A : Type*} [Ring A] [StarRing A]

/-- If `x` is an index-`k` Drazin inverse of `a`, then `star x` is an index-`k` Drazin inverse of
`star a`. -/
theorem isDrazinInverseOf_star {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    IsDrazinInverseOf (star a) (star x) k := by
  have hc : Commute (star a) (star x) := by
    change star a * star x = star x * star a
    rw [← star_mul x a, ← star_mul a x, h.1.eq]
  refine ⟨hc, ?_, ?_⟩
  · simpa only [star_mul, mul_assoc] using congrArg star h.2.1
  · have hs := congrArg star h.2.2
    rw [star_mul, star_mul, star_pow] at hs
    calc (star a) ^ k * star x * star a
        = (star x * (star a) ^ k) * star a := by rw [(hc.pow_left k).eq]
      _ = star x * ((star a) ^ k * star a) := mul_assoc _ _ _
      _ = star x * (star a * (star a) ^ k) := by rw [← pow_succ, pow_succ']
      _ = (star x * star a) * (star a) ^ k := (mul_assoc _ _ _).symm
      _ = star a * (star x * (star a) ^ k) := by rw [hc.symm.eq, mul_assoc]
      _ = (star a) ^ k := hs

/-- In any unital `StarRing`, `star a` is Drazin invertible if and only if `a` is Drazin
invertible. -/
theorem isDrazinInvertible_star_iff {a : A} :
    IsDrazinInvertible (star a) ↔ IsDrazinInvertible a :=
  ⟨fun ⟨y, k, hy⟩ ↦ ⟨star y, k, by simpa only [star_star] using isDrazinInverseOf_star hy⟩,
    fun ⟨x, k, hx⟩ ↦ ⟨star x, k, isDrazinInverseOf_star hx⟩⟩

/-- In any unital `StarRing`, `drazinInverse (star a) = star (drazinInverse a)`. -/
theorem drazinInverse_star (a : A) : drazinInverse (star a) = star (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · exact (isDrazinInverseOf_star ha.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hsa : ¬ IsDrazinInvertible (star a) := mt isDrazinInvertible_star_iff.mp ha
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hsa,
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha, star_zero]

/-- In any unital `StarRing`,
`drazinSpectralIdempotent (star a) = star (drazinSpectralIdempotent a)`. -/
theorem drazinSpectralIdempotent_star (a : A) :
    drazinSpectralIdempotent (star a) = star (drazinSpectralIdempotent a) := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, drazinInverse_star,
    (commute_drazinInverse a).eq, star_sub, star_one, star_mul]

end StarDrazin

section CStarBridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- In a unital complex `CStarAlgebra`, every group-invertible element `a` admits a `{1,3}`-inverse
`d * kaplanskyOrthogonalize (a * d)` constructed from Kaplansky orthogonalization of `a * d`. -/
theorem isOneThreeInvertible_of_isGroupInvertible_cstar {a : A} (ha : IsGroupInvertible a) :
    IsOneThreeInvertible a := by
  obtain ⟨d, hd⟩ := ha
  have had_idem : IsIdempotentElem (a * d) := isIdempotentElem_mul_of_mul_self hd.mul_self
  set p := kaplanskyOrthogonalize (a * d)
  have hp_proj : IsStarProjection p := isStarProjection_kaplanskyOrthogonalize had_idem
  have hpe : p * (a * d) = a * d := kaplanskyOrthogonalize_mul_self had_idem
  have hep : (a * d) * p = p := mul_kaplanskyOrthogonalize had_idem
  refine ⟨d * p, isOneThreeInverse_iff.mpr ⟨?_, ?_⟩⟩
  · have hada : a * d * a = a := by simpa using hd.pow_mul_self
    calc a * (d * p) * a = ((a * d) * p) * a := by rw [← mul_assoc a d p]
      _ = p * a := by rw [hep]
      _ = p * (a * d * a) := by nth_rw 1 [← hada]
      _ = (p * (a * d)) * a := by rw [← mul_assoc p]
      _ = (a * d) * a := by rw [hpe]
      _ = a := hada
  · rw [← mul_assoc, hep]
    exact hp_proj.isSelfAdjoint.star_eq

/-- In a unital complex `CStarAlgebra` with `[PartialOrder A] [StarOrderedRing A]`, an element `a`
is group invertible if and only if it is core invertible. -/
theorem isGroupInvertible_iff_isCoreInvertible_cstar {a : A} :
    IsGroupInvertible a ↔ IsCoreInvertible a := by
  rw [isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible]
  exact ⟨fun ha ↦ ⟨ha, isOneThreeInvertible_of_isGroupInvertible_cstar ha⟩, fun h ↦ h.1⟩

/-- In a unital complex `CStarAlgebra` with `[PartialOrder A] [StarOrderedRing A]`, an element `a`
is Drazin invertible if and only if it is pseudo-core invertible. -/
theorem isDrazinInvertible_iff_isPseudoCoreInvertible_cstar {a : A} :
    IsDrazinInvertible a ↔ IsPseudoCoreInvertible a := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ha.isDrazinInvertible⟩
  set m := posDrazinIndex a
  have hspec := ha.isDrazinInverseOf_posDrazinIndex
  have hpow := hspec.pow m
  have hg : IsGroupInvertible (a ^ m) := by
    refine ⟨drazinInverse a ^ m, ?_⟩
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨hpow.1, hpow.2.1, ?_⟩
    calc a ^ m * drazinInverse a ^ m * a ^ m
        = drazinInverse a ^ m * (a ^ m * a ^ m) := by rw [hpow.1.eq, mul_assoc]
      _ = drazinInverse a ^ m * a ^ (m + m) := by rw [← pow_add]
      _ = a ^ m := hspec.pow_mul_pow_add_eq m
  have h13 : IsOneThreeInvertible (a ^ m) := isOneThreeInvertible_of_isGroupInvertible_cstar hg
  have h12 : IsPseudoCoreInvertible a ↔
      IsDrazinInvertible a ∧ IsOneThreeInvertible (a ^ posDrazinIndex a) :=
    (isPseudoCoreInvertible_tfae a).out 1 2
  exact h12.mpr ⟨ha, h13⟩

/-- In a unital complex `CStarAlgebra` with `[PartialOrder A] [StarOrderedRing A]`, pseudo-core
invertibility is preserved under the `*`-involution. -/
theorem isPseudoCoreInvertible_star_iff_cstar {a : A} :
    IsPseudoCoreInvertible (star a) ↔ IsPseudoCoreInvertible a := by
  rw [← isDrazinInvertible_iff_isPseudoCoreInvertible_cstar,
    ← isDrazinInvertible_iff_isPseudoCoreInvertible_cstar]
  exact isDrazinInvertible_star_iff

end CStarBridge

section HilbertSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On any complex Hilbert space `H`, `T : H →L[ℂ] H` is Drazin invertible if and only if it is
pseudo-core invertible. -/
theorem isDrazinInvertible_iff_isPseudoCoreInvertible {T : H →L[ℂ] H} :
    IsDrazinInvertible T ↔ IsPseudoCoreInvertible T :=
  isDrazinInvertible_iff_isPseudoCoreInvertible_cstar

/-- On any complex Hilbert space `H`, `T : H →L[ℂ] H` is group invertible if and only if it is
core invertible. -/
theorem isGroupInvertible_iff_isCoreInvertible {T : H →L[ℂ] H} :
    IsGroupInvertible T ↔ IsCoreInvertible T :=
  isGroupInvertible_iff_isCoreInvertible_cstar

/-- On any complex Hilbert space `H`, `T.adjoint` is pseudo-core invertible if and only if `T` is
pseudo-core invertible. -/
theorem isPseudoCoreInvertible_adjoint_iff {T : H →L[ℂ] H} :
    IsPseudoCoreInvertible T.adjoint ↔ IsPseudoCoreInvertible T := by
  simpa only [← star_eq_adjoint] using isPseudoCoreInvertible_star_iff_cstar (a := T)

/-- On any complex Hilbert space `H`, `drazinInverse T.adjoint = (drazinInverse T).adjoint`. -/
theorem drazinInverse_adjoint (T : H →L[ℂ] H) :
    drazinInverse T.adjoint = (drazinInverse T).adjoint := by
  simpa only [← star_eq_adjoint] using drazinInverse_star T

/-- On any complex Hilbert space `H`, `posDrazinIndex T.adjoint = posDrazinIndex T`. -/
theorem posDrazinIndex_adjoint (T : H →L[ℂ] H) :
    posDrazinIndex T.adjoint = posDrazinIndex T := by
  simpa only [← star_eq_adjoint] using posDrazinIndex_star T

/-- On any complex Hilbert space `H`,
`drazinSpectralIdempotent T.adjoint = (drazinSpectralIdempotent T).adjoint`. -/
theorem drazinSpectralIdempotent_adjoint (T : H →L[ℂ] H) :
    drazinSpectralIdempotent T.adjoint = (drazinSpectralIdempotent T).adjoint := by
  simpa only [← star_eq_adjoint] using drazinSpectralIdempotent_star T

end HilbertSpecializations

end Papers.arxiv_2209_10124
