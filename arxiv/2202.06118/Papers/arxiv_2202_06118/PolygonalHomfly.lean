module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stevens, "Knots, Braids, and Knot
   Invariants", arXiv:2202.06118 (v1), https://arxiv.org/abs/2202.06118. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.KnotTheory.Reidemeister.ReidemeisterTheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2202_06118.BraidsAndHecke

/-!
# Polygonal Links, Braid Closures, and the HOMFLY Polynomial in `ℝ³`

Bridge from polygonal links in `ℝ³` (via regular planar projections and Reidemeister's theorem) to
braid closures (`Papers.arxiv_2202_06118.BraidGroups`) and the HOMFLY polynomial
(`Papers.arxiv_2202_06118.BraidsAndHecke`), completing the polygonal-link formulations of
Theorem 2.14 (Alexander's theorem) and Definition 2.18 (HOMFLY invariant) from
Matthew Stevens, *Knots, Braids, and Knot Invariants*, `arXiv:2202.06118v1`
(`confusion.tex`, lines 785–792 and 841–858).

## Main declarations

- Section 2.3 (Alexander's theorem for polygonal links in `ℝ³`):
  `exists_polygonalLink_braidWord_closure`, `exists_polygonalLink_markovBraid_closure`.
- Section 2.4 (Polygonal-link HOMFLY invariant): `polygonalLinkHomfly`,
  `polygonalLinkHomfly_eq_of_regular`, `polygonalLinkHomfly_eq_of_linkEquiv`, and
  `polygonalLinkHomfly_rat_eq_of_linkEquiv`.

## Source correspondence

Correspondence with `confusion.tex` (`arXiv:2202.06118v1`):

- Section 2.3, Theorem 2.14 (`confusion.tex`, lines 785–791):
  `exists_polygonalLink_braidWord_closure`, `exists_polygonalLink_markovBraid_closure`.
- Section 2.4, Definition 2.18 (`confusion.tex`, lines 841–858): `polygonalLinkHomfly`,
  `polygonalLinkHomfly_eq_of_regular`, `polygonalLinkHomfly_eq_of_linkEquiv`,
  `polygonalLinkHomfly_rat_eq_of_linkEquiv`.

## Formalization notes

- As noted in `Papers.arxiv_2202_06118.BraidsAndHecke`, `polygonalLinkHomfly` descends the
  writhe-corrected invariant `paperHomfly` (with factor `(-a)^{w(B)}`, rather than the literal
  `(-a)^{-w(B)}` of Definition 2.18 in `confusion.tex`, line 851) via Reidemeister's, Alexander's,
  and Markov's theorems to a combinatorial link invariant (`polygonalLinkHomfly_eq_of_linkEquiv`,
  `polygonalLinkHomfly_rat_eq_of_linkEquiv`).
-/

public noncomputable section

namespace Papers.arxiv_2202_06118

/-- **Alexander's theorem** (Theorem 2.14) for polygonal links in `ℝ³`: every nonzero regular
projection of an `m`-component polygonal link has an oriented PD-code Reidemeister equivalent to
the closure of some braid word. -/
theorem exists_polygonalLink_braidWord_closure {m : ℕ}
    (L : KnotTheory.PolygonalLink ℝ (EuclideanSpace ℝ (Fin 3)) m)
    (p₀ d : EuclideanSpace ℝ (Fin 3)) (hd : d ≠ 0)
    (hπ : KnotTheory.IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ (n : ℕ) (w : TauCeti.BraidWord n),
      TauCeti.OrientedPDCode.ReidemeisterEquiv
        (L.toOrientedPDCode p₀ d hπ b) (braidWordClosure w) :=
  exists_reidemeisterEquiv_braidWord_closure _
    (KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode L p₀ d hd hπ b)

/-- Every nonempty (`m + 1`-component) polygonal link in `ℝ³` has an oriented regular-diagram
PD-code Reidemeister equivalent to the closure of a `TauCeti.MarkovBraid`. -/
theorem exists_polygonalLink_markovBraid_closure {m : ℕ}
    (L : KnotTheory.PolygonalLink ℝ (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (p₀ d : EuclideanSpace ℝ (Fin 3)) (hd : d ≠ 0)
    (hπ : KnotTheory.IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d))
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ (β : TauCeti.MarkovBraid) (w : TauCeti.BraidWord (β.predStrands + 1)),
      w.toBraid = β.braid ∧
        TauCeti.OrientedPDCode.ReidemeisterEquiv
          (L.toOrientedPDCode p₀ d hπ b) (braidWordClosure w) := by
  refine exists_reidemeisterEquiv_markovBraid_closure _
    (KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode L p₀ d hd hπ b) ?_
  rw [L.toOrientedPDCode_componentCount]
  exact Nat.succ_pos m

/-- The HOMFLY invariant descended to nonempty (`m + 1`-component) polygonal links in `ℝ³` via
regular planar projection, Reidemeister's theorem, Alexander's theorem, and Markov's theorem. -/
def polygonalLinkHomfly {K : Type*} [Field K] (q a : Kˣ) {m : ℕ}
    (L : KnotTheory.PolygonalLink ℝ (EuclideanSpace ℝ (Fin 3)) (m + 1)) : K :=
  let hex := KnotTheory.exists_regular_projection_direction finrank_euclideanSpace_fin L
    (0 : EuclideanSpace ℝ (Fin 3))
  linkHomfly q a
    (L.toOrientedPDCode 0 hex.choose hex.choose_spec.2
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
    (KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode L 0 hex.choose hex.choose_spec.1
      hex.choose_spec.2 (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
    (by
      rw [L.toOrientedPDCode_componentCount]
      exact Nat.succ_pos m)

/-- On any nonzero regular projection of an `(m + 1)`-component polygonal link in `ℝ³`,
`polygonalLinkHomfly` agrees with `linkHomfly` of its oriented PD-code. -/
theorem polygonalLinkHomfly_eq_of_regular {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) {m : ℕ}
    (L : KnotTheory.PolygonalLink ℝ (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (p₀ d : EuclideanSpace ℝ (Fin 3)) (hd : d ≠ 0)
    (hπ : KnotTheory.IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) :
    polygonalLinkHomfly q a L =
      linkHomfly q a
        (L.toOrientedPDCode p₀ d hπ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
        (KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode L p₀ d hd hπ
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
        (by
          rw [L.toOrientedPDCode_componentCount]
          exact Nat.succ_pos m) := by
  let hex := KnotTheory.exists_regular_projection_direction finrank_euclideanSpace_fin L
    (0 : EuclideanSpace ℝ (Fin 3))
  exact linkHomfly_eq_of_reidemeisterEquiv q a hq ha _ _ _ _
    (L.reidemeisterEquiv_toOrientedPDCode_congr 0 hex.choose hex.choose_spec.1 hex.choose_spec.2
      p₀ d hd hπ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)

/-- Equivalent `(m + 1)`-component polygonal links in `ℝ³` have the same `polygonalLinkHomfly`
invariant whenever `1 - q² ≠ 0` and `1 - a² ≠ 0`. -/
theorem polygonalLinkHomfly_eq_of_linkEquiv {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) {m : ℕ}
    {L₁ L₂ : KnotTheory.PolygonalLink ℝ (EuclideanSpace ℝ (Fin 3)) (m + 1)}
    (h : KnotTheory.LinkEquiv L₁ L₂) :
    polygonalLinkHomfly q a L₁ = polygonalLinkHomfly q a L₂ := by
  let hex₁ := KnotTheory.exists_regular_projection_direction finrank_euclideanSpace_fin L₁
    (0 : EuclideanSpace ℝ (Fin 3))
  let hex₂ := KnotTheory.exists_regular_projection_direction finrank_euclideanSpace_fin L₂
    (0 : EuclideanSpace ℝ (Fin 3))
  exact linkHomfly_eq_of_reidemeisterEquiv q a hq ha _ _ _ _
    (KnotTheory.reidemeisterEquiv_toOrientedPDCode_of_linkEquiv h 0 hex₁.choose hex₁.choose_spec.1
      hex₁.choose_spec.2 0 hex₂.choose hex₂.choose_spec.1 hex₂.choose_spec.2
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)

/-- Over `RationalFuncQA = ℚ(q, a)`, `polygonalLinkHomfly ratQ ratA` is unconditionally invariant
under combinatorial link equivalence. -/
theorem polygonalLinkHomfly_rat_eq_of_linkEquiv {m : ℕ}
    {L₁ L₂ : KnotTheory.PolygonalLink ℝ (EuclideanSpace ℝ (Fin 3)) (m + 1)}
    (h : KnotTheory.LinkEquiv L₁ L₂) :
    polygonalLinkHomfly ratQ ratA L₁ = polygonalLinkHomfly ratQ ratA L₂ :=
  polygonalLinkHomfly_eq_of_linkEquiv ratQ ratA
    one_sub_ratQ_sq_ne_zero one_sub_ratA_sq_ne_zero h

end Papers.arxiv_2202_06118
