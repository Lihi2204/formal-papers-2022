module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v3), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.AnomalySystem
public import Papers.arxiv_2205_03428.ConcreteReps
public import Papers.arxiv_2205_03428.AdjointRep
public import Papers.arxiv_2205_03428.TwoFlavor
public import Papers.arxiv_2205_03428.ThreeFlavor
public import Papers.arxiv_2205_03428.ThreeFlavorRuling
public import Papers.arxiv_2205_03428.GeneralFlavor
public import Papers.arxiv_2205_03428.PointsAtInfinity
public import Papers.arxiv_2205_03428.Hypercharge
public import Papers.arxiv_2205_03428.CompositeAxion
public import Papers.arxiv_2205_03428.GeneralQuality
public import Papers.arxiv_2205_03428.Table3Models
public import Papers.arxiv_2205_03428.Errata

/-!
# Integer Solutions to the Anomaly Equations for a Class of Chiral Gauge Theories

Complete Lean 4 formalization of Alessandro Podo and Filippo Revello, *"Integer solutions to the
anomaly equations for a class of chiral gauge theories"*, `arXiv:2205.03428v3`
(`https://arxiv.org/abs/2205.03428`), published in *Physical Review D* 106 (2022) 116020
(`https://doi.org/10.1103/PhysRevD.106.116020`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module overview and source correspondence

- `AnomalySystem`: Section 2 — compact semisimple unitary representations (`UnitaryRep`), invariant
  quadratic/cubic traces (`quadTrace`, `cubicTrace`), Dynkin index (`HasDynkinIndex`), tracelessness
  (`trace_rep_eq_zero_of_isSemisimple`), `ChiralMultiplet`, and equivalence between full local gauge
  plus gravitational anomaly cancellation and the Diophantine system `IsAnomalyCancelled`.
- `ConcreteReps` & `AdjointRep`: exterior-square `Λ²(N)`, symmetric-square `Sym²(N)`, and adjoint
  `adj(N)` unitary representations of `𝔰𝔲(N)` with dimensions and Dynkin indices relative to
  `suFundTraceForm N` (`T = N - 2`, `N + 2`, `2N`).
- `TwoFlavor`: Section 3.1 (`n_f = 2`) — linear compatibility, equal-dimension vectorlike
  classification, distinct-dimension conic reduction, and complete `gcd`-normalized rational secant
  parametrization (`twoFlavor_classification`).
- `ThreeFlavor` & `ThreeFlavorRuling`: Section 3.2 (`n_f = 3` nondegenerate) — Dynkin determinants
  `dynkinDet`, quadric reduction, affine secant parametrization away from the tangent plane, ruling
  lines inside the tangent plane, and complete chiral classification
  (`threeFlavorNondegen_chiral_completeness`).
- `GeneralFlavor`: Section 3.2.2 & Section 3.3 (`n_f = 3` degenerate and arbitrary `ν = n_f`) —
  singular cubic double-point secant and ruling-line parametrizations with joint completeness
  (`general_param_completeness`).
- `PointsAtInfinity`: Section 3.2.1 (`W = 0`) — Mordell Ch. 7, Theorem 5 (`mordell_conic_bounded`)
  with finite-step decidability (`hasNontrivialInfinityPoint_eq_true_iff`) — and Appendix A
  (`SU(3)` `(3, 6, 1)` impossibility, `SU(4)` `(4, 1, 6)` infinite family, `SU(5)` `(10, 5, 24)`
  impossibility via 13-adic and 2-adic infinite descent).
- `Hypercharge`: Section 4 — mixed hypercharge anomaly cancellation (`U(1)_Y × [U(1)]²` and
  `U(1) × [U(1)_Y]²`), `n_f = 2` uniqueness, and `n_f = 3` determinant/quadratic reduction and
  exact reduced discriminant squareness criterion (`hypercharge_threeFlavor_disc_iff`).
- `CompositeAxion`, `GeneralQuality`, & `Table3Models`: Section 5 — single-insertion and generic
  Peccei–Quinn violating operators, nonlocal effective dimension bounds, Table 2 (all 11 models with
  unitary representations), Table 3 (all 7 models with unitary representations), constructive
  maximal-quality existence for every `ν ≥ 3` (`exists_max_quality_with_single_insertion_bound`),
  and the dimension-18 `SU(5)_GUT` `(1, 10, 15)` theorem (`su5_1_10_15_exists_quality_18`).
- `Errata`: compiling genuine-representation counterexamples and sharp repairs for Section 3.2.1,
  Sections 3.2.2 & 3.3, Section 4.2 eq. (46), Section 5.1 Table 2 `(k/ℓ)_min`, and Section 5.2
  eqs. (710)–(725), (744). See `Papers/arxiv_2205_03428/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2205_03428

end Papers.arxiv_2205_03428
