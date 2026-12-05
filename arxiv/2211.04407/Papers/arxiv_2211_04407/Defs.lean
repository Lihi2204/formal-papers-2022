module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.MultivariateLaplace.CompactInteriorMin
public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.Geometry.Convex.ChebyshevCenter
public import PaperLib.Geometry.Finsler.Basic
public import PaperLib.Probability.LargeDeviations.Cramer
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multiple Packing in Euclidean Space: Definitions, Preliminaries, and Open Questions

This module formalizes the foundational definitions, preliminary analytic and probabilistic bridges,
and open questions of Yihan Zhang and Shashank Vatedka, *Multiple Packing: Lower Bounds via
Infinite Constellations* (`arXiv:2211.04407`,
`multipack-ppp-journal-mod2.tex`).

## Mathematical overview

1. **Preliminaries**:
   - Change of variables for injective $C^1$ maps on open subsets of $\mathbb{R}^n$ expressed via
     `FinslerGeometry.jacobianMatrix`.
   - Multivariate Laplace's method at a nondegenerate interior minimum expressed via
     `TauCeti.hessianMatrix`, together with sharp counterexamples to the
     literal preliminary statement when global tail gap or continuity of $g$ at $t^*$ is omitted.
   - Univariate Cramér large deviation bounds for `Fin n`-indexed i.i.d. sums.
2. **Multiple packings, radii, rates, and capacities**:
   - Admissible centrally symmetric compact connected gauges $B \subseteq \mathbb{R}^n$ with
     nonempty interior (`IsAdmissibleGauge`), canonical cube and ball gauges (`cubeGauge`,
     `ballGauge`), normalized logarithmic density (`packingRate`, `cubePackingRate`,
     `ballPackingRate`), and proof that non-convex admissible gauges in $\mathbb{R}^2$ need not
     contain $0$ (`exists_isAdmissibleGauge_zero_notMem`).
   - List centroid (`listCentroid`), squared Chebyshev radius (`listChebyshevRadSq`, bridged to
     `Metric.seminormChebyshevRadius` and `Metric.circumcenter`), and average squared radius
     (`listAvgRadSq`) on `Fin L → EuclideanSpace ℝ (Fin n)`, permutation invariance, `Finset`
     liftings (`finsetChebyshevRadSq`, `finsetAvgRadSq`), and code-level minimum radii
     (`codeChebyshevRadSq`, `codeAvgRadSq` in `ℝ≥0∞`).
   - Standard and average-radius $(N, L - 1)$-multiple packings (`IsMultiplePacking`,
     `IsAvgRadMultiplePacking`), equivalences with empty $L$-fold ball intersections and minimum
     subset/code radius (`\eqref{eqn:packing-ball-repeat}`, `\eqref{eqn:packing-ball-alternative}`),
     an infinite-code counterexample to line 870 (`exists_isMultiplePacking_codeChebyshevRadSq_eq`),
     capacities `listDecodingCapacity` ($C_{L-1}(N)$) and `avgRadListDecodingCapacity`
     ($\overline{C}_{L-1}(N)$), optimal normalized radii at rate $R$ (`optChebyshevRadSq`,
     `optAvgRadSq`), and large-$L$ capacities `largeListCapacity` ($C_{\mathrm{LD}}(N)$) and
     `avgRadLargeListCapacity` ($\overline{C}_{\mathrm{LD}}(N)$).

## Main declarations

- `Papers.arxiv_2211_04407.integral_image_eq_integral_abs_det_jacobian`
- `Papers.arxiv_2211_04407.isEquivalent_laplace_interior_min`
- `Papers.arxiv_2211_04407.limsup_empiricalMean_fin_isClosed_le`,
  `Papers.arxiv_2211_04407.le_liminf_empiricalMean_fin_isOpen`
- `Papers.arxiv_2211_04407.IsAdmissibleGauge`, `Papers.arxiv_2211_04407.cubeGauge`,
  `Papers.arxiv_2211_04407.ballGauge`, `Papers.arxiv_2211_04407.packingRate`,
  `Papers.arxiv_2211_04407.cubePackingRate`, `Papers.arxiv_2211_04407.ballPackingRate`
- `Papers.arxiv_2211_04407.listCentroid`, `Papers.arxiv_2211_04407.listChebyshevRadSq`,
  `Papers.arxiv_2211_04407.listAvgRadSq`, `Papers.arxiv_2211_04407.finsetChebyshevRadSq`,
  `Papers.arxiv_2211_04407.finsetAvgRadSq`, `Papers.arxiv_2211_04407.codeChebyshevRadSq`,
  `Papers.arxiv_2211_04407.codeAvgRadSq`
- `Papers.arxiv_2211_04407.IsMultiplePacking`,
  `Papers.arxiv_2211_04407.IsAvgRadMultiplePacking`,
  `Papers.arxiv_2211_04407.exists_isMultiplePacking_codeChebyshevRadSq_eq`,
  `Papers.arxiv_2211_04407.listDecodingCapacity`,
  `Papers.arxiv_2211_04407.avgRadListDecodingCapacity`,
  `Papers.arxiv_2211_04407.optChebyshevRadSq`, `Papers.arxiv_2211_04407.optAvgRadSq`,
  `Papers.arxiv_2211_04407.largeListCapacity`,
  `Papers.arxiv_2211_04407.avgRadLargeListCapacity`

## Source correspondence

- : `integral_image_eq_integral_abs_det_jacobian`
  (via `FinslerGeometry.jacobianMatrix`)
- : `isEquivalent_laplace_interior_min` (via `TauCeti.hessianMatrix`),
  `not_integrableOn_laplace_univ_without_gap`, `not_isEquivalent_laplace_discontinuous_amplitude`
- : `limsup_empiricalMean_fin_isClosed_le`,
  `le_liminf_empiricalMean_fin_isOpen`, `cramerRate_eq_cramerRatePos_of_ge_mean`,
  `cramerRate_eq_cramerRateNeg_of_le_mean`
- , `\eqref{eqn:intro-rate-unbdd}`,
  `\eqref{eqn:packing-ball-repeat}`, `\eqref{eqn:density-unbounded}`,
  `\eqref{eqn:packing-ball-alternative}`:
  `IsAdmissibleGauge`, `IsMultiplePacking`, `packingRate`, `cubePackingRate`, `ballPackingRate`,
  `exists_isAdmissibleGauge_zero_notMem`, `isMultiplePacking_iff_iInter_closedBall_empty`,
  `isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt`,
  `isMultiplePacking_iff_lt_codeChebyshevRadSq`, `exists_isMultiplePacking_codeChebyshevRadSq_eq`
-  (`\eqref{eqn:cheb-rad}`, `\eqref{eqn:avg-rad}`):
  `listCentroid`, `listChebyshevRadSq`, `listAvgRadSq`
-  (`\eqref{eqn:rad-code}`, `\eqref{eqn:avgrad-code}`):
  `finsetChebyshevRadSq`, `finsetAvgRadSq`, `codeChebyshevRadSq`, `codeAvgRadSq`
- : `IsAvgRadMultiplePacking`,
  `avgRadListDecodingCapacity`, `listDecodingCapacity`, `optAvgRadSq`, `optChebyshevRadSq`,
  `largeListCapacity`, `avgRadLargeListCapacity`, `IsAvgRadMultiplePacking.isMultiplePacking`,
  `avgRadListDecodingCapacity_le_listDecodingCapacity`

## Formalization Notes

- Preliminary Theorem  (lines 579–592) omits compactness/tail-gap of $\mathcal{A}$
  and continuity of $g$ at $\vec{t}^*$ with $g(\vec{t}^*) > 0$ (stating only that $g(\vec{t})$ is
  positive). Counterexamples `not_integrableOn_laplace_univ_without_gap` and
  `not_isEquivalent_laplace_discontinuous_amplitude` and the sharp repaired theorem
  `isEquivalent_laplace_interior_min` are recorded in `README.md#formalization-notes`.
- Definition  (lines 766–770) allows any centrally symmetric
  connected compact $B$ with nonempty interior without convexity (which permits $0 \notin B$, e.g.
  the Euclidean annulus $\overline{B}(0, 2) \setminus B(0, 1)$ in $\mathbb{R}^2$, proved in
  `exists_isAdmissibleGauge_zero_notMem`); we formalize both the general gauge-parameterized
  `packingRate n B C` and the canonical `cubePackingRate n C` (`\eqref{eqn:intro-rate-unbdd}`) and
  `ballPackingRate n C`.
- Line 870 asserts that `(N, L - 1)`-multiple packing is equivalent to `rad_L^2(C) > nN` for
  arbitrary codes $C \subseteq \mathbb{R}^n$. For infinite codes, `codeChebyshevRadSq` is an
  infimum rather than an attained minimum, so `IsMultiplePacking n N 2 C` can hold with
  `codeChebyshevRadSq n 2 C = ENNReal.ofReal (n * N)`
  (`exists_isMultiplePacking_codeChebyshevRadSq_eq`); sharp repaired equivalences hold for
  finite codes (`isMultiplePacking_iff_lt_codeChebyshevRadSq_of_finite`) and via universal
  $L$-subset bounds (`isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt`).
- Definition  (lines 865 & 874) omits the $1/n$
  blocklength normalization inside $\overline{\mathrm{rad}}_L^2(R)$ and $\mathrm{rad}_L^2(R)$
  needed for the capacity–radius equivalence stated on line 888 (`optAvgRadSq` and
  `optChebyshevRadSq` divide by $n$; documented with disproof in `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Asymptotics Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory

/-! ### 1. Preliminaries: Jacobian Change of Variables, Laplace's Method, and Cramér's Theorem -/

section Preliminaries

private lemma det_finslerJacobianMatrix {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    (FinslerGeometry.jacobianMatrix φ u).det = (fderiv ℝ φ u).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : FinslerGeometry.jacobianMatrix φ u =
      LinearMap.toMatrix b b (fderiv ℝ φ u).toLinearMap := by
    ext i j
    simp only [FinslerGeometry.jacobianMatrix_apply, LinearMap.toMatrix_apply, b]
    change fderiv ℝ φ u (EuclideanSpace.single j 1) i =
      (EuclideanSpace.basisFun (Fin n) ℝ).repr
        (fderiv ℝ φ u ((EuclideanSpace.basisFun (Fin n) ℝ) j)) i
    simp [EuclideanSpace.basisFun_apply]
  rw [hmat, LinearMap.det_toMatrix]

/-- **Change of variables formula.**
For an open set $U \subseteq \mathbb{R}^n$, an injective $C^1$ map $\phi : U \to \mathbb{R}^n$, and
any $f : \mathbb{R}^n \to \mathbb{R}$ (including every continuous compactly supported function on
$\phi(U)$, without requiring nonvanishing Jacobian determinant thanks to Mathlib's Sard/Lusin-type
Jacobian theorem), expressed using `FinslerGeometry.jacobianMatrix`:
$$\int_{\phi(U)} f(v)\,\mathrm{d}v =
  \int_U f(\phi(u))\,|\det(\nabla\phi(u))|\,\mathrm{d}u.$$ -/
theorem integral_image_eq_integral_abs_det_jacobian {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_c1 : ContDiffOn ℝ 1 φ U) (hφ_inj : InjOn φ U)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ v in φ '' U, f v =
      ∫ u in U, f (φ u) * |(FinslerGeometry.jacobianMatrix φ u).det| := by
  have hdiff : ∀ u ∈ U, HasFDerivWithinAt φ (fderiv ℝ φ u) U u := fun u hu ↦
    ((hφ_c1.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet
    hdiff hφ_inj f]
  refine setIntegral_congr_fun hU.measurableSet fun u _ ↦ ?_
  rw [det_finslerJacobianMatrix, smul_eq_mul, mul_comm]

/-- **Multivariate Laplace's method (, repaired on compact domains).**
Let $A \subseteq \mathbb{R}^d$ ($d \ge 1$) be compact, let $t^* \in \mathrm{int}(A)$ be the strict
global minimizer of a continuous function $f : \mathbb{R}^d \to \mathbb{R}$ on $A$ such that $f$ is
$C^2$ at $t^*$ with positive-definite `TauCeti.hessianMatrix`, and let
$g : \mathbb{R}^d \to \mathbb{R}$ be integrable on $A$, continuous at $t^*$, and strictly positive
at $t^*$. Then
$$\int_A g(t)\,\mathrm{e}^{-M f(t)}\,\mathrm{d}t \sim
  \mathrm{e}^{-M f(t^*)} \left(\frac{2\pi}{M}\right)^{d/2}
  \frac{g(t^*)}{\sqrt{\det((\mathrm{Hess}\,f)(t^*))}} \qquad (M \to \infty).$$ -/
theorem isEquivalent_laplace_interior_min {d : ℕ} (hd : 0 < d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_comp : IsCompact A)
    {t₀ : EuclideanSpace ℝ (Fin d)} (ht₀ : t₀ ∈ interior A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f A)
    (hf_min : ∀ t ∈ A, t ≠ t₀ → f t₀ < f t) (hf_c2 : ContDiffAt ℝ 2 f t₀)
    (hH_pos : (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f t₀).PosDef)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_int : IntegrableOn g A volume)
    (hg_cont : ContinuousAt g t₀) (hgt₀ : 0 < g t₀) :
    (fun M : ℝ ↦ ∫ t in A, g t * Real.exp (-M * f t)) ~[atTop]
      fun M ↦ Real.exp (-M * f t₀) * (2 * Real.pi / M) ^ ((d : ℝ) / 2) *
        (g t₀ / Real.sqrt
          (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin d) ℝ) f t₀).det) := by
  have hisLocalMin : IsLocalMin f t₀ := by
    refine Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp ht₀) fun t ht ↦ ?_
    rcases eq_or_ne t t₀ with rfl | hne
    · exact le_rfl
    · exact (hf_min t ht hne).le
  have hf_grad : fderiv ℝ f t₀ = 0 := hisLocalMin.fderiv_eq_zero
  have hH_op : ∀ v ≠ 0, 0 < inner ℝ (TauCeti.hessianOperator f t₀ v) v := fun v hv ↦ by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hmul : (TauCeti.hessianMatrix b f t₀).mulVec v.ofLp =
        (TauCeti.hessianOperator f t₀ v).ofLp := by
      have hb_repr : ∀ w : EuclideanSpace ℝ (Fin d), ⇑(b.toBasis.repr w) = w.ofLp := fun w ↦ by
        ext i
        simp [b]
      rw [TauCeti.hessianMatrix_def, ← hb_repr v, ← hb_repr (TauCeti.hessianOperator f t₀ v)]
      exact LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
        (TauCeti.hessianOperator f t₀).toLinearMap v
    have hdot : inner ℝ (TauCeti.hessianOperator f t₀ v) v =
        dotProduct v.ofLp ((TauCeti.hessianMatrix b f t₀).mulVec v.ofLp) := by
      rw [hmul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hdot]
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_injective 2) (by simpa using h0))
    simpa using hH_pos.dotProduct_mulVec_pos hv_ne
  have heq := Asymptotics.isEquivalent_mvLaplace_interior_min_of_isCompact hd hA_comp ht₀ hf_cont
    hf_min hf_c2 hf_grad hH_op hg_int hg_cont hgt₀.ne'
  refine (heq.congr_left (Eventually.of_forall fun M ↦ ?_)).congr_right
    (Eventually.of_forall fun M ↦ ?_)
  · refine setIntegral_congr_fun hA_comp.measurableSet fun t _ ↦ ?_
    ring
  · rw [TauCeti.det_hessianMatrix]
    ring

/-- **Counterexample 1 to literal  (missing compactness / tail gap)**:
on $A = \mathbb{R}^1$ with $f(t) = 1 - \mathrm{e}^{-\|t\|^2}$ and $g(t) = 1 > 0$, $f$ is smooth
with unique global minimum at $0 \in \mathrm{int}(A)$ and positive-definite Hessian, yet
$g(t)\,\mathrm{e}^{-M f(t)}$ is not integrable on $A$ for any $M \in \mathbb{R}$. -/
theorem not_integrableOn_laplace_univ_without_gap :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ 1 - Real.exp (-‖t‖ ^ 2)
    (∀ t : EuclideanSpace ℝ (Fin 1), t ≠ 0 → f 0 < f t) ∧
      ∀ M : ℝ, ¬ IntegrableOn (fun t ↦ (1 : ℝ) * Real.exp (-M * f t)) Set.univ volume := by
  intro f
  obtain ⟨hmin, hnotint⟩ := Asymptotics.not_integrableOn_mvLaplace_without_tail_gap
  exact ⟨hmin, fun M h ↦ hnotint M (by simpa [f] using h)⟩

/-- **Counterexample 2 to literal  (missing continuity of $g$ at $t^*$)**:
on the compact set $A = \overline{B}(0, 1) \subset \mathbb{R}^1$ with $f(t) = \|t\|^2$ and strictly
positive $g(t) = 2$ at $t = 0$ and $1$ elsewhere, all literal hypotheses of  hold,
yet the Laplace asymptotic equivalence fails by a factor of $2$. -/
theorem not_isEquivalent_laplace_discontinuous_amplitude :
    let A : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ ‖t‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ if t = 0 then 2 else 1
    (∀ t, 0 < g t) ∧
      ¬ ((fun M : ℝ ↦ ∫ t in A, g t * Real.exp (-M * f t)) ~[atTop]
        (fun M ↦ Real.exp (-M * f 0) * (2 * Real.pi / M) ^ ((1 : ℝ) / 2) *
          (g 0 / Real.sqrt 2))) := by
  intro A f g
  refine ⟨fun t ↦ by by_cases ht : t = 0 <;> simp [g, ht], fun h ↦ ?_⟩
  apply Asymptotics.not_isEquivalent_mvLaplace_discontinuous
  refine (h.congr_left (Eventually.of_forall fun M ↦ ?_)).congr_right
    (Eventually.of_forall fun M ↦ ?_)
  · refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun t _ ↦ ?_
    ring
  · ring

/-- **Cramér's closed-set upper bound (, upper bound)** for empirical
means $S_{n+1} = \frac{1}{n+1}\sum_{i \in \mathrm{Fin}(n+1)} X_i$. -/
theorem limsup_empiricalMean_fin_isClosed_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (hX0 : Integrable (X 0) P) {F : Set ℝ} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * (∑ i : Fin (n + 1), X i ω) ∈ F})) atTop ≤
        -((sInf (ProbabilityTheory.cramerRate (X 0) P '' F) : ℝ≥0∞) : EReal) := by
  have h := ProbabilityTheory.limsup_empiricalMean_isClosed_le hindep hident hX0 hF
  refine Eq.trans_le ?_ h
  congr 1 with n
  congr 2
  have hmeas : AEMeasurable (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) P :=
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _
  rw [Measure.map_apply_of_aemeasurable hmeas hF.measurableSet]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (n + 1)]

/-- **Cramér's open-set lower bound (, lower bound)** for empirical
means $S_{n+1} = \frac{1}{n+1}\sum_{i \in \mathrm{Fin}(n+1)} X_i$. -/
theorem le_liminf_empiricalMean_fin_isOpen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    {G : Set ℝ} (hG : IsOpen G) :
    -((sInf (ProbabilityTheory.cramerRate (X 0) P '' G) : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * (∑ i : Fin (n + 1), X i ω) ∈ G})) atTop := by
  refine (ProbabilityTheory.le_liminf_empiricalMean_isOpen hindep hident hG).trans_eq ?_
  congr 1 with n
  congr 2
  have hmeas : AEMeasurable (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) P :=
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _
  rw [Measure.map_apply_of_aemeasurable hmeas hG.measurableSet]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (n + 1)]

/-- **Cramér upper-tail sign reduction**: for $a \ge \mathbb{E}[X_0]$,
the Cramér rate equals its restriction to $\lambda \ge 0$. -/
theorem cramerRate_eq_cramerRatePos_of_ge_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {a : ℝ} (ha : P[X] ≤ a) :
    ProbabilityTheory.cramerRate X P a = ProbabilityTheory.cramerRatePos X P a :=
  ProbabilityTheory.cramerRate_eq_cramerRatePos_of_ge hX ha

/-- **Cramér lower-tail sign reduction**: for $a \le \mathbb{E}[X_0]$,
the Cramér rate equals its restriction to $\lambda \le 0$. -/
theorem cramerRate_eq_cramerRateNeg_of_le_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {a : ℝ} (ha : a ≤ P[X]) :
    ProbabilityTheory.cramerRate X P a = ProbabilityTheory.cramerRateNeg X P a :=
  ProbabilityTheory.cramerRate_eq_cramerRateNeg_of_le hX ha

end Preliminaries

/-! ### 2. Admissible Gauges and Normalized Logarithmic Density -/

section GaugesAndRate

/-- An **admissible gauge** in $\mathbb{R}^n$ is a centrally
symmetric ($-B = B$), connected, compact subset $B \subseteq \mathbb{R}^n$ with nonempty
interior. -/
structure IsAdmissibleGauge (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  /-- Central symmetry: $x \in B \implies -x \in B$. -/
  neg_mem : ∀ ⦃x⦄, x ∈ B → -x ∈ B
  /-- Topological connectedness of $B$. -/
  isConnected : IsConnected B
  /-- Compactness of $B$. -/
  isCompact : IsCompact B
  /-- Nonemptiness of the interior of $B$. -/
  interior_nonempty : (interior B).Nonempty

/-- The canonical unit hypercube $[-1, 1]^n \subseteq \mathbb{R}^n$. -/
def cubeGauge (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (-1 : ℝ) 1}

/-- Membership characterization for `cubeGauge n`. -/
@[simp, grind =]
theorem mem_cubeGauge {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cubeGauge n ↔ ∀ i : Fin n, x i ∈ Icc (-1 : ℝ) 1 := by rfl

/-- Scaled hypercube $[-K, K]^n$ in $\mathbb{R}^n$. -/
def scaledCube (n : ℕ) (K : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (-K) K}

/-- Membership characterization for `scaledCube n K`. -/
@[simp, grind =]
theorem mem_scaledCube {n : ℕ} {K : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ scaledCube n K ↔ ∀ i : Fin n, x i ∈ Icc (-K) K := by rfl

/-- At $K = 1$, `scaledCube n 1 = cubeGauge n`. -/
@[simp]
theorem scaledCube_one (n : ℕ) : scaledCube n 1 = cubeGauge n := by rfl

/-- For $K > 0$, $K \cdot [-1, 1]^n = [-K, K]^n$. -/
theorem smul_cubeGauge {n : ℕ} {K : ℝ} (hK : 0 < K) :
    K • cubeGauge n = scaledCube n K := by
  ext x
  simp only [mem_smul_set_iff_inv_smul_mem₀ hK.ne', mem_cubeGauge, mem_scaledCube,
    PiLp.smul_apply, smul_eq_mul, mem_Icc]
  refine forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    have hk1 := mul_le_mul_of_nonneg_left h1 hK.le
    have hk2 := mul_le_mul_of_nonneg_left h2 hK.le
    rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hk1 hk2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hk1 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hK).le
    have hk2 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hK).le
    rw [mul_neg, inv_mul_cancel₀ hK.ne'] at hk1
    rw [inv_mul_cancel₀ hK.ne'] at hk2
    exact ⟨hk1, hk2⟩

/-- The canonical closed unit Euclidean ball $\mathcal{B}^n = \overline{B}(0, 1)$. -/
def ballGauge (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBall 0 1

/-- Definitional unfolding of `ballGauge`. -/
@[simp]
theorem ballGauge_def (n : ℕ) :
    ballGauge n = closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by rfl

/-- For $K > 0$, $K \cdot \mathcal{B}^n = \overline{B}(0, K)$. -/
theorem smul_ballGauge {n : ℕ} {K : ℝ} (hK : 0 < K) :
    K • ballGauge n = closedBall (0 : EuclideanSpace ℝ (Fin n)) K := by
  ext x
  simp only [ballGauge, mem_smul_set_iff_inv_smul_mem₀ hK.ne', mem_closedBall_zero_iff,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hK, inv_mul_le_iff₀ hK, mul_one]

/-- `cubeGauge n` is an admissible gauge in $\mathbb{R}^n$. -/
theorem isAdmissibleGauge_cubeGauge (n : ℕ) : IsAdmissibleGauge n (cubeGauge n) where
  neg_mem x hx i := by
    obtain ⟨h1, h2⟩ := hx i
    exact ⟨by simp; linarith, by simp; linarith⟩
  isConnected := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    have himg : cubeGauge n = e '' Set.pi univ (fun _ : Fin n ↦ Icc (-1 : ℝ) 1) := by
      ext x
      simp only [mem_cubeGauge, mem_image, mem_univ_pi]
      exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hy⟩
    rw [himg]
    have hconn_pi : IsConnected (Set.pi univ (fun _ : Fin n ↦ Icc (-1 : ℝ) 1)) :=
      ⟨⟨fun _ ↦ 0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩,
        isPreconnected_univ_pi fun _ ↦ isPreconnected_Icc⟩
    exact hconn_pi.image e e.continuous.continuousOn
  isCompact := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    have himg : cubeGauge n = e '' Set.pi univ (fun _ : Fin n ↦ Icc (-1 : ℝ) 1) := by
      ext x
      simp only [mem_cubeGauge, mem_image, mem_univ_pi]
      exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hy⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous
  interior_nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset (ball_mem_nhds 0 zero_lt_one) fun x hx i ↦ ?_
    have hxi : |x i| < 1 := by
      have hle : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      simpa using hle.trans_lt (by simpa using hx)
    exact ⟨(abs_lt.mp hxi).1.le, (abs_lt.mp hxi).2.le⟩

/-- `ballGauge n` is an admissible gauge in $\mathbb{R}^n$. -/
theorem isAdmissibleGauge_ballGauge (n : ℕ) : IsAdmissibleGauge n (ballGauge n) where
  neg_mem x hx := by simpa [ballGauge] using hx
  isConnected := ⟨⟨0, mem_closedBall_self zero_le_one⟩, (convex_closedBall 0 1).isPreconnected⟩
  isCompact := isCompact_closedBall 0 1
  interior_nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (ball_mem_nhds 0 zero_lt_one) ball_subset_closedBall)⟩

/-- In $\mathbb{R}^2$, the closed annulus $\overline{B}(0, 2) \setminus B(0, 1)$ is centrally
symmetric, connected, compact, and has nonempty interior (`IsAdmissibleGauge`), yet does not
contain $0$. -/
theorem exists_isAdmissibleGauge_zero_notMem :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), IsAdmissibleGauge 2 B ∧ 0 ∉ B := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2 \ ball 0 1
  refine ⟨B, ?_, fun h0 ↦ h0.2 (mem_ball_self zero_lt_one)⟩
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
      ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]
  have hφ_cont : Continuous φ := by
    refine Continuous.comp (ContinuousLinearEquiv.continuous _) ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
    · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd)
  have hφ_norm : ∀ r θ : ℝ, 0 ≤ r → ‖φ (r, θ)‖ = r := fun r θ hr ↦ by
    have hsq : ‖φ (r, θ)‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [φ, Fin.sum_univ_two, PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    nlinarith [sq_nonneg ‖φ (r, θ)‖, norm_nonneg (φ (r, θ))]
  have himg : B = φ '' (Icc (1 : ℝ) 2 ×ˢ Icc 0 (2 * Real.pi)) := by
    ext x
    constructor
    · rintro ⟨hx2, hx1⟩
      rw [mem_closedBall_zero_iff] at hx2
      rw [mem_ball_zero_iff, not_lt] at hx1
      let r := ‖x‖
      have hr1 : 1 ≤ r := hx1
      have hr2 : r ≤ 2 := hx2
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      let c : ℂ := ⟨x 0 / r, x 1 / r⟩
      have hc_norm : ‖c‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk]
        have hsq : (x 0) ^ 2 + (x 1) ^ 2 = r ^ 2 := by
          have h := EuclideanSpace.norm_sq_eq x
          simpa [r, Fin.sum_univ_two, sq_abs] using h.symm
        have hdiv : x 0 / r * (x 0 / r) + x 1 / r * (x 1 / r) = 1 := by
          calc x 0 / r * (x 0 / r) + x 1 / r * (x 1 / r)
            _ = ((x 0) ^ 2 + (x 1) ^ 2) / r ^ 2 := by ring
            _ = 1 := by rw [hsq, div_self (pow_ne_zero 2 hr_pos.ne')]
        rw [hdiv, Real.sqrt_one]
      let θ₀ := Complex.arg c
      let θ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
      have hθ_mem : θ ∈ Icc 0 (2 * Real.pi) := by
        have harg1 : -Real.pi < θ₀ := Complex.neg_pi_lt_arg c
        have harg2 : θ₀ ≤ Real.pi := Complex.arg_le_pi c
        by_cases h0 : 0 ≤ θ₀
        · have hθ_eq : θ = θ₀ := by simp [θ, h0]
          rw [hθ_eq]
          exact ⟨h0, by linarith [Real.pi_pos]⟩
        · have hθ_eq : θ = θ₀ + 2 * Real.pi := by simp [θ, h0]
          rw [hθ_eq]
          exact ⟨by linarith, by linarith⟩
      have hcos : Real.cos θ = x 0 / r := by
        have hc0 : Real.cos θ₀ = x 0 / r := by
          have hc_ne : c ≠ 0 := fun hc ↦ by
            rw [hc, norm_zero] at hc_norm
            norm_num at hc_norm
          simpa [c, hc_norm] using Complex.cos_arg hc_ne
        by_cases h0 : 0 ≤ θ₀
        · simpa [θ, h0] using hc0
        · simp only [θ, h0, ↓reduceIte, Real.cos_add_two_pi, hc0]
      have hsin : Real.sin θ = x 1 / r := by
        have hs0 : Real.sin θ₀ = x 1 / r := by
          simpa [c, hc_norm] using Complex.sin_arg c
        by_cases h0 : 0 ≤ θ₀
        · simpa [θ, h0] using hs0
        · simp only [θ, h0, ↓reduceIte, Real.sin_add_two_pi, hs0]
      refine ⟨(r, θ), ⟨⟨hr1, hr2⟩, hθ_mem⟩, ?_⟩
      ext i
      fin_cases i
      · simp [φ, hcos, mul_div_cancel₀ _ hr_pos.ne']
      · simp [φ, hsin, mul_div_cancel₀ _ hr_pos.ne']
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
      have hr0 : 0 ≤ r := zero_le_one.trans hr1
      simp only [B, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
        hφ_norm r θ hr0]
      exact ⟨hr2, hr1⟩
  refine ⟨fun x hx ↦ ?_, ?_, (isCompact_closedBall 0 2).diff isOpen_ball, ?_⟩
  · simp only [B, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, norm_neg] at hx ⊢
    exact hx
  · rw [himg]
    have hconn_dom : IsConnected (Icc (1 : ℝ) 2 ×ˢ Icc 0 (2 * Real.pi)) :=
      (isConnected_Icc (by norm_num)).prod (isConnected_Icc (by positivity))
    exact hconn_dom.image φ hφ_cont.continuousOn
  · let p : EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ![3 / 2, 0]
    have hp_norm : ‖p‖ = 3 / 2 := by
      have h := hφ_norm (3 / 2) 0 (by norm_num)
      simpa [φ, p] using h
    refine ⟨p, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hball : ball p (1 / 4 : ℝ) ∈ 𝓝 p := ball_mem_nhds p (by norm_num)
    refine Filter.mem_of_superset hball fun y hy ↦ ?_
    have hdist : ‖y - p‖ < 1 / 4 := by simpa [dist_eq_norm] using hy
    have h1 : ‖y‖ ≤ ‖p‖ + ‖y - p‖ := norm_le_insert' y p
    have h2 : ‖p‖ ≤ ‖y‖ + ‖y - p‖ := norm_le_insert y p
    simp only [B, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨by linarith, by linarith⟩

/-- Lebesgue volume of `scaledCube n K` for $K \ge 0$ equals $(2K)^n$. -/
theorem volume_scaledCube {n : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    volume (scaledCube n K) = ENNReal.ofReal ((2 * K) ^ n) := by
  let S : Set (Fin n → ℝ) := Set.pi univ (fun _ : Fin n ↦ Icc (-K) K)
  have hm : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmp := PiLp.volume_preserving_ofLp (Fin n)
  have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' S = scaledCube n K := by
    ext x
    simp only [S, mem_preimage, mem_univ_pi, mem_Icc, scaledCube, mem_ofPred_eq]
  have hvol : volume (scaledCube n K) = volume S := by
    rw [← hpre]
    exact hmp.measure_preimage hm.nullMeasurableSet
  rw [hvol, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (mul_nonneg zero_le_two hK)]

/-- Lebesgue volume of `cubeGauge n` equals $2^n$. -/
@[simp]
theorem volume_cubeGauge (n : ℕ) :
    volume (cubeGauge n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  simpa using volume_scaledCube (n := n) zero_le_one

/-- Every admissible gauge $B \subseteq \mathbb{R}^n$ satisfies $0 < \mathrm{vol}(B) < \infty$. -/
theorem volume_pos_and_lt_top_of_isAdmissibleGauge {n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsAdmissibleGauge n B) :
    0 < volume B ∧ volume B < ⊤ :=
  ⟨(isOpen_interior.measure_pos volume hB.interior_nonempty).trans_le
      (measure_mono interior_subset),
    hB.isCompact.measure_lt_top⟩

/-- The **normalized logarithmic density (rate)** $R_B(\mathcal{C})$
(, `\eqref{eqn:density-unbounded}`) of a point set
$\mathcal{C} \subseteq \mathbb{R}^n$ with respect to a gauge $B \subseteq \mathbb{R}^n$, valued in
`EReal`:
$$R_B(\mathcal{C}) = \limsup_{K \to \infty} \frac{1}{n}
  \ln \frac{|\mathcal{C} \cap K B|}{\mathrm{vol}(K B)}.$$ -/
def packingRate (n : ℕ) (B C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  limsup (fun K : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (((C ∩ (K • B)).encard : ℝ≥0∞) / volume (K • B))) atTop

/-- Definitional unfolding of `packingRate`. -/
theorem packingRate_def (n : ℕ) (B C : Set (EuclideanSpace ℝ (Fin n))) :
    packingRate n B C = limsup (fun K : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (((C ∩ (K • B)).encard : ℝ≥0∞) / volume (K • B))) atTop := by rfl

/-- The canonical **hypercube normalized logarithmic density** (`\eqref{eqn:intro-rate-unbdd}`):
$$R(\mathcal{C}) = \limsup_{K \to \infty} \frac{1}{n}
  \ln \frac{|\mathcal{C} \cap [-K, K]^n|}{\mathrm{vol}([-K, K]^n)}.$$ -/
def cubePackingRate (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  packingRate n (cubeGauge n) C

/-- Definitional unfolding of `cubePackingRate`. -/
theorem cubePackingRate_def (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    cubePackingRate n C = packingRate n (cubeGauge n) C := by rfl

/-- The canonical **Euclidean-ball normalized logarithmic density**:
$$R_{\mathrm{ball}}(\mathcal{C}) = \limsup_{K \to \infty} \frac{1}{n}
  \ln \frac{|\mathcal{C} \cap \overline{B}(0, K)|}{\mathrm{vol}(\overline{B}(0, K))}.$$ -/
def ballPackingRate (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  packingRate n (ballGauge n) C

/-- Definitional unfolding of `ballPackingRate`. -/
theorem ballPackingRate_def (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    ballPackingRate n C = packingRate n (ballGauge n) C := by rfl

/-- Explicit `[-K, K]^n` formula for `cubePackingRate` matching `\eqref{eqn:intro-rate-unbdd}`. -/
theorem cubePackingRate_eq_limsup_scaledCube (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    cubePackingRate n C = limsup (fun K : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (((C ∩ scaledCube n K).encard : ℝ≥0∞) / volume (scaledCube n K))) atTop := by
  rw [cubePackingRate_def, packingRate_def]
  refine limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun K hK ↦ ?_)
  rw [smul_cubeGauge hK]

/-- Explicit `closedBall 0 K` formula for `ballPackingRate`. -/
theorem ballPackingRate_eq_limsup_closedBall (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    ballPackingRate n C = limsup (fun K : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (((C ∩ closedBall 0 K).encard : ℝ≥0∞) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K))) atTop := by
  rw [ballPackingRate_def, packingRate_def]
  refine limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun K hK ↦ ?_)
  rw [smul_ballGauge hK]

/-- Monotonicity of `packingRate` in the point set $C$. -/
theorem packingRate_mono {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : C₁ ⊆ C₂) :
    packingRate n B C₁ ≤ packingRate n B C₂ := by
  rw [packingRate_def, packingRate_def]
  have hpt : ∀ K : ℝ, (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (((C₁ ∩ (K • B)).encard : ℝ≥0∞) / volume (K • B)) ≤
      (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (((C₂ ∩ (K • B)).encard : ℝ≥0∞) / volume (K • B)) := fun K ↦ by
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
    refine ENNReal.div_le_div_right ?_ _
    exact ENat.toENNReal_mono (encard_le_encard (inter_subset_inter_left _ hsub))
  exact limsup_le_limsup (Eventually.of_forall hpt) (by isBoundedDefault) (by isBoundedDefault)

/-- Monotonicity of `cubePackingRate` in the point set $C$. -/
theorem cubePackingRate_mono {n : ℕ} {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : C₁ ⊆ C₂) :
    cubePackingRate n C₁ ≤ cubePackingRate n C₂ :=
  packingRate_mono (cubeGauge n) hsub

/-- Scale-invariance of `packingRate` under positive dilation of the gauge $B \mapsto c \cdot B$
($c > 0$). -/
theorem packingRate_smul_gauge {n : ℕ} {c : ℝ} (hc : 0 < c)
    (B C : Set (EuclideanSpace ℝ (Fin n))) :
    packingRate n (c • B) C = packingRate n B C := by
  let f : ℝ → EReal := fun K ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (((C ∩ (K • B)).encard : ℝ≥0∞) / volume (K • B))
  have hcomp : (fun K : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (((C ∩ (K • (c • B))).encard : ℝ≥0∞) / volume (K • (c • B)))) =
      f ∘ fun K : ℝ ↦ K * c := by
    ext K
    simp only [f, Function.comp_apply, smul_smul]
  rw [packingRate_def, packingRate_def, hcomp, Filter.limsup_comp]
  have hmap : Filter.map (fun K : ℝ ↦ K * c) atTop = atTop := by
    ext S
    simp only [mem_map, mem_atTop_sets, mem_preimage]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a * c, fun y hy ↦ ?_⟩
      have h1 : a ≤ y * c⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_right hy (inv_pos.mpr hc).le
        rwa [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one] at hmul
      have hy_eq : y * c⁻¹ * c = y := by
        rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
      simpa only [hy_eq] using ha (y * c⁻¹) h1
    · rintro ⟨b, hb⟩
      refine ⟨b * c⁻¹, fun x hx ↦ ?_⟩
      have h1 := mul_le_mul_of_nonneg_right hx hc.le
      rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one] at h1
      exact hb (x * c) h1
  rw [hmap]

end GaugesAndRate

/-! ### 3. List Centroids, Chebyshev Radius, Average Squared Radius, and Multiple Packings -/

section RadiiAndPackings

/-- The **centroid** $\bar{x} = \frac{1}{L}\sum_{i=1}^L x_i$ of an
$L$-tuple $x : \mathrm{Fin}\,L \to \mathbb{R}^n$. -/
def listCentroid {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (L : ℝ)⁻¹ • ∑ i : Fin L, x i

/-- Definitional unfolding of `listCentroid`. -/
theorem listCentroid_def {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listCentroid x = (L : ℝ)⁻¹ • ∑ i : Fin L, x i := by rfl

/-- Coordinate evaluation of `listCentroid`. -/
@[simp]
theorem listCentroid_apply {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    listCentroid x j = (L : ℝ)⁻¹ * ∑ i : Fin L, x i j := by
  simp [listCentroid_def]

/-- Permutation invariance of `listCentroid`. -/
@[simp]
theorem listCentroid_comp_equiv {n L₁ L₂ : ℕ} (e : Fin L₁ ≃ Fin L₂)
    (x : Fin L₂ → EuclideanSpace ℝ (Fin n)) :
    listCentroid (x ∘ e) = listCentroid x := by
  have hcard : L₁ = L₂ := by simpa using Fintype.card_congr e
  subst hcard
  simp only [listCentroid_def, Function.comp_apply, Equiv.sum_comp]

/-- The **squared Chebyshev radius** (, `\eqref{eqn:cheb-rad}`)
$$\mathrm{rad}^2(x_1, \dots, x_L) = \inf_{y \in \mathbb{R}^n} \max_{i \in [L]} \|x_i - y\|^2$$
of an $L$-tuple $x : \mathrm{Fin}\,L \to \mathbb{R}^n$ (returning $0$ when $L = 0$), defined via
`Metric.seminormChebyshevRadius` on `Set.range x`. -/
def listChebyshevRadSq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.seminormChebyshevRadius (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (Set.range x) ^ 2

/-- Bridge unfolding `listChebyshevRadSq` to `Metric.seminormChebyshevRadius`. -/
theorem listChebyshevRadSq_eq_seminormChebyshevRadius_sq {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listChebyshevRadSq x =
      Metric.seminormChebyshevRadius (normSeminorm ℝ (EuclideanSpace ℝ (Fin n)))
        (Set.range x) ^ 2 := by rfl

private lemma circumradius_range_sq_eq_iSup {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    Metric.circumradius (Set.range x) y ^ 2 = ⨆ i : Fin L, ‖x i - y‖ ^ 2 := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  have hcr : Metric.circumradius (Set.range x) y = ⨆ i : Fin L, ‖x i - y‖ := by
    rw [Metric.circumradius_def]
    have himg : dist y '' Set.range x = Set.range (fun i : Fin L ↦ ‖x i - y‖) := by
      ext t
      simp [dist_eq_norm, norm_sub_rev]
    rw [himg, sSup_range]
  rw [hcr]
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin L ↦ ‖x i - y‖) Finset.univ_nonempty
    have hsup : (⨆ i : Fin L, ‖x i - y‖) = ‖x i₀ - y‖ :=
      le_antisymm (ciSup_le fun j ↦ hi₀ j (Finset.mem_univ j))
        (le_ciSup (f := fun i : Fin L ↦ ‖x i - y‖) (Finite.bddAbove_range _) i₀)
    rw [hsup]
    exact le_ciSup (f := fun i : Fin L ↦ ‖x i - y‖ ^ 2) (Finite.bddAbove_range _) i₀
  · have hle : ‖x i - y‖ ≤ ⨆ j : Fin L, ‖x j - y‖ :=
      le_ciSup (f := fun j : Fin L ↦ ‖x j - y‖) (Finite.bddAbove_range _) i
    exact sq_le_sq' (by linarith [norm_nonneg (x i - y)]) hle

/-- At $L = 0$, `listChebyshevRadSq` vanishes. -/
@[simp]
theorem listChebyshevRadSq_zero {n : ℕ} (x : Fin 0 → EuclideanSpace ℝ (Fin n)) :
    listChebyshevRadSq x = 0 := by
  simp [listChebyshevRadSq]

/-- `listChebyshevRadSq` is always nonnegative. -/
theorem listChebyshevRadSq_nonneg {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    0 ≤ listChebyshevRadSq x :=
  sq_nonneg _

/-- Existence of a Chebyshev center $y^* \in \mathbb{R}^n$ attaining `listChebyshevRadSq x`
whenever $L > 0$, given by `Metric.circumcenter`. -/
theorem exists_chebyshevCenter {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    ∃ y : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin L, ‖x i - y‖ ^ 2 ≤ listChebyshevRadSq x) ∧
        (⨆ i : Fin L, ‖x i - y‖ ^ 2) = listChebyshevRadSq x := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  have hne : (Set.range x).Nonempty := Set.range_nonempty x
  have hcomp : IsCompact (Set.range x) := (Set.finite_range x).isCompact
  let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin n))
  let y₀ := Metric.circumcenter hne hcomp.isBounded
  have hy₀_mem : y₀ ∈ Metric.chebyshevCenters N (Set.range x) :=
    (Metric.mem_chebyshevCenters_normSeminorm_iff_eq_circumcenter hne hcomp.isBounded).2 rfl
  have hy₀_ecc : Metric.circumradius (Set.range x) y₀ =
      Metric.seminormChebyshevRadius N (Set.range x) := by
    rw [← Metric.seminormEccentricity_normSeminorm]
    exact (Metric.mem_chebyshevCenters_iff_seminormEccentricity_eq N hcomp).1 hy₀_mem
  have hle : ∀ i : Fin L, ‖x i - y₀‖ ^ 2 ≤ listChebyshevRadSq x := fun i ↦ by
    have h1 : ‖x i - y₀‖ ≤ Metric.seminormChebyshevRadius N (Set.range x) := by
      simpa [N, norm_sub_rev] using
        (Metric.mem_chebyshevCenters.1 hy₀_mem) (x i) (Set.mem_range_self i)
    rw [listChebyshevRadSq_eq_seminormChebyshevRadius_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (x i - y₀)]) h1
  have heq : (⨆ i : Fin L, ‖x i - y₀‖ ^ 2) = listChebyshevRadSq x := by
    rw [← circumradius_range_sq_eq_iSup hL x y₀, hy₀_ecc,
      listChebyshevRadSq_eq_seminormChebyshevRadius_sq]
  exact ⟨y₀, hle, heq⟩

/-- Upper bound `listChebyshevRadSq x ≤ max_i ‖x i - y‖^2` for any candidate center $y$. -/
theorem listChebyshevRadSq_le_max_of_center {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    listChebyshevRadSq x ≤ ⨆ i : Fin L, ‖x i - y‖ ^ 2 := by
  have h1 : Metric.seminormChebyshevRadius (normSeminorm ℝ (EuclideanSpace ℝ (Fin n)))
      (Set.range x) ≤ Metric.circumradius (Set.range x) y := by
    rw [← Metric.seminormEccentricity_normSeminorm (Set.range x) y]
    exact Metric.seminormChebyshevRadius_le_seminormEccentricity _ _ _
  have hsq : listChebyshevRadSq x ≤ Metric.circumradius (Set.range x) y ^ 2 := by
    rw [listChebyshevRadSq_eq_seminormChebyshevRadius_sq]
    exact sq_le_sq' (by
      linarith [Metric.seminormChebyshevRadius_nonneg
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (Set.range x)]) h1
  rwa [circumradius_range_sq_eq_iSup hL x y] at hsq

/-- Unfolding of `listChebyshevRadSq` for $L > 0$. -/
theorem listChebyshevRadSq_pos {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listChebyshevRadSq x = ⨅ y : EuclideanSpace ℝ (Fin n), ⨆ i : Fin L, ‖x i - y‖ ^ 2 := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  obtain ⟨y₀, _, hy₀_eq⟩ := exists_chebyshevCenter hL x
  refine le_antisymm (le_ciInf fun y ↦ listChebyshevRadSq_le_max_of_center hL x y) ?_
  rw [← hy₀_eq]
  exact ciInf_le ⟨0, by
    rintro _ ⟨y, rfl⟩
    exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hL⟩ (sq_nonneg _)⟩ y₀

/-- If every `‖x i - y‖^2 ≤ r` ($L > 0$), then `listChebyshevRadSq x ≤ r`. -/
theorem listChebyshevRadSq_le_of_forall_le {n L : ℕ} (hL : 0 < L)
    {x : Fin L → EuclideanSpace ℝ (Fin n)} (y : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : ∀ i : Fin L, ‖x i - y‖ ^ 2 ≤ r) :
    listChebyshevRadSq x ≤ r := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  exact (listChebyshevRadSq_le_max_of_center hL x y).trans (ciSup_le hr)

/-- Permutation invariance of `listChebyshevRadSq`. -/
@[simp]
theorem listChebyshevRadSq_comp_equiv {n L₁ L₂ : ℕ} (e : Fin L₁ ≃ Fin L₂)
    (x : Fin L₂ → EuclideanSpace ℝ (Fin n)) :
    listChebyshevRadSq (x ∘ e) = listChebyshevRadSq x := by
  rw [listChebyshevRadSq, listChebyshevRadSq, e.surjective.range_comp]

/-- The **average squared radius** (, `\eqref{eqn:avg-rad}`)
$$\overline{\mathrm{rad}}^2(x_1, \dots, x_L) = \frac{1}{L}\sum_{i=1}^L \|x_i - \bar{x}\|^2$$
of an $L$-tuple $x : \mathrm{Fin}\,L \to \mathbb{R}^n$. -/
def listAvgRadSq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i : Fin L, ‖x i - listCentroid x‖ ^ 2

/-- Definitional unfolding of `listAvgRadSq`. -/
theorem listAvgRadSq_def {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listAvgRadSq x = (L : ℝ)⁻¹ * ∑ i : Fin L, ‖x i - listCentroid x‖ ^ 2 := by rfl

/-- `listAvgRadSq` is always nonnegative. -/
theorem listAvgRadSq_nonneg {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    0 ≤ listAvgRadSq x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Permutation invariance of `listAvgRadSq`. -/
@[simp]
theorem listAvgRadSq_comp_equiv {n L₁ L₂ : ℕ} (e : Fin L₁ ≃ Fin L₂)
    (x : Fin L₂ → EuclideanSpace ℝ (Fin n)) :
    listAvgRadSq (x ∘ e) = listAvgRadSq x := by
  have hcard : L₁ = L₂ := by simpa using Fintype.card_congr e
  subst hcard
  rw [listAvgRadSq_def, listAvgRadSq_def, listCentroid_comp_equiv]
  congr 1
  exact e.sum_comp fun i ↦ ‖x i - listCentroid x‖ ^ 2

/-- Fundamental comparison (`\eqref{eqn:cheb-rad-lb}`):
$\overline{\mathrm{rad}}^2(x_1, \dots, x_L) \le \mathrm{rad}^2(x_1, \dots, x_L)$. -/
theorem listAvgRadSq_le_listChebyshevRadSq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listAvgRadSq x ≤ listChebyshevRadSq x := by
  by_cases hL : 0 < L
  · obtain ⟨y, hy, _⟩ := exists_chebyshevCenter hL x
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hsum_sub : ∑ i : Fin L, (x i - listCentroid x) = 0 := by
      ext j
      have hs : (∑ i : Fin L, (x i - listCentroid x)) j =
          ∑ i : Fin L, (x i j - (L : ℝ)⁻¹ * ∑ k : Fin L, x k j) := by simp [listCentroid_apply]
      rw [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul, sub_self]; rfl
    have hident : (∑ i : Fin L, ‖x i - listCentroid x‖ ^ 2) +
        (L : ℝ) * ‖y - listCentroid x‖ ^ 2 = ∑ i : Fin L, ‖x i - y‖ ^ 2 := by
      have hterm : ∀ i : Fin L, ‖x i - y‖ ^ 2 = ‖x i - listCentroid x‖ ^ 2 -
          2 * inner ℝ (x i - listCentroid x) (y - listCentroid x) +
          ‖y - listCentroid x‖ ^ 2 := fun i ↦ by
        rw [show x i - y = (x i - listCentroid x) - (y - listCentroid x) by abel,
          norm_sub_sq_real]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner,
        hsum_sub, inner_zero_left, mul_zero, sub_zero]
    have hsum_le : ∑ i : Fin L, ‖x i - listCentroid x‖ ^ 2 ≤ (L : ℝ) * listChebyshevRadSq x := by
      have h1 : ∑ i : Fin L, ‖x i - listCentroid x‖ ^ 2 ≤ ∑ i : Fin L, ‖x i - y‖ ^ 2 := by
        linarith [mul_nonneg hL_pos.le (sq_nonneg ‖y - listCentroid x‖)]
      refine h1.trans ((Finset.sum_le_sum fun i _ ↦ hy i).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [listAvgRadSq_def]
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hL_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hL_pos.ne' _)
  · obtain rfl : L = 0 := Nat.eq_zero_of_not_pos hL
    simp [listAvgRadSq, listChebyshevRadSq]

/-- Squared Chebyshev radius of a finite subset $S \subset \mathbb{R}^n$, independent of
ordering. -/
def finsetChebyshevRadSq {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  listChebyshevRadSq (fun i : Fin S.card ↦ (S.equivFin.symm i : EuclideanSpace ℝ (Fin n)))

/-- For any bijection $e : \mathrm{Fin}\,L \simeq S$, `finsetChebyshevRadSq S` agrees with
`listChebyshevRadSq (fun i ↦ (e i : ℝ^n))`. -/
theorem finsetChebyshevRadSq_eq_of_equiv {n L : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (e : Fin L ≃ S) :
    finsetChebyshevRadSq S =
      listChebyshevRadSq (fun i : Fin L ↦ (e i : EuclideanSpace ℝ (Fin n))) := by
  rw [finsetChebyshevRadSq, ← listChebyshevRadSq_comp_equiv (e.trans S.equivFin)]
  congr 1
  ext i
  simp

/-- Average squared radius of a finite subset $S \subset \mathbb{R}^n$, independent of ordering. -/
def finsetAvgRadSq {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  listAvgRadSq (fun i : Fin S.card ↦ (S.equivFin.symm i : EuclideanSpace ℝ (Fin n)))

/-- For any bijection $e : \mathrm{Fin}\,L \simeq S$, `finsetAvgRadSq S` agrees with
`listAvgRadSq (fun i ↦ (e i : ℝ^n))`. -/
theorem finsetAvgRadSq_eq_of_equiv {n L : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (e : Fin L ≃ S) :
    finsetAvgRadSq S = listAvgRadSq (fun i : Fin L ↦ (e i : EuclideanSpace ℝ (Fin n))) := by
  rw [finsetAvgRadSq, ← listAvgRadSq_comp_equiv (e.trans S.equivFin)]
  congr 1
  ext i
  simp

/-- `finsetAvgRadSq S ≤ finsetChebyshevRadSq S` for every finite subset $S \subset \mathbb{R}^n$. -/
theorem finsetAvgRadSq_le_finsetChebyshevRadSq {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) :
    finsetAvgRadSq S ≤ finsetChebyshevRadSq S :=
  listAvgRadSq_le_listChebyshevRadSq _

/-- The **squared $(L - 1)$-list-decoding radius** $\mathrm{rad}_L^2(\mathcal{C})$ of a code
$\mathcal{C} \subseteq \mathbb{R}^n$ (, `\eqref{eqn:rad-code}`),
valued in `ℝ≥0∞` (attaining `⊤` when $|\mathcal{C}| < L$):
$$\mathrm{rad}_L^2(\mathcal{C}) = \inf_{S \subseteq \mathcal{C},\, |S| = L} \mathrm{rad}^2(S).$$ -/
def codeChebyshevRadSq (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (S : Finset (EuclideanSpace ℝ (Fin n))) (_ : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C)
    (_ : S.card = L), ENNReal.ofReal (finsetChebyshevRadSq S)

/-- Definitional unfolding of `codeChebyshevRadSq`. -/
theorem codeChebyshevRadSq_def (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    codeChebyshevRadSq n L C =
      ⨅ (S : Finset (EuclideanSpace ℝ (Fin n))) (_ : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C)
        (_ : S.card = L), ENNReal.ofReal (finsetChebyshevRadSq S) := by rfl

/-- The **$(L - 1)$-average squared radius** $\overline{\mathrm{rad}}_L^2(\mathcal{C})$ of a code
$\mathcal{C} \subseteq \mathbb{R}^n$ (,
`\eqref{eqn:avgrad-code}`), valued in `ℝ≥0∞`:
$$\overline{\mathrm{rad}}_L^2(\mathcal{C}) =
  \inf_{S \subseteq \mathcal{C},\, |S| = L} \overline{\mathrm{rad}}^2(S).$$ -/
def codeAvgRadSq (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (S : Finset (EuclideanSpace ℝ (Fin n))) (_ : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C)
    (_ : S.card = L), ENNReal.ofReal (finsetAvgRadSq S)

/-- Definitional unfolding of `codeAvgRadSq`. -/
theorem codeAvgRadSq_def (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    codeAvgRadSq n L C =
      ⨅ (S : Finset (EuclideanSpace ℝ (Fin n))) (_ : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C)
        (_ : S.card = L), ENNReal.ofReal (finsetAvgRadSq S) := by rfl

/-- `codeAvgRadSq n L C ≤ codeChebyshevRadSq n L C` for every code $\mathcal{C}$. -/
theorem codeAvgRadSq_le_codeChebyshevRadSq (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    codeAvgRadSq n L C ≤ codeChebyshevRadSq n L C :=
  iInf₂_mono fun S _ ↦ iInf_mono fun _ ↦
    ENNReal.ofReal_le_ofReal (finsetAvgRadSq_le_finsetChebyshevRadSq S)

/-- An **$(N, L - 1)$-multiple packing** (or $(N, L - 1)$-list-decodable code,
, `\eqref{eqn:packing-ball-repeat}`) is a subset
$\mathcal{C} \subseteq \mathbb{R}^n$ such that every ball $\overline{B}(y, \sqrt{nN})$ contains at
most $L - 1$ points of $\mathcal{C}$. -/
def IsMultiplePacking (n : ℕ) (N : ℝ) (L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n),
    (C ∩ closedBall y (Real.sqrt (n * N))).encard ≤ (L - 1 : ℕ)

/-- Definitional unfolding of `IsMultiplePacking`. -/
@[simp, grind =]
theorem isMultiplePacking_iff {n : ℕ} {N : ℝ} {L : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsMultiplePacking n N L C ↔
      ∀ y : EuclideanSpace ℝ (Fin n),
        (C ∩ closedBall y (Real.sqrt (n * N))).encard ≤ (L - 1 : ℕ) := by rfl

/-- Equivalence between `\eqref{eqn:packing-ball-repeat}` and
`\eqref{eqn:packing-ball-alternative}`: for $L \ge 1$, $\mathcal{C}$ is an $(N, L - 1)$-multiple
packing iff the intersection of closed balls of radius $\sqrt{nN}$ around any $L$ distinct points of
$\mathcal{C}$ is empty. -/
theorem isMultiplePacking_iff_iInter_closedBall_empty {n L : ℕ} (hL : 1 ≤ L) (N : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsMultiplePacking n N L C ↔
      ∀ (x : Fin L → EuclideanSpace ℝ (Fin n)), Function.Injective x → (∀ i, x i ∈ C) →
        (⋂ i : Fin L, closedBall (x i) (Real.sqrt (n * N))) = ∅ := by
  classical
  constructor
  · intro hpack x hinj hxC
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_iInter] at hy
    let S : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image x
    have hS_sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C ∩ closedBall y (Real.sqrt (n * N)) := by
      intro z hz
      rw [Finset.coe_image, Finset.coe_univ, image_univ] at hz
      obtain ⟨i, rfl⟩ := hz
      exact ⟨hxC i, by simpa [mem_closedBall, dist_comm] using hy i⟩
    have hcard : (L : ℕ∞) ≤ (C ∩ closedBall y (Real.sqrt (n * N))).encard := by
      have hScard : S.card = L := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      calc (L : ℕ∞) = (S : Set (EuclideanSpace ℝ (Fin n))).encard := by simp [hScard]
        _ ≤ (C ∩ closedBall y (Real.sqrt (n * N))).encard := encard_le_encard hS_sub
    have hle := hpack y
    have hlt : ((L - 1 : ℕ) : ℕ∞) < (L : ℕ∞) := by exact_mod_cast Nat.sub_lt hL zero_lt_one
    exact (hlt.trans_le hcard).not_ge hle
  · intro hempty y
    by_contra hgt
    rw [not_le] at hgt
    have hstep : ((L - 1 : ℕ) : ℕ∞) + 1 ≤ (C ∩ closedBall y (Real.sqrt (n * N))).encard :=
      Order.add_one_le_of_lt hgt
    have hsub_add : ((L - 1 : ℕ) : ℕ∞) + 1 = (L : ℕ∞) := by
      exact_mod_cast Nat.sub_add_cancel hL
    have hge : (L : ℕ∞) ≤ (C ∩ closedBall y (Real.sqrt (n * N))).encard :=
      hsub_add ▸ hstep
    obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_encard_eq hge
    have hS_fin : S.Finite := finite_of_encard_eq_coe hS_card
    let T := hS_fin.toFinset
    have hT_card : T.card = L := by
      have h1 : (T.card : ℕ∞) = (L : ℕ∞) := by
        rw [← encard_coe_eq_coe_finsetCard, Finite.coe_toFinset, hS_card]
      exact Nat.cast_injective h1
    let e : Fin L ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    let x : Fin L → EuclideanSpace ℝ (Fin n) := fun i ↦ (e i : EuclideanSpace ℝ (Fin n))
    have hinj : Function.Injective x := fun i j hij ↦ e.injective (Subtype.ext hij)
    have hx_mem : ∀ i, x i ∈ C ∩ closedBall y (Real.sqrt (n * N)) := fun i ↦
      hS_sub ((hS_fin.mem_toFinset).mp (e i).2)
    have hy_in : y ∈ ⋂ i : Fin L, closedBall (x i) (Real.sqrt (n * N)) := by
      rw [mem_iInter]
      intro i
      simpa [mem_closedBall, dist_comm] using (hx_mem i).2
    rw [hempty x hinj (fun i ↦ (hx_mem i).1)] at hy_in
    exact hy_in

/-- Equivalence between `(N, L - 1)`-multiple packing and strict lower bound on every $L$-subset's
squared Chebyshev radius ( / line 870): for $L \ge 1$ and $N \ge 0$,
`IsMultiplePacking n N L C ↔ ∀ S ⊆ C, S.card = L → n * N < finsetChebyshevRadSq S`. -/
theorem isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt {n L : ℕ} (hL : 1 ≤ L)
    {N : ℝ} (hN : 0 ≤ N) (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsMultiplePacking n N L C ↔
      ∀ S : Finset (EuclideanSpace ℝ (Fin n)),
        (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C → S.card = L → n * N < finsetChebyshevRadSq S := by
  have hnN : 0 ≤ (n : ℝ) * N := mul_nonneg (Nat.cast_nonneg n) hN
  rw [isMultiplePacking_iff_iInter_closedBall_empty hL]
  constructor
  · intro hempty S hS_sub hS_card
    let x : Fin S.card → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ (S.equivFin.symm i : EuclideanSpace ℝ (Fin n))
    have hS_pos : 0 < S.card := hS_card ▸ hL
    obtain ⟨y, hy, _⟩ := exists_chebyshevCenter hS_pos x
    by_contra hle
    rw [not_lt] at hle
    let eL : Fin L ≃ Fin S.card := finCongr hS_card.symm
    let xL : Fin L → EuclideanSpace ℝ (Fin n) := x ∘ eL
    have hinj : Function.Injective xL := fun i j hij ↦
      eL.injective (S.equivFin.symm.injective (Subtype.ext hij))
    have hxC : ∀ i, xL i ∈ C := fun i ↦ hS_sub (S.equivFin.symm (eL i)).2
    have hy_mem : y ∈ ⋂ i : Fin L, closedBall (xL i) (Real.sqrt (n * N)) := by
      rw [mem_iInter]
      intro i
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      have hi : ‖xL i - y‖ ^ 2 ≤ n * N := (hy (eL i)).trans hle
      exact Real.le_sqrt_of_sq_le hi
    rw [hempty xL hinj hxC] at hy_mem
    exact hy_mem
  · intro hgt x hinj hxC
    classical
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_iInter] at hy
    let S : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image x
    have hS_sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C := by
      intro z hz
      rw [Finset.coe_image, Finset.coe_univ, image_univ] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hxC i
    have hS_card : S.card = L := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let e : Fin L ≃ S := Equiv.ofBijective
      (fun i ↦ ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
      ⟨fun i j hij ↦ hinj (Subtype.ext_iff.mp hij), fun ⟨z, hz⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨i, rfl⟩⟩
    have hrad_le : finsetChebyshevRadSq S ≤ n * N := by
      rw [finsetChebyshevRadSq_eq_of_equiv S e]
      refine listChebyshevRadSq_le_of_forall_le hL y fun i ↦ ?_
      have hdist : ‖x i - y‖ ≤ Real.sqrt (n * N) := by
        have hi := hy i
        rwa [mem_closedBall, dist_comm, dist_eq_norm] at hi
      calc ‖(e i : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2
        _ = ‖x i - y‖ ^ 2 := rfl
        _ ≤ Real.sqrt (n * N) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x i - y)]) hdist
        _ = n * N := Real.sq_sqrt hnN
    exact (hgt S hS_sub hS_card).not_ge hrad_le

/-- For a finite code $\mathcal{C}$ (with $L \ge 1$ and $N \ge 0$), `IsMultiplePacking n N L C`
holds iff `ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C` (line 870). -/
theorem isMultiplePacking_iff_lt_codeChebyshevRadSq_of_finite {n L : ℕ} (hL : 1 ≤ L)
    {N : ℝ} (hN : 0 ≤ N) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : C.Finite) :
    IsMultiplePacking n N L C ↔ ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C := by
  classical
  have hnN : 0 ≤ (n : ℝ) * N := mul_nonneg (Nat.cast_nonneg n) hN
  rw [isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt hL hN, codeChebyshevRadSq_def]
  let P : Finset (EuclideanSpace ℝ (Fin n)) → Prop :=
    fun S ↦ (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C ∧ S.card = L
  let F : Finset (Finset (EuclideanSpace ℝ (Fin n))) :=
    hC.toFinset.powerset.filter fun S ↦ S.card = L
  have hmem_F : ∀ S, S ∈ F ↔ P S := fun S ↦ by
    simp only [F, P, Finset.mem_filter, Finset.mem_powerset]
    exact and_congr_left fun _ ↦ by rw [← Finset.coe_subset, Finite.coe_toFinset]
  have hiInf_eq : (⨅ (S : Finset (EuclideanSpace ℝ (Fin n)))
      (_ : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C) (_ : S.card = L),
        ENNReal.ofReal (finsetChebyshevRadSq S)) =
      ⨅ S ∈ F, ENNReal.ofReal (finsetChebyshevRadSq S) :=
    le_antisymm
      (le_iInf₂ fun S hSF ↦
        let ⟨h1, h2⟩ := (hmem_F S).mp hSF; iInf₂_le_of_le S h1 (iInf_le _ h2))
      (le_iInf₂ fun S h1 ↦ le_iInf fun h2 ↦ iInf₂_le S ((hmem_F S).mpr ⟨h1, h2⟩))
  rw [hiInf_eq]
  by_cases hF : F.Nonempty
  · obtain ⟨S₀, hS₀, hmin⟩ := F.exists_min_image
      (fun S ↦ ENNReal.ofReal (finsetChebyshevRadSq S)) hF
    have hmin_eq : (⨅ S ∈ F, ENNReal.ofReal (finsetChebyshevRadSq S)) =
        ENNReal.ofReal (finsetChebyshevRadSq S₀) :=
      le_antisymm (iInf₂_le S₀ hS₀) (le_iInf₂ fun S hS ↦ hmin S hS)
    rw [hmin_eq]
    exact ⟨fun hall ↦ let ⟨h1, h2⟩ := (hmem_F S₀).mp hS₀
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnN).mpr (hall S₀ h1 h2),
      fun hlt S h1 h2 ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnN).mp
        (hlt.trans_le (hmin S ((hmem_F S).mpr ⟨h1, h2⟩)))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hF; rw [hF]
    simp only [Finset.notMem_empty, iInf_false, iInf_top, ENNReal.ofReal_lt_top, iff_true]
    intro S h1 h2
    exact absurd (hF ▸ (hmem_F S).mpr ⟨h1, h2⟩) (Finset.notMem_empty S)

/-- Unconditional implication: if `ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C` ($L \ge 1$,
$N \ge 0$), then $\mathcal{C}$ is an $(N, L - 1)$-multiple packing. -/
theorem isMultiplePacking_of_lt_codeChebyshevRadSq {n L : ℕ} (hL : 1 ≤ L)
    {N : ℝ} (hN : 0 ≤ N) {C : Set (EuclideanSpace ℝ (Fin n))}
    (h : ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C) :
    IsMultiplePacking n N L C := by
  have hnN : 0 ≤ (n : ℝ) * N := mul_nonneg (Nat.cast_nonneg n) hN
  rw [isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt hL hN]
  intro S hS_sub hS_card
  have hle : codeChebyshevRadSq n L C ≤ ENNReal.ofReal (finsetChebyshevRadSq S) := by
    rw [codeChebyshevRadSq_def]
    exact iInf₂_le_of_le S hS_sub (iInf_le _ hS_card)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnN).mp (h.trans_le hle)

/-- Equivalence of `IsMultiplePacking` with `ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C` on
finite codes (line 870). -/
theorem isMultiplePacking_iff_lt_codeChebyshevRadSq {n L : ℕ} (hL : 1 ≤ L)
    {N : ℝ} (hN : 0 ≤ N) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : C.Finite) :
    IsMultiplePacking n N L C ↔ ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C :=
  isMultiplePacking_iff_lt_codeChebyshevRadSq_of_finite hL hN hC

/-- **Erratum counterexample for line 870 (`multipack-ppp-journal-mod2.tex:870`)**:
Without finiteness of $\mathcal{C}$, `IsMultiplePacking n N 2 C` does **not** imply
`ENNReal.ofReal (n * N) < codeChebyshevRadSq n 2 C`. For every $n \ge 1$ and $N > 0$, the
infinite code $\mathcal{C} = \{M k e_0\} \cup \{(M k + 2\sqrt{nN} + (k + 1)^{-1}) e_0\}$
($M = 10(\sqrt{nN} + 1)$) is an $(N, 1)$-multiple packing satisfying
`codeChebyshevRadSq n 2 C = ENNReal.ofReal (n * N)`. -/
theorem exists_isMultiplePacking_codeChebyshevRadSq_eq {n : ℕ} (hn : 1 ≤ n)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      IsMultiplePacking n N 2 C ∧
        codeChebyshevRadSq n 2 C = ENNReal.ofReal ((n : ℝ) * N) := by
  classical
  have hnN_pos : 0 < (n : ℝ) * N := mul_pos (Nat.cast_pos.mpr hn) hN
  let r : ℝ := Real.sqrt ((n : ℝ) * N)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnN_pos
  have hr_sq : r ^ 2 = (n : ℝ) * N := Real.sq_sqrt hnN_pos.le
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let M : ℝ := 10 * (r + 1)
  let coord : ℕ → Fin 2 → ℝ := fun k t ↦
    M * (k : ℝ) + if t = 0 then 0 else 2 * r + ((k : ℝ) + 1)⁻¹
  let pt : ℕ → Fin 2 → EuclideanSpace ℝ (Fin n) := fun k t ↦ coord k t • e₀
  let C : Set (EuclideanSpace ℝ (Fin n)) := {x | ∃ k t, x = pt k t}
  have hdist_pt : ∀ k₁ k₂ t₁ t₂,
      dist (pt k₁ t₁) (pt k₂ t₂) = |coord k₁ t₁ - coord k₂ t₂| := fun k₁ k₂ t₁ t₂ ↦ by
    rw [dist_eq_norm]; dsimp [pt]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have hcoord_lt : ∀ {k₁ k₂ : ℕ} {t₁ t₂ : Fin 2},
      k₁ < k₂ → 2 * r < coord k₂ t₂ - coord k₁ t₁ := fun {k₁ k₂ t₁ t₂} hlt ↦ by
    have hk1_le : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
    have hinv1 : ((k₁ : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
    have hup : coord k₁ t₁ ≤ M * (k₁ : ℝ) + 2 * r + 1 := by
      fin_cases t₁ <;> dsimp [coord] <;> linarith
    have hlo : M * ((k₁ : ℝ) + 1) ≤ coord k₂ t₂ := by
      have hmk : M * ((k₁ : ℝ) + 1) ≤ M * (k₂ : ℝ) :=
        mul_le_mul_of_nonneg_left hk1_le (by dsimp [M]; positivity)
      fin_cases t₂ <;> dsimp [coord] <;>
        linarith [(by positivity : (0 : ℝ) ≤ ((k₂ : ℝ) + 1)⁻¹)]
    dsimp [M] at hup hlo; linarith
  have hcoord_sep : ∀ {k₁ k₂ : ℕ} {t₁ t₂ : Fin 2},
      (k₁, t₁) ≠ (k₂, t₂) → 2 * r < |coord k₁ t₁ - coord k₂ t₂| := fun {k₁ k₂ t₁ t₂} hne ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (hcoord_lt hlt).trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
    · have ht_ne : t₁ ≠ t₂ := fun h ↦ hne (congrArg (k₁, ·) h)
      fin_cases t₁ <;> fin_cases t₂
      · exact (ht_ne rfl).elim
      · have hpos : (0 : ℝ) < ((k₁ : ℝ) + 1)⁻¹ := by positivity
        dsimp [coord]; rw [abs_of_neg (by linarith)]; linarith
      · have hpos : (0 : ℝ) < ((k₁ : ℝ) + 1)⁻¹ := by positivity
        dsimp [coord]; rw [abs_of_pos (by linarith)]; linarith
      · exact (ht_ne rfl).elim
    · exact (hcoord_lt hgt).trans_le (le_abs_self _)
  have hpack : IsMultiplePacking n N 2 C := fun y ↦ by
    have hsubsing : (C ∩ closedBall y r).Subsingleton := by
      rintro u ⟨⟨k₁, t₁, rfl⟩, hu⟩ v ⟨⟨k₂, t₂, rfl⟩, hv⟩
      by_contra hne_pt
      have hgt : 2 * r < dist (pt k₁ t₁) (pt k₂ t₂) := hdist_pt .. ▸
        hcoord_sep fun h ↦ hne_pt (by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; rfl)
      linarith [mem_closedBall.mp hu, mem_closedBall'.mp hv,
        dist_triangle (pt k₁ t₁) y (pt k₂ t₂)]
    exact Set.encard_le_one_iff_subsingleton.mpr hsubsing
  refine ⟨C, hpack, le_antisymm ?_ ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδR : (0 : ℝ) < (δ : ℝ) := hδ
    obtain ⟨k, hk⟩ := exists_nat_gt ((r + 1) / (δ : ℝ))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv_le1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
    have hinv_eps : (r + 1) * ((k : ℝ) + 1)⁻¹ ≤ (δ : ℝ) := by
      have hk_lt : (r + 1) / (δ : ℝ) < (k : ℝ) + 1 := hk.trans (lt_add_one (k : ℝ))
      rw [div_lt_iff₀ hδR] at hk_lt
      rw [← div_eq_mul_inv, div_le_iff₀ hk_pos]
      linarith
    let S : Finset (EuclideanSpace ℝ (Fin n)) := {pt k 0, pt k 1}
    have hS_sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C := fun x hx ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨k, _, rfl⟩
    have hS_card : S.card = 2 := Finset.card_pair fun heq ↦ by
      have h0 : dist (pt k 0) (pt k 1) = 0 := by rw [heq, dist_self]
      rw [hdist_pt] at h0
      linarith [hcoord_sep (k₁ := k) (k₂ := k) (t₁ := 0) (t₂ := 1) (by simp)]
    let yk : EuclideanSpace ℝ (Fin n) := (M * (k : ℝ) + r + 2⁻¹ * ((k : ℝ) + 1)⁻¹) • e₀
    have hrad_S : finsetChebyshevRadSq S ≤ (n : ℝ) * N + (δ : ℝ) := by
      rw [finsetChebyshevRadSq]
      refine (listChebyshevRadSq_le_of_forall_le (by rw [hS_card]; norm_num) yk
        (r := (r + 2⁻¹ * ((k : ℝ) + 1)⁻¹) ^ 2) fun i ↦ ?_).trans (by
          have h2 : ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
            mul_le_of_le_one_right (by positivity) hinv_le1
          rw [add_sq, hr_sq]; nlinarith)
      have hiS := (S.equivFin.symm i).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiS
      rcases hiS with heq | heq <;> rw [heq]
      · have hsub : pt k 0 - yk = (-(r + 2⁻¹ * ((k : ℝ) + 1)⁻¹)) • e₀ := by
          dsimp [pt, yk, coord]; rw [← sub_smul]; ring_nf
        rw [hsub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs, neg_sq]
      · have hsub : pt k 1 - yk = (r + 2⁻¹ * ((k : ℝ) + 1)⁻¹) • e₀ := by
          dsimp [pt, yk, coord]; rw [← sub_smul]; ring_nf
        rw [hsub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
    have hle_S : codeChebyshevRadSq n 2 C ≤ ENNReal.ofReal (finsetChebyshevRadSq S) := by
      rw [codeChebyshevRadSq_def]; exact iInf₂_le_of_le S hS_sub (iInf_le _ hS_card)
    have hadd : ENNReal.ofReal ((n : ℝ) * N + (δ : ℝ)) =
        ENNReal.ofReal ((n : ℝ) * N) + (δ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add hnN_pos.le (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]
    exact hle_S.trans ((ENNReal.ofReal_le_ofReal hrad_S).trans_eq hadd)
  · rw [codeChebyshevRadSq_def]
    refine le_iInf₂ fun S hS_sub ↦ le_iInf fun hS_card ↦ ?_
    exact ENNReal.ofReal_le_ofReal ((isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt
      (by norm_num : 1 ≤ 2) hN.le C).mp hpack S hS_sub hS_card).le

/-- An **$(N, L - 1)$-average-radius multiple packing** (or $(N, L - 1)$-average-radius
list-decodable code, , line 859) is a subset
$\mathcal{C} \subseteq \mathbb{R}^n$ with $\overline{\mathrm{rad}}_L^2(\mathcal{C}) > nN$. -/
def IsAvgRadMultiplePacking (n : ℕ) (N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ENNReal.ofReal (n * N) < codeAvgRadSq n L C

/-- Definitional unfolding of `IsAvgRadMultiplePacking`. -/
@[simp, grind =]
theorem isAvgRadMultiplePacking_iff {n : ℕ} {N : ℝ} {L : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsAvgRadMultiplePacking n N L C ↔ ENNReal.ofReal (n * N) < codeAvgRadSq n L C := by rfl

/-- Every $(N, L - 1)$-average-radius multiple packing satisfies
$\mathrm{rad}_L^2(\mathcal{C}) > nN$ (line 885). -/
theorem IsAvgRadMultiplePacking.lt_codeChebyshevRadSq {n L : ℕ} {N : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (h : IsAvgRadMultiplePacking n N L C) :
    ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C :=
  h.trans_le (codeAvgRadSq_le_codeChebyshevRadSq n L C)

/-- Every $(N, L - 1)$-average-radius multiple packing ($L \ge 1$, $N \ge 0$) is a standard
$(N, L - 1)$-multiple packing ( / line 885). -/
theorem IsAvgRadMultiplePacking.isMultiplePacking {n L : ℕ} (hL : 1 ≤ L)
    {N : ℝ} (hN : 0 ≤ N) {C : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsAvgRadMultiplePacking n N L C) :
    IsMultiplePacking n N L C :=
  isMultiplePacking_of_lt_codeChebyshevRadSq hL hN h.lt_codeChebyshevRadSq

/-- Sufficient uniform-$L$-subset criterion for `IsAvgRadMultiplePacking`: if there exists
$\delta > 0$ such that every $L$-subset $S \subseteq \mathcal{C}$ satisfies
$\overline{\mathrm{rad}}^2(S) \ge nN + \delta$, then $\mathcal{C}$ is an
$(N, L - 1)$-average-radius multiple packing. -/
theorem isAvgRadMultiplePacking_of_forall_ge {n L : ℕ} {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ)
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hall : ∀ S : Finset (EuclideanSpace ℝ (Fin n)),
      (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ C → S.card = L → n * N + δ ≤ finsetAvgRadSq S) :
    IsAvgRadMultiplePacking n N L C := by
  have hnN : 0 ≤ (n : ℝ) * N := mul_nonneg (Nat.cast_nonneg n) hN
  rw [isAvgRadMultiplePacking_iff, codeAvgRadSq_def]
  have hlt : ENNReal.ofReal (n * N) < ENNReal.ofReal (n * N + δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact hlt.trans_le (le_iInf₂ fun S hsub ↦ le_iInf fun hcard ↦
    ENNReal.ofReal_le_ofReal (hall S hsub hcard))

end RadiiAndPackings

/-! ### 4. List-Decoding Capacities and Large-List Limits -/

section Capacities

/-- The **$(N, L - 1)$-average-radius list-decoding capacity** $\overline{C}_{L-1}(N)$
(, line 862), using the canonical hypercube rate
`cubePackingRate` (`\eqref{eqn:intro-rate-unbdd}`):
$$\overline{C}_{L-1}(N) = \limsup_{n \to \infty}
  \sup_{\mathcal{C} \subseteq \mathbb{R}^n : \overline{\mathrm{rad}}_L^2(\mathcal{C}) > nN}
  R(\mathcal{C}).$$ -/
def avgRadListDecodingCapacity (N : ℝ) (L : ℕ) : EReal :=
  limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
    (_ : IsAvgRadMultiplePacking n N L C), cubePackingRate n C) atTop

/-- Definitional unfolding of `avgRadListDecodingCapacity`. -/
theorem avgRadListDecodingCapacity_def (N : ℝ) (L : ℕ) :
    avgRadListDecodingCapacity N L =
      limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
        (_ : IsAvgRadMultiplePacking n N L C), cubePackingRate n C) atTop := by rfl

/-- The **$(N, L - 1)$-list-decoding capacity** (optimal multiple packing density) $C_{L-1}(N)$
(line 56 & line 873):
$$C_{L-1}(N) = \limsup_{n \to \infty}
  \sup_{\mathcal{C} \subseteq \mathbb{R}^n : \text{$(N, L-1)$-multiple packing}}
  R(\mathcal{C}).$$ -/
def listDecodingCapacity (N : ℝ) (L : ℕ) : EReal :=
  limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
    (_ : IsMultiplePacking n N L C), cubePackingRate n C) atTop

/-- Definitional unfolding of `listDecodingCapacity`. -/
theorem listDecodingCapacity_def (N : ℝ) (L : ℕ) :
    listDecodingCapacity N L =
      limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
        (_ : IsMultiplePacking n N L C), cubePackingRate n C) atTop := by rfl

/-- Variant of $C_{L-1}(N)$ quantified over codes satisfying the strict code-radius condition
$\mathrm{rad}_L^2(\mathcal{C}) > nN$. -/
def strictCodeRadCapacity (N : ℝ) (L : ℕ) : EReal :=
  limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
    (_ : ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C), cubePackingRate n C) atTop

/-- Definitional unfolding of `strictCodeRadCapacity`. -/
theorem strictCodeRadCapacity_def (N : ℝ) (L : ℕ) :
    strictCodeRadCapacity N L =
      limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
        (_ : ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C), cubePackingRate n C) atTop := by
  rfl

/-- Monotonicity $\overline{C}_{L-1}(N) \le \text{strictCodeRadCapacity}(N, L)$. -/
theorem avgRadListDecodingCapacity_le_strictCodeRadCapacity (N : ℝ) (L : ℕ) :
    avgRadListDecodingCapacity N L ≤ strictCodeRadCapacity N L := by
  rw [avgRadListDecodingCapacity_def, strictCodeRadCapacity]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  exact iSup₂_le fun C hC ↦ le_iSup₂_of_le C hC.lt_codeChebyshevRadSq le_rfl

/-- `strictCodeRadCapacity N L ≤ listDecodingCapacity N L` for $L \ge 1$ and $N \ge 0$. -/
theorem strictCodeRadCapacity_le_listDecodingCapacity {N : ℝ} (hN : 0 ≤ N) {L : ℕ} (hL : 1 ≤ L) :
    strictCodeRadCapacity N L ≤ listDecodingCapacity N L := by
  rw [strictCodeRadCapacity, listDecodingCapacity_def]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  exact iSup₂_le fun C hC ↦
    le_iSup₂_of_le C (isMultiplePacking_of_lt_codeChebyshevRadSq hL hN hC) le_rfl

/-- Fundamental capacity inequality $\overline{C}_{L-1}(N) \le C_{L-1}(N)$ for $L \ge 1$ and
$N \ge 0$. -/
theorem avgRadListDecodingCapacity_le_listDecodingCapacity {N : ℝ} (hN : 0 ≤ N)
    {L : ℕ} (hL : 1 ≤ L) :
    avgRadListDecodingCapacity N L ≤ listDecodingCapacity N L :=
  (avgRadListDecodingCapacity_le_strictCodeRadCapacity N L).trans
    (strictCodeRadCapacity_le_listDecodingCapacity hN hL)

/-- Monotonicity of `listDecodingCapacity N L` in list size $L$. -/
theorem listDecodingCapacity_mono_right (N : ℝ) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    listDecodingCapacity N L₁ ≤ listDecodingCapacity N L₂ := by
  rw [listDecodingCapacity_def, listDecodingCapacity_def]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  refine iSup₂_le fun C hC ↦ le_iSup₂_of_le C (fun y ↦ (hC y).trans ?_) le_rfl
  exact_mod_cast Nat.sub_le_sub_right hL 1

/-- Monotonicity of `avgRadListDecodingCapacity N L` in $N$ (antitone: larger noise $N$ gives
smaller capacity). -/
theorem avgRadListDecodingCapacity_antitone_left {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂) (L : ℕ) :
    avgRadListDecodingCapacity N₂ L ≤ avgRadListDecodingCapacity N₁ L := by
  rw [avgRadListDecodingCapacity_def, avgRadListDecodingCapacity_def]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  refine iSup₂_le fun C hC ↦ le_iSup₂_of_le C ?_ le_rfl
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg n))).trans_lt hC

/-- The **optimal normalized squared $(L - 1)$-average-radius list-decoding radius** at rate $R$,
normalized by blocklength $n$ so it is scale-comparable with $N$:
$$\overline{\mathrm{rad}}_L^2(R) = \limsup_{n \to \infty}
  \sup_{\mathcal{C} \subseteq \mathbb{R}^n : R(\mathcal{C}) \ge R}
  \frac{\overline{\mathrm{rad}}_L^2(\mathcal{C})}{n}.$$ -/
def optAvgRadSq (L : ℕ) (R : EReal) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
    (_ : R ≤ cubePackingRate n C), codeAvgRadSq n L C / (n : ℝ≥0∞)) atTop

/-- Definitional unfolding of `optAvgRadSq`. -/
theorem optAvgRadSq_def (L : ℕ) (R : EReal) :
    optAvgRadSq L R =
      limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
        (_ : R ≤ cubePackingRate n C), codeAvgRadSq n L C / (n : ℝ≥0∞)) atTop := by rfl

/-- The **optimal normalized squared $(L - 1)$-list-decoding radius** at rate $R$. -/
def optChebyshevRadSq (L : ℕ) (R : EReal) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
    (_ : R ≤ cubePackingRate n C), codeChebyshevRadSq n L C / (n : ℝ≥0∞)) atTop

/-- Definitional unfolding of `optChebyshevRadSq`. -/
theorem optChebyshevRadSq_def (L : ℕ) (R : EReal) :
    optChebyshevRadSq L R =
      limsup (fun n : ℕ ↦ ⨆ (C : Set (EuclideanSpace ℝ (Fin n)))
        (_ : R ≤ cubePackingRate n C), codeChebyshevRadSq n L C / (n : ℝ≥0∞)) atTop := by rfl

/-- `optAvgRadSq L R ≤ optChebyshevRadSq L R` for every $L$ and $R$. -/
theorem optAvgRadSq_le_optChebyshevRadSq (L : ℕ) (R : EReal) :
    optAvgRadSq L R ≤ optChebyshevRadSq L R := by
  rw [optAvgRadSq, optChebyshevRadSq]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  refine iSup₂_le fun C hC ↦ le_iSup₂_of_le C hC ?_
  exact ENNReal.div_le_div_right (codeAvgRadSq_le_codeChebyshevRadSq n L C) _

/-- The **large-$L$ list-decoding capacity** $C_{\mathrm{LD}}(N) = \lim_{L \to \infty} C_{L-1}(N)$
(since $C_{L-1}(N)$ is monotone in $L$, the limit always exists in `EReal` and equals
$\sup_{L} C_{L-1}(N) = \limsup_{L \to \infty} C_{L-1}(N)$). -/
def largeListCapacity (N : ℝ) : EReal :=
  limsup (fun L : ℕ ↦ listDecodingCapacity N L) atTop

/-- Definitional unfolding of `largeListCapacity`. -/
theorem largeListCapacity_def (N : ℝ) :
    largeListCapacity N = limsup (fun L : ℕ ↦ listDecodingCapacity N L) atTop := by rfl

/-- Since `listDecodingCapacity N L` is monotone in $L$, it converges to `largeListCapacity N` as
$L \to \infty$. -/
theorem tendsto_listDecodingCapacity_largeListCapacity (N : ℝ) :
    Tendsto (fun L : ℕ ↦ listDecodingCapacity N L) atTop (𝓝 (largeListCapacity N)) := by
  have hmono : Monotone (fun L : ℕ ↦ listDecodingCapacity N L) :=
    fun _ _ h ↦ listDecodingCapacity_mono_right N h
  have ht := tendsto_atTop_iSup hmono
  have heq : (⨆ L : ℕ, listDecodingCapacity N L) = largeListCapacity N :=
    (ht.limsup_eq).symm
  rwa [heq] at ht

/-- The **large-$L$ average-radius list-decoding capacity**
$\overline{C}_{\mathrm{LD}}(N) = \limsup_{L \to \infty} \overline{C}_{L-1}(N)$. -/
def avgRadLargeListCapacity (N : ℝ) : EReal :=
  limsup (fun L : ℕ ↦ avgRadListDecodingCapacity N L) atTop

/-- Definitional unfolding of `avgRadLargeListCapacity`. -/
theorem avgRadLargeListCapacity_def (N : ℝ) :
    avgRadLargeListCapacity N = limsup (fun L : ℕ ↦ avgRadListDecodingCapacity N L) atTop := by rfl

/-- `avgRadLargeListCapacity N ≤ largeListCapacity N` for $N \ge 0$. -/
theorem avgRadLargeListCapacity_le_largeListCapacity {N : ℝ} (hN : 0 ≤ N) :
    avgRadLargeListCapacity N ≤ largeListCapacity N := by
  rw [avgRadLargeListCapacity, largeListCapacity]
  refine limsup_le_limsup ((eventually_ge_atTop 1).mono fun L hL ↦
    avgRadListDecodingCapacity_le_listDecodingCapacity hN hL)
    (by isBoundedDefault) (by isBoundedDefault)

end Capacities

end Papers.arxiv_2211_04407
