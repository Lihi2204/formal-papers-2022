module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuen-Wai Ng, Xiao Yao, "Rationality of
   meromorphic functions between real algebraic sets in the plane", arXiv:2204.06753,
   https://arxiv.org/abs/2204.06753, DOI: https://doi.org/10.1090/proc/16109. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.Basic
public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.SlitContinuation
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.DavisPollak
import PaperLib.Analysis.Complex.PolynomialRootBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Standing Definitions for `arXiv:2204.06753`

Core definitions and foundational API lemmas for the formalization of Tuen-Wai Ng and Xiao Yao,
*Rationality of meromorphic functions between real algebraic sets in the plane*
(`arXiv:2204.06753`, Proc. Amer. Math. Soc., DOI `10.1090/proc/16109`).

## Main declarations

* `Papers.arxiv_2204_06753.IsNonConstantMeromorphic`: meromorphic functions on `ℂ` taking at
  least two distinct values on their analytic locus, together with equivalence to not being
  codiscretely constant.
* `Papers.arxiv_2204_06753.IsSchwarzFunctionOn`: holomorphic Schwarz reflection function of a
  planar real algebraic curve on an open domain, with local existence and uniqueness at regular
  points.
* `Papers.arxiv_2204_06753.HasFiniteSchwarzLimitAtInfty`: asymptotic finiteness condition
  `\label{condition a}` along the complement of a slit.
* `Papers.arxiv_2204_06753.IsEllipticFunction`, `Papers.arxiv_2204_06753.IsRationalOfExp`,
  `Papers.arxiv_2204_06753.IsInClassW`, `Papers.arxiv_2204_06753.IsTranscendentalMeromorphic`:
  Weierstrass's class `W` and transcendentality of meromorphic functions.
* `Papers.arxiv_2204_06753.IsStraightLineSegment`: closed non-degenerate straight line segments
  in `ℂ`, together with the characterization of non-degenerate continua lying on a Euclidean line.

## Source correspondence

Corresponds to the compiled Section 1 definitions in
`arxiv_version.tex` (`arXiv:2204.06753`):

* Definition of Schwarz function (lines 117–121): `IsSchwarzFunctionOn`,
  `exists_local_schwarzFunctionOn`, `eqOn_of_isSchwarzFunctionOn`.
* Condition (1.1) (`\label{condition a}`, lines 146–149): `HasFiniteSchwarzLimitAtInfty`.
* Class `W` (lines 168–171): `IsEllipticFunction`, `IsRationalOfExp`, `IsInClassW`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06753

open Bornology Complex Filter Metric MvPolynomial Polynomial Set Topology

/-- A meromorphic function on `ℂ` is non-constant if it takes at least two distinct values at
points where it is analytic. -/
def IsNonConstantMeromorphic (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ∃ w₁ w₂ : ℂ, AnalyticAt ℂ f w₁ ∧ AnalyticAt ℂ f w₂ ∧ f w₁ ≠ f w₂

/-- Definitional unfolding of `IsNonConstantMeromorphic`. -/
theorem isNonConstantMeromorphic_def (f : ℂ → ℂ) :
    IsNonConstantMeromorphic f =
      (Meromorphic f ∧ ∃ w₁ w₂ : ℂ, AnalyticAt ℂ f w₁ ∧ AnalyticAt ℂ f w₂ ∧ f w₁ ≠ f w₂) := by
  rfl

/-- Characterization of `IsNonConstantMeromorphic`. -/
@[simp]
theorem isNonConstantMeromorphic_iff (f : ℂ → ℂ) :
    IsNonConstantMeromorphic f ↔
      Meromorphic f ∧ ∃ w₁ w₂ : ℂ, AnalyticAt ℂ f w₁ ∧ AnalyticAt ℂ f w₂ ∧ f w₁ ≠ f w₂ := by
  exact Iff.rfl

/-- A meromorphic function on `ℂ` is non-constant on its analytic locus iff it is not
codiscretely equal to a constant. -/
theorem isNonConstantMeromorphic_iff_not_eventuallyEq_const {f : ℂ → ℂ} (hf : Meromorphic f) :
    IsNonConstantMeromorphic f ↔ ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  rw [isNonConstantMeromorphic_iff]
  constructor
  · rintro ⟨_, w₁, w₂, hw₁, hw₂, hne⟩ ⟨c, hc⟩
    have hmem : {z : ℂ | f z = c} ∈ codiscrete ℂ := hc
    have h1 : f =ᶠ[𝓝[≠] w₁] fun _ ↦ c := by
      have h := Filter.disjoint_principal_right.mp (mem_codiscrete.mp hmem w₁)
      rwa [compl_compl] at h
    have h2 : f =ᶠ[𝓝[≠] w₂] fun _ ↦ c := by
      have h := Filter.disjoint_principal_right.mp (mem_codiscrete.mp hmem w₂)
      rwa [compl_compl] at h
    have heq₁ : f w₁ = c :=
      tendsto_nhds_unique hw₁.continuousAt.continuousWithinAt (tendsto_const_nhds.congr' h1.symm)
    have heq₂ : f w₂ = c :=
      tendsto_nhds_unique hw₂.continuousAt.continuousWithinAt (tendsto_const_nhds.congr' h2.symm)
    exact hne (heq₁.trans heq₂.symm)
  · intro hnc
    refine ⟨hf, ?_⟩
    by_contra hconst
    push Not at hconst
    have hcount : {z : ℂ | AnalyticAt ℂ f z}ᶜ.Countable := hf.countable_compl_analyticAt
    have hne_an : {z : ℂ | AnalyticAt ℂ f z}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have huniv : (Set.univ : Set ℂ).Countable := by
        simpa [hempty] using hcount
      have hreal : (Set.univ : Set ℝ).Countable := by
        have hpre : (Complex.ofReal ⁻¹' (Set.univ : Set ℂ)).Countable :=
          huniv.preimage Complex.ofReal_injective
        simpa using hpre
      exact Cardinal.not_countable_real hreal
    obtain ⟨w₀, hw₀⟩ := hne_an
    refine hnc ⟨f w₀, ?_⟩
    rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscrete]
    intro z
    rw [Filter.disjoint_principal_right]
    filter_upwards [(hf z).eventually_analyticAt] with y hy
    simpa [Set.mem_compl_iff] using hconst y w₀ hy hw₀

/-- A holomorphic function `S : ℂ → ℂ` on an open set `U` is a *Schwarz function* (or *Schwarz
reflection function*) for the planar real algebraic curve defined by `P ∈ ℝ[x, y]` on `U` if `S`
is analytic on `U`, satisfies the complexified algebraic equation `Q_P(z, S z) = 0` on `U`, and
agrees with complex conjugation on `U ∩ realPolyZeroLocus P`. -/
def IsSchwarzFunctionOn (P : MvPolynomial (Fin 2) ℝ) (U : Set ℂ) (S : ℂ → ℂ) : Prop :=
  IsOpen U ∧ AnalyticOnNhd ℂ S U ∧
  (∀ z ∈ U, MvPolynomial.eval ![z, S z] (Complex.complexifyRealPoly P) = 0) ∧
  (∀ z ∈ U ∩ Complex.realPolyZeroLocus P, S z = starRingEnd ℂ z)

/-- Definitional unfolding of `IsSchwarzFunctionOn`. -/
theorem isSchwarzFunctionOn_def (P : MvPolynomial (Fin 2) ℝ) (U : Set ℂ) (S : ℂ → ℂ) :
    IsSchwarzFunctionOn P U S =
      (IsOpen U ∧ AnalyticOnNhd ℂ S U ∧
        (∀ z ∈ U, MvPolynomial.eval ![z, S z] (Complex.complexifyRealPoly P) = 0) ∧
        (∀ z ∈ U ∩ Complex.realPolyZeroLocus P, S z = starRingEnd ℂ z)) := by
  rfl

/-- Characterization of `IsSchwarzFunctionOn`. -/
@[simp]
theorem isSchwarzFunctionOn_iff (P : MvPolynomial (Fin 2) ℝ) (U : Set ℂ) (S : ℂ → ℂ) :
    IsSchwarzFunctionOn P U S ↔
      IsOpen U ∧ AnalyticOnNhd ℂ S U ∧
      (∀ z ∈ U, MvPolynomial.eval ![z, S z] (Complex.complexifyRealPoly P) = 0) ∧
      (∀ z ∈ U ∩ Complex.realPolyZeroLocus P, S z = starRingEnd ℂ z) := by
  exact Iff.rfl

/-- Local existence of the holomorphic Schwarz function at any regular point of a planar real
algebraic curve. -/
theorem exists_local_schwarzFunctionOn {P : MvPolynomial (Fin 2) ℝ} {z₀ : ℂ}
    (hreg : Complex.IsRegularPointOfRealPoly P z₀) :
    ∃ (r : ℝ) (S : ℂ → ℂ),
      0 < r ∧ IsSchwarzFunctionOn P (Metric.ball z₀ r) S ∧ S z₀ = starRingEnd ℂ z₀ := by
  obtain ⟨r, S, hr, hSan, hSz₀, hQ, ⟨r', hr', hr'r, hconj⟩, _⟩ :=
    Complex.exists_local_schwarzFunction_at_regularPoint hreg
  have hsub : Metric.ball z₀ r' ⊆ Metric.ball z₀ r := Metric.ball_subset_ball hr'r
  exact ⟨r', S, hr',
    ⟨Metric.isOpen_ball, hSan.mono hsub, fun z hz ↦ hQ z (hsub hz), hconj⟩, hSz₀⟩

/-- Local uniqueness of the Schwarz function on any preconnected open neighborhood `U` containing
an accumulation point of `U ∩ realPolyZeroLocus P`. -/
theorem eqOn_of_isSchwarzFunctionOn {P : MvPolynomial (Fin 2) ℝ} {U : Set ℂ}
    (hUc : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hacc : AccPt z₀ (Filter.principal (U ∩ Complex.realPolyZeroLocus P)))
    {S₁ S₂ : ℂ → ℂ} (hS₁ : IsSchwarzFunctionOn P U S₁) (hS₂ : IsSchwarzFunctionOn P U S₂) :
    Set.EqOn S₁ S₂ U :=
  Complex.eqOn_of_eq_conj_of_accPt hUc hz₀ hacc hS₁.2.1 hS₂.2.1 hS₁.2.2.2 hS₂.2.2.2

/-- Asymptotic finiteness condition at infinity: some analytic branch `S` of the algebraic
Schwarz function of the planar real algebraic curve `realPolyZeroLocus P` on the complement of a
slit `γ` converges to a finite complex limit `c ∈ ℂ` as `z → ∞` with `z ∉ slitRange γ`. -/
def HasFiniteSchwarzLimitAtInfty (P : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ (γ : ℝ → ℂ) (S : ℂ → ℂ) (c : ℂ),
    Complex.IsSlit γ ∧
    AnalyticOnNhd ℂ S (Complex.slitRange γ)ᶜ ∧
    (∀ z ∈ (Complex.slitRange γ)ᶜ,
      MvPolynomial.eval ![z, S z] (Complex.complexifyRealPoly P) = 0) ∧
    Filter.Tendsto S (Bornology.cobounded ℂ ⊓ Filter.principal (Complex.slitRange γ)ᶜ) (nhds c)

/-- Definitional unfolding of `HasFiniteSchwarzLimitAtInfty`. -/
theorem hasFiniteSchwarzLimitAtInfty_def (P : MvPolynomial (Fin 2) ℝ) :
    HasFiniteSchwarzLimitAtInfty P =
      (∃ (γ : ℝ → ℂ) (S : ℂ → ℂ) (c : ℂ),
        Complex.IsSlit γ ∧
        AnalyticOnNhd ℂ S (Complex.slitRange γ)ᶜ ∧
        (∀ z ∈ (Complex.slitRange γ)ᶜ,
          MvPolynomial.eval ![z, S z] (Complex.complexifyRealPoly P) = 0) ∧
        Filter.Tendsto S (Bornology.cobounded ℂ ⊓ Filter.principal (Complex.slitRange γ)ᶜ)
          (nhds c)) := by
  rfl

/-- Characterization of `HasFiniteSchwarzLimitAtInfty`. -/
@[simp]
theorem hasFiniteSchwarzLimitAtInfty_iff (P : MvPolynomial (Fin 2) ℝ) :
    HasFiniteSchwarzLimitAtInfty P ↔
      ∃ (γ : ℝ → ℂ) (S : ℂ → ℂ) (c : ℂ),
        Complex.IsSlit γ ∧
        AnalyticOnNhd ℂ S (Complex.slitRange γ)ᶜ ∧
        (∀ z ∈ (Complex.slitRange γ)ᶜ,
          MvPolynomial.eval ![z, S z] (Complex.complexifyRealPoly P) = 0) ∧
        Filter.Tendsto S (Bornology.cobounded ℂ ⊓ Filter.principal (Complex.slitRange γ)ᶜ)
          (nhds c) := by
  exact Iff.rfl

/-- A meromorphic function on `ℂ` is *elliptic* if it is doubly periodic (off a discrete set)
with respect to the rank-2 lattice of some `PeriodPair`. -/
def IsEllipticFunction (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧
  ∃ L : PeriodPair, ∀ ω ∈ L.lattice, (fun z : ℂ ↦ f (z + ω)) =ᶠ[codiscrete ℂ] f

/-- Definitional unfolding of `IsEllipticFunction`. -/
theorem isEllipticFunction_def (f : ℂ → ℂ) :
    IsEllipticFunction f =
      (Meromorphic f ∧
        ∃ L : PeriodPair, ∀ ω ∈ L.lattice, (fun z : ℂ ↦ f (z + ω)) =ᶠ[codiscrete ℂ] f) := by
  rfl

/-- Characterization of `IsEllipticFunction`. -/
@[simp]
theorem isEllipticFunction_iff (f : ℂ → ℂ) :
    IsEllipticFunction f ↔
      Meromorphic f ∧
      ∃ L : PeriodPair, ∀ ω ∈ L.lattice, (fun z : ℂ ↦ f (z + ω)) =ᶠ[codiscrete ℂ] f := by
  exact Iff.rfl

/-- Any meromorphic function that is strictly periodic with respect to every element of
`L.lattice` is elliptic. -/
theorem isEllipticFunction_of_periodic {f : ℂ → ℂ} (hf : Meromorphic f) (L : PeriodPair)
    (hper : ∀ ω ∈ L.lattice, Function.Periodic f ω) : IsEllipticFunction f :=
  ⟨hf, L, fun ω hω ↦ Filter.Eventually.of_forall (hper ω hω)⟩

/-- A function `f : ℂ → ℂ` is a *rational function of one exponential* if `f z = R(exp (α * z))`
off a discrete set for some rational function `R ∈ ℂ(u)` and nonzero complex number `α ≠ 0`. -/
def IsRationalOfExp (f : ℂ → ℂ) : Prop :=
  ∃ (R : RatFunc ℂ) (α : ℂ), α ≠ 0 ∧
    f =ᶠ[codiscrete ℂ] fun z : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * z))

/-- Definitional unfolding of `IsRationalOfExp`. -/
theorem isRationalOfExp_def (f : ℂ → ℂ) :
    IsRationalOfExp f =
      (∃ (R : RatFunc ℂ) (α : ℂ), α ≠ 0 ∧
        f =ᶠ[codiscrete ℂ] fun z : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * z))) := by
  rfl

/-- Characterization of `IsRationalOfExp`. -/
@[simp]
theorem isRationalOfExp_iff (f : ℂ → ℂ) :
    IsRationalOfExp f ↔
      ∃ (R : RatFunc ℂ) (α : ℂ), α ≠ 0 ∧
        f =ᶠ[codiscrete ℂ] fun z : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * z)) := by
  exact Iff.rfl

/-- Every rational function of a single exponential is meromorphic on `ℂ`. -/
theorem IsRationalOfExp.meromorphic {f : ℂ → ℂ} (hf : IsRationalOfExp f) : Meromorphic f := by
  obtain ⟨R, α, _, hfeq⟩ := hf
  intro z
  have hmem : {w : ℂ | f w = ValueDistribution.evalRatFunc R (Complex.exp (α * w))} ∈
      codiscrete ℂ := hfeq
  have hev : f =ᶠ[𝓝[≠] z] fun w : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * w)) := by
    have h := Filter.disjoint_principal_right.mp (mem_codiscrete.mp hmem z)
    rwa [compl_compl] at h
  have hexp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (α * w)) z :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦ R.num.eval (Complex.exp (α * w))) z :=
    (AnalyticOnNhd.eval_polynomial R.num _ (Set.mem_univ _)).comp hexp
  have hden : AnalyticAt ℂ (fun w : ℂ ↦ R.denom.eval (Complex.exp (α * w))) z :=
    (AnalyticOnNhd.eval_polynomial R.denom _ (Set.mem_univ _)).comp hexp
  have hmero_rhs :
      MeromorphicAt (fun w : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * w))) z := by
    have hfun : (fun w : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * w))) =
        fun w : ℂ ↦ R.num.eval (Complex.exp (α * w)) / R.denom.eval (Complex.exp (α * w)) := by
      ext w
      exact ValueDistribution.evalRatFunc_def R (Complex.exp (α * w))
    rw [hfun]
    exact hnum.meromorphicAt.div hden.meromorphicAt
  exact hmero_rhs.congr hev.symm

/-- Weierstrass's *class `W`* of meromorphic functions on `ℂ`: elliptic functions, rational
functions of a single exponential `exp (α * z)` (`α ≠ 0`), and rational functions in `z`. -/
def IsInClassW (f : ℂ → ℂ) : Prop :=
  IsEllipticFunction f ∨ IsRationalOfExp f ∨ ValueDistribution.IsRationalFunction f

/-- Definitional unfolding of `IsInClassW`. -/
theorem isInClassW_def (f : ℂ → ℂ) :
    IsInClassW f =
      (IsEllipticFunction f ∨ IsRationalOfExp f ∨ ValueDistribution.IsRationalFunction f) := by
  rfl

/-- Characterization of `IsInClassW`. -/
@[simp]
theorem isInClassW_iff (f : ℂ → ℂ) :
    IsInClassW f ↔
      IsEllipticFunction f ∨ IsRationalOfExp f ∨ ValueDistribution.IsRationalFunction f := by
  exact Iff.rfl

/-- Every function in class `W` is meromorphic on `ℂ`. -/
theorem IsInClassW.meromorphic {f : ℂ → ℂ} (hf : IsInClassW f) : Meromorphic f := by
  rcases hf with hell | hexp | hrat
  · exact hell.1
  · exact hexp.meromorphic
  · exact hrat.meromorphic

/-- A meromorphic function on `ℂ` is *transcendental* if it is not a rational function. -/
def IsTranscendentalMeromorphic (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ¬ ValueDistribution.IsRationalFunction f

/-- Definitional unfolding of `IsTranscendentalMeromorphic`. -/
theorem isTranscendentalMeromorphic_def (f : ℂ → ℂ) :
    IsTranscendentalMeromorphic f =
      (Meromorphic f ∧ ¬ ValueDistribution.IsRationalFunction f) := by
  rfl

/-- Characterization of `IsTranscendentalMeromorphic`. -/
@[simp]
theorem isTranscendentalMeromorphic_iff (f : ℂ → ℂ) :
    IsTranscendentalMeromorphic f ↔
      Meromorphic f ∧ ¬ ValueDistribution.IsRationalFunction f := by
  exact Iff.rfl

/-- Every transcendental meromorphic function is non-constant on its analytic locus. -/
theorem IsTranscendentalMeromorphic.isNonConstantMeromorphic {f : ℂ → ℂ}
    (hf : IsTranscendentalMeromorphic f) : IsNonConstantMeromorphic f := by
  rw [isNonConstantMeromorphic_iff_not_eventuallyEq_const hf.1]
  rintro ⟨c, hc⟩
  apply hf.2
  rw [ValueDistribution.isRationalFunction_def]
  refine ⟨RatFunc.C c, hc.mono fun z hz ↦ ?_⟩
  simpa [ValueDistribution.evalRatFunc_C] using hz

/-- A subset `A ⊆ ℂ` is a *non-degenerate straight line segment* if `A = segment ℝ p q` for two
distinct complex numbers `p ≠ q`. -/
def IsStraightLineSegment (A : Set ℂ) : Prop :=
  ∃ p q : ℂ, p ≠ q ∧ A = segment ℝ p q

/-- Definitional unfolding of `IsStraightLineSegment`. -/
theorem isStraightLineSegment_def (A : Set ℂ) :
    IsStraightLineSegment A = (∃ p q : ℂ, p ≠ q ∧ A = segment ℝ p q) := by
  rfl

/-- Characterization of `IsStraightLineSegment`. -/
@[simp]
theorem isStraightLineSegment_iff (A : Set ℂ) :
    IsStraightLineSegment A ↔ ∃ p q : ℂ, p ≠ q ∧ A = segment ℝ p q := by
  exact Iff.rfl

/-- Every non-degenerate straight line segment is a non-degenerate continuum in `ℂ`. -/
theorem IsStraightLineSegment.isNonDegenerateContinuum {A : Set ℂ} (hA : IsStraightLineSegment A) :
    Complex.IsNonDegenerateContinuum A := by
  obtain ⟨p, q, hpq, rfl⟩ := hA
  rw [Complex.isNonDegenerateContinuum_def]
  have hcomp : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  exact ⟨hcomp, (convex_segment p q).isConnected ⟨p, left_mem_segment ℝ p q⟩,
    ⟨p, left_mem_segment ℝ p q, q, right_mem_segment ℝ p q, hpq⟩⟩

/-- Any non-degenerate continuum `A ⊆ ℂ` satisfying an affine antiholomorphic relation
`conj z = a * z + b` for all `z ∈ A` is a non-degenerate closed straight line segment. -/
theorem isStraightLineSegment_of_isNonDegenerateContinuum_of_eq_affine_conj
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    {a b : ℂ} (hline : ∀ z ∈ A, starRingEnd ℂ z = a * z + b) :
    IsStraightLineSegment A := by
  rw [Complex.isNonDegenerateContinuum_def] at hA
  obtain ⟨hcomp, hconn, z₁, hz₁, z₂, hz₂, h12⟩ := hA
  have hv : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have ha : starRingEnd ℂ (z₂ - z₁) = a * (z₂ - z₁) := by
    rw [map_sub, hline z₂ hz₂, hline z₁ hz₁]
    ring
  let φ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * (z₂ - z₁)
  let ψ : ℂ → ℝ := fun z ↦ ((z - z₁) / (z₂ - z₁)).re
  have hφ_cont : Continuous φ := by fun_prop
  have hψ_cont : Continuous ψ := by fun_prop
  have hφψ : ∀ z ∈ A, φ (ψ z) = z := by
    intro z hz
    have hsub : starRingEnd ℂ (z - z₁) = a * (z - z₁) := by
      rw [map_sub, hline z hz, hline z₁ hz₁]
      ring
    have hconj_ratio : starRingEnd ℂ ((z - z₁) / (z₂ - z₁)) = (z - z₁) / (z₂ - z₁) := by
      rw [map_div₀, hsub, ha]
      have ha_ne : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_mul] at ha
        exact hv ((map_eq_zero (starRingEnd ℂ)).mp ha)
      field_simp [ha_ne, hv]
    have him : ((z - z₁) / (z₂ - z₁)).im = 0 :=
      Complex.conj_eq_iff_im.mp hconj_ratio
    have hreal : (((z - z₁) / (z₂ - z₁)).re : ℂ) = (z - z₁) / (z₂ - z₁) := by
      apply Complex.ext
      · simp
      · simp [him]
    change z₁ + (((z - z₁) / (z₂ - z₁)).re : ℂ) * (z₂ - z₁) = z
    rw [hreal, div_mul_cancel₀ _ hv]
    ring
  let I : Set ℝ := ψ '' A
  have hI_comp : IsCompact I := hcomp.image hψ_cont
  have hI_conn : IsConnected I := hconn.image ψ hψ_cont.continuousOn
  have h0I : (0 : ℝ) ∈ I := ⟨z₁, hz₁, by simp [ψ]⟩
  have h1I : (1 : ℝ) ∈ I := ⟨z₂, hz₂, by simp [ψ, div_self hv]⟩
  have hI_ne : I.Nonempty := ⟨0, h0I⟩
  have hI_bddB : BddBelow I := hI_comp.bddBelow
  have hI_bddA : BddAbove I := hI_comp.bddAbove
  let s : ℝ := sInf I
  let t : ℝ := sSup I
  have hsI : s ∈ I := hI_comp.isClosed.csInf_mem hI_ne hI_bddB
  have htI : t ∈ I := hI_comp.isClosed.csSup_mem hI_ne hI_bddA
  have hst : s < t := by
    have hs0 : s ≤ 0 := csInf_le hI_bddB h0I
    have h1t : 1 ≤ t := le_csSup hI_bddA h1I
    linarith
  have hI_eq : I = Set.Icc s t := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨csInf_le hI_bddB hx, le_csSup hI_bddA hx⟩
    · exact hI_conn.isPreconnected.Icc_subset hsI htI
  have hA_eq : A = φ '' Set.Icc s t := by
    rw [← hI_eq]
    ext z
    constructor
    · intro hz
      exact ⟨ψ z, ⟨z, hz, rfl⟩, hφψ z hz⟩
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      rwa [hφψ w hw]
  refine ⟨φ s, φ t, ?_, ?_⟩
  · intro heq
    have hdiff : ((t - s : ℝ) : ℂ) * (z₂ - z₁) = 0 := by
      have h1 : φ t - φ s = 0 := by rw [heq, sub_self]
      calc ((t - s : ℝ) : ℂ) * (z₂ - z₁) = φ t - φ s := by simp [φ]; ring
        _ = 0 := h1
    rcases mul_eq_zero.mp hdiff with hts | hzv
    · have : t - s = 0 := Complex.ofReal_eq_zero.mp hts
      linarith
    · exact hv hzv
  · rw [hA_eq]
    ext z
    constructor
    · rintro ⟨u, ⟨hsu, hut⟩, rfl⟩
      rw [segment_eq_image']
      refine ⟨(u - s) / (t - s), ⟨div_nonneg (sub_nonneg.mpr hsu) (sub_pos.mpr hst).le,
        (div_le_one (sub_pos.mpr hst)).mpr (sub_le_sub_right hut s)⟩, ?_⟩
      have hts_ne : (t - s : ℝ) ≠ 0 := (sub_pos.mpr hst).ne'
      have hts_c : ((t : ℂ) - (s : ℂ)) ≠ 0 := by
        simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr hts_ne
      simp only [φ, Complex.real_smul]
      push_cast
      field_simp [hts_c]
      ring
    · rw [segment_eq_image']
      rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨s + θ * (t - s), ⟨by nlinarith, by nlinarith⟩, ?_⟩
      simp only [φ, Complex.real_smul]
      push_cast
      ring

end Papers.arxiv_2204_06753
