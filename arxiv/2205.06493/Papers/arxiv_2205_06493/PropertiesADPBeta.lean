module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, "Regularization Theory of
   the Analytic Deep Prior Approach", arXiv:2205.06493 (v1), https://arxiv.org/abs/2205.06493,
   DOI: https://doi.org/10.1088/1361-6420/ac9011. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06493.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.NormedSpace.KadecKlee
import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

/-!
# Regularization Properties of Early-Stopped Analytic Deep Prior (`ADP-β`)

This module establishes the variational existence, strong stability, and Bregman convergence-rate
properties of the regularized Analytic Deep Prior (`ADP-β`) method:

1. **Sobolev-parametrized `ADP-β` formulation**: on an open domain `Ω ⊆ WithLp 2 (ℝ × E)` with a
   bounded bilinear operator `T : L^p(Ω) →L[ℝ] (L^2(Ω) →L[ℝ] Y)` and reference parameter
   `f ∈ W^{1,p}(Ω)`, we formulate the bilevel problem
   `Papers.arxiv_2205_06493.IsParamADPBetaSolution` and the associated nonlinear outer forward
   operator `Papers.arxiv_2205_06493.paramADPBetaForwardOp` mapping `g ↦ T(f, x_g)`.
2. **Weak-strong continuity and existence**: when `Ω` is a bounded Lipschitz domain and `R` is
   strongly convex, Rellich–Kondrachov compactness of `W^{1,p}(Ω) → L^p(Ω)` (`1 ≤ p ≤ ∞`) combined
   with the Dunford–Pettis property of compact operators and norm continuity of the inner Tikhonov
   minimizer yields weak-to-norm sequential continuity of `paramADPBetaForwardOp`. For reflexive
   exponents `1 < p < ∞` and `0 < β`, this yields existence of parametrized `ADP-β` solutions.
3. **Strong stability**: for `1 < p < ∞` (and in particular `p = 2`), uniform convexity of
   `W^{1,p}(Ω)` provides the Kadec–Klee property, upgrading every weakly convergent subsequence of
   perturbed `ADP-β` solutions along `y_k → ŷ` to norm convergence in `W^{1,p}(Ω)` toward an
   `ADP-β` solution for `ŷ`.
4. **Linear Bregman convergence rate**: for the general Hilbert-space `ADP-β` formulation on
   arbitrary real Hilbert spaces `X` and `Y`, under the adjoint source condition `A† w ∈ ∂R(x†)`
   and linear regularization parameter choice `c₁ δ ≤ α ≤ c₂ δ`, every `ADP-β` solution `x̂` admits
   a nonnegative Bregman distance representative `d ∈ D_R(x̂, x†)` satisfying `d ≤ C δ`.

## Main declarations

* `Papers.arxiv_2205_06493.IsParamADPBetaSolution`,
  `Papers.arxiv_2205_06493.isParamADPBetaSolution_def`,
  `Papers.arxiv_2205_06493.isParamADPBetaSolution_iff`: bilevel solution predicate for the
  `W^{1,p}(Ω)`-parametrized `ADP-β` problem.
* `Papers.arxiv_2205_06493.paramADPBetaForwardOp`,
  `Papers.arxiv_2205_06493.paramADPBetaForwardOp_def`,
  `Papers.arxiv_2205_06493.paramADPBetaForwardOp_apply`: the nonlinear outer forward operator
  `F(g) = T(f, x_g)` induced by the unique inner Tikhonov minimizer.
* `Papers.arxiv_2205_06493.isParamADPBetaSolution_iff_erealTikhonovMinimizer`: single-valued
  inner minimizer reduction of `IsParamADPBetaSolution`.
* `Papers.arxiv_2205_06493.tendsto_paramADPBetaForwardOp_of_tendsto_toWeakSpace`: weak-to-norm
  sequential continuity of `paramADPBetaForwardOp` on bounded Lipschitz domains (`1 ≤ p ≤ ∞`).
* `Papers.arxiv_2205_06493.exists_isParamADPBetaSolution`: existence of solutions to the
  parametrized `ADP-β` problem on bounded Lipschitz domains for `1 < p < ∞` and `0 < β`.
* `Papers.arxiv_2205_06493.tendsto_of_tendsto_toWeakSpace_isParamADPBetaSolution`: Kadec–Klee
  norm upgrading and limit optimality for weakly convergent subsequences of parametrized `ADP-β`
  solutions (`1 < p < ∞`).
* `Papers.arxiv_2205_06493.stability_isParamADPBetaSolution`: strong subsequence stability of
  parametrized `ADP-β` solutions in `W^{1,2}(Ω)`.
* `Papers.arxiv_2205_06493.erealBregmanDistance_adpBeta_le_of_source`: uniform `O(δ)` Bregman
  distance error bound for general Hilbert-space `ADP-β` solutions under `A† w ∈ ∂R(x†)`.

## Source correspondence

* `main_v2.tex`:
  * `\label{eq_ADP-param}` (lines 410–426):
    `Papers.arxiv_2205_06493.IsParamADPBetaSolution`,
    `Papers.arxiv_2205_06493.paramADPBetaForwardOp`,
    `Papers.arxiv_2205_06493.isParamADPBetaSolution_iff_erealTikhonovMinimizer` (generalizing the
    target space from `L^2(Ω)` to an arbitrary real Hilbert space `Y`).
  * `\label{rem_betaexistence}` (lines 427–429):
    `Papers.arxiv_2205_06493.tendsto_paramADPBetaForwardOp_of_tendsto_toWeakSpace` (for all
    `1 ≤ p ≤ ∞`) and `Papers.arxiv_2205_06493.exists_isParamADPBetaSolution` (for `1 < p < ∞`
    and `0 < β`).
  * `\label{theo_stabilitybeta}` and `\label{app_proof_stabilitybeta}` (lines 434–436, 832–857):
    `Papers.arxiv_2205_06493.tendsto_of_tendsto_toWeakSpace_isParamADPBetaSolution` and
    `Papers.arxiv_2205_06493.stability_isParamADPBetaSolution`.
  * `\label{eq_sourcecondition}`, and
    `\label{app_proof_convergencebeta}` (lines 441–448, 863–895):
    `Papers.arxiv_2205_06493.erealBregmanDistance_adpBeta_le_of_source` (generalized by omitting
    unused epigraph-convexity, `R`-nonnegativity, properness, and explicit `R`-minimality
    hypotheses; note `A† w ∈ ∂R(x†)` already implies properness at `x†`, avoidability of `⊥`, and
    `R`-minimality on `{x | A x = y†}`).

## Formalization Notes

* In `\label{rem_betaexistence}` (lines 410, 416, 427–429) and `\label{theo_stabilitybeta}`
  (lines 434–436), the source writes `Ω ⊂ ℝ^n` and `p ∈ [1, ∞)` without assuming that `Ω` is
  bounded with Lipschitz boundary (needed for Rellich–Kondrachov compactness of
  `W^{1,p}(Ω) ↪ L^p(Ω)`) and claims existence of minimizers of `\eqref{eq_ADP-param}` for `p = 1`
  as well as without stating `0 < β`. Since `W^{1,1}(Ω)` is not reflexive, bounded minimizing
  sequences in `W^{1,1}(Ω)` need not admit weakly convergent subsequences in `W^{1,1}(Ω)` (they
  only cluster in `BV(Ω)`). Weak-to-strong continuity of `F` holds for all `1 ≤ p ≤ ∞` on bounded
  Lipschitz domains, while existence of `W^{1,p}(Ω)` minimizers requires `1 < p < ∞` and `0 < β`.
-/

public section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2205_06493

/-! ### Parametrized `ADP-β` Formulation -/

section ParametrizedADPBeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Bilevel solution predicate for the Sobolev-parametrized `ADP-β` problem on `W^{1,p}(Ω)` and
`L^2(Ω)`: `(g₀, x₀)` solves the parametrized `ADP-β` problem for bilinear operator `T`, reference
parameter `f ∈ W^{1,p}(Ω)`, datum `yδ : Y`, weights `α, β : ℝ`, and penalty `R` when `x₀`
globally minimizes `(T (W1p.value g₀)).erealTikhonovFunctional yδ α R` on `L^2(Ω)` and `(g₀, x₀)`
minimizes `(1 / 2) * ‖T (W1p.value f) x - yδ‖ ^ 2 + β * ‖f - g‖ ^ 2` over all inner-optimal pairs
`(g', x')`. -/
def IsParamADPBetaSolution
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) (yδ : Y) (α β : ℝ)
    (R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal)
    (g₀ : TauCeti.W1p volume Ω p)
    (x₀ : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) : Prop :=
  IsMinOn ((T (TauCeti.W1p.value g₀)).erealTikhonovFunctional yδ α R) univ x₀ ∧
    ∀ (g' : TauCeti.W1p volume Ω p)
      (x' : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))),
      IsMinOn ((T (TauCeti.W1p.value g')).erealTikhonovFunctional yδ α R) univ x' →
        (1 / 2 : ℝ) * ‖T (TauCeti.W1p.value f) x₀ - yδ‖ ^ 2 + β * ‖f - g₀‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖T (TauCeti.W1p.value f) x' - yδ‖ ^ 2 + β * ‖f - g'‖ ^ 2

/-- Definitional characterization of `Papers.arxiv_2205_06493.IsParamADPBetaSolution`. -/
theorem isParamADPBetaSolution_def
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) (yδ : Y) (α β : ℝ)
    (R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal)
    (g₀ : TauCeti.W1p volume Ω p)
    (x₀ : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    IsParamADPBetaSolution T f yδ α β R g₀ x₀ ↔
      IsMinOn ((T (TauCeti.W1p.value g₀)).erealTikhonovFunctional yδ α R) univ x₀ ∧
        ∀ (g' : TauCeti.W1p volume Ω p)
          (x' : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))),
          IsMinOn ((T (TauCeti.W1p.value g')).erealTikhonovFunctional yδ α R) univ x' →
            (1 / 2 : ℝ) * ‖T (TauCeti.W1p.value f) x₀ - yδ‖ ^ 2 + β * ‖f - g₀‖ ^ 2 ≤
              (1 / 2 : ℝ) * ‖T (TauCeti.W1p.value f) x' - yδ‖ ^ 2 + β * ‖f - g'‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem isParamADPBetaSolution_iff
    {T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y)}
    {f : TauCeti.W1p volume Ω p} {yδ : Y} {α β : ℝ}
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    {g₀ : TauCeti.W1p volume Ω p}
    {x₀ : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))} :
    IsParamADPBetaSolution T f yδ α β R g₀ x₀ ↔
      IsMinOn ((T (TauCeti.W1p.value g₀)).erealTikhonovFunctional yδ α R) univ x₀ ∧
        ∀ (g' : TauCeti.W1p volume Ω p)
          (x' : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))),
          IsMinOn ((T (TauCeti.W1p.value g')).erealTikhonovFunctional yδ α R) univ x' →
            (1 / 2 : ℝ) * ‖T (TauCeti.W1p.value f) x₀ - yδ‖ ^ 2 + β * ‖f - g₀‖ ^ 2 ≤
              (1 / 2 : ℝ) * ‖T (TauCeti.W1p.value f) x' - yδ‖ ^ 2 + β * ‖f - g'‖ ^ 2 := by
  rfl

/-- The nonlinear outer forward operator `F : W^{1,p}(Ω) → Y` of the parametrized `ADP-β` method,
mapping `g ∈ W^{1,p}(Ω)` to `T (W1p.value f) x_g`, where `x_g ∈ L^2(Ω)` is the unique global
minimizer of `(T (W1p.value g)).erealTikhonovFunctional yδ α R`. -/
noncomputable def paramADPBetaForwardOp
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) (yδ : Y) {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    (g : TauCeti.W1p volume Ω p) : Y :=
  T (TauCeti.W1p.value f)
    ((T (TauCeti.W1p.value g)).erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc
      hR_bot hR_dom)

/-- Definitional function-level formula for `Papers.arxiv_2205_06493.paramADPBetaForwardOp`. -/
theorem paramADPBetaForwardOp_def
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) (yδ : Y) {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    paramADPBetaForwardOp T f yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom =
      fun g ↦ T (TauCeti.W1p.value f)
        ((T (TauCeti.W1p.value g)).erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc
          hR_bot hR_dom) := by
  rfl

@[simp, grind =]
theorem paramADPBetaForwardOp_apply
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) (yδ : Y) {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    (g : TauCeti.W1p volume Ω p) :
    paramADPBetaForwardOp T f yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom g =
      T (TauCeti.W1p.value f)
        ((T (TauCeti.W1p.value g)).erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc
          hR_bot hR_dom) := by
  rfl

/-- Single-valued inner-minimizer characterization of `IsParamADPBetaSolution` when `R` is strongly
convex and satisfies the standard variational regularity hypotheses: `(g₀, x₀)` is a parametrized
`ADP-β` solution iff `x₀` is the canonical inner Tikhonov minimizer associated with `g₀` and `g₀`
minimizes `(1 / 2) * ‖paramADPBetaForwardOp ... g' - yδ‖ ^ 2 + β * ‖f - g'‖ ^ 2` over
`W^{1,p}(Ω)`. -/
theorem isParamADPBetaSolution_iff_erealTikhonovMinimizer
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) (yδ : Y) {α m : ℝ} (β : ℝ) (hα : 0 < α) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    (g₀ : TauCeti.W1p volume Ω p)
    (x₀ : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    IsParamADPBetaSolution T f yδ α β R g₀ x₀ ↔
      x₀ = (T (TauCeti.W1p.value g₀)).erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc
          hR_coerc hR_bot hR_dom ∧
        IsMinOn (fun g' : TauCeti.W1p volume Ω p ↦
          (1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f yδ hα hm hR_sc hR_lsc hR_coerc
              hR_bot hR_dom g' - yδ‖ ^ 2 + β * ‖f - g'‖ ^ 2) univ g₀ := by
  rw [isParamADPBetaSolution_iff]
  constructor
  · rintro ⟨hmin_in, hpair⟩
    have hx_eq := (T (TauCeti.W1p.value g₀)).erealTikhonovMinimizer_eq yδ hα hm hR_sc hR_lsc
      hR_coerc hR_bot hR_dom hmin_in
    refine ⟨hx_eq, isMinOn_iff.mpr fun g' _ ↦ ?_⟩
    simp only [paramADPBetaForwardOp_apply]
    rw [← hx_eq]
    exact hpair g' _ ((T (TauCeti.W1p.value g')).erealTikhonovMinimizer_spec yδ hα hm hR_sc
      hR_lsc hR_coerc hR_bot hR_dom)
  · rintro ⟨rfl, hmin_g⟩
    refine ⟨(T (TauCeti.W1p.value g₀)).erealTikhonovMinimizer_spec yδ hα hm hR_sc hR_lsc
      hR_coerc hR_bot hR_dom, ?_⟩
    intro g' x' hx'
    have hx'_eq := (T (TauCeti.W1p.value g')).erealTikhonovMinimizer_eq yδ hα hm hR_sc hR_lsc
      hR_coerc hR_bot hR_dom hx'
    rw [hx'_eq]
    simpa only [paramADPBetaForwardOp_apply] using isMinOn_iff.mp hmin_g g' (mem_univ g')

end ParametrizedADPBeta

/-! ### Weak-Strong Continuity, Existence, and Strong Stability -/

private lemma add_mul_norm_sq_le_and_tendsto_of_tendsto_toWeakSpace
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {f g₀ : W} {u : ℕ → W}
    (hu : Tendsto (fun l ↦ toWeakSpace ℝ W (u l)) atTop (𝓝 (toWeakSpace ℝ W g₀)))
    {a : ℕ → ℝ} {a₀ β : ℝ} (hβ : 0 < β) (ha : Tendsto a atTop (𝓝 a₀)) :
    (∀ {c : ℕ → ℝ} {L : ℝ}, Tendsto c atTop (𝓝 L) →
      (∀ l, a l + β * ‖f - u l‖ ^ 2 ≤ c l) → a₀ + β * ‖f - g₀‖ ^ 2 ≤ L) ∧
      (∀ {c : ℕ → ℝ}, Tendsto c atTop (𝓝 (a₀ + β * ‖f - g₀‖ ^ 2)) →
        (∀ l, a l + β * ‖f - u l‖ ^ 2 ≤ c l) →
        Tendsto (fun l ↦ ‖f - u l‖) atTop (𝓝 ‖f - g₀‖)) := by
  have hweak_sub : Tendsto (fun l ↦ toWeakSpace ℝ W (f - u l)) atTop
      (𝓝 (toWeakSpace ℝ W (f - g₀))) := by
    simpa only [map_sub] using (tendsto_const_nhds (x := toWeakSpace ℝ W f)).sub hu
  have hereal : ((‖f - g₀‖ ^ 2 : ℝ) : EReal) ≤
      liminf (fun l ↦ ((‖f - u l‖ ^ 2 : ℝ) : EReal)) atTop := by
    simpa only [Real.rpow_two] using
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
        (TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := W) (by norm_num : (1 : ℝ) ≤ 2))
        hweak_sub
  constructor
  · intro c L hc hle
    by_contra! hlt
    have hdiv_lt : (L - a₀) / β < ‖f - g₀‖ ^ 2 := (div_lt_iff₀ hβ).mpr (by linarith)
    set mid : ℝ := ((L - a₀) / β + ‖f - g₀‖ ^ 2) / 2
    have hmid1 : (L - a₀) / β < mid := by dsimp only [mid]; linarith
    have hmid2 : mid < ‖f - g₀‖ ^ 2 := by dsimp only [mid]; linarith
    have hev_lo : ∀ᶠ l in atTop, mid < ‖f - u l‖ ^ 2 :=
      (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hmid2).trans_le hereal)).mono
        fun _ hl ↦ EReal.coe_lt_coe_iff.mp hl
    have hd : Tendsto (fun l ↦ (c l - a l) / β) atTop (𝓝 ((L - a₀) / β)) :=
      (hc.sub ha).div_const β
    have hev_hi : ∀ᶠ l in atTop, (c l - a l) / β < mid :=
      hd.eventually (Iio_mem_nhds hmid1)
    obtain ⟨l, hlo, hhi⟩ := (hev_lo.and hev_hi).exists
    have hle_l : ‖f - u l‖ ^ 2 ≤ (c l - a l) / β :=
      (le_div_iff₀ hβ).mpr (by linarith [hle l])
    linarith
  · intro c hc hle
    have hsq : Tendsto (fun l ↦ ‖f - u l‖ ^ 2) atTop (𝓝 (‖f - g₀‖ ^ 2)) := by
      refine tendsto_order.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · exact (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hr).trans_le hereal)).mono
          fun _ hl ↦ EReal.coe_lt_coe_iff.mp hl
      · have hlim_eq : (a₀ + β * ‖f - g₀‖ ^ 2 - a₀) / β = ‖f - g₀‖ ^ 2 := by
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hβ.ne']
        have hd : Tendsto (fun l ↦ (c l - a l) / β) atTop (𝓝 (‖f - g₀‖ ^ 2)) := by
          rw [← hlim_eq]
          exact (hc.sub ha).div_const β
        refine (hd.eventually (Iio_mem_nhds hr)).mono fun l hl ↦ ?_
        have hle_l : ‖f - u l‖ ^ 2 ≤ (c l - a l) / β :=
          (le_div_iff₀ hβ).mpr (by linarith [hle l])
        exact hle_l.trans_lt hl
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto (‖f - g₀‖ ^ 2)).comp hsq

section ExistenceAndStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma tendsto_paramADPBetaForwardOp_perturbation {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {g : ℕ → TauCeti.W1p volume Ω p} {g₀ : TauCeti.W1p volume Ω p}
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω p) (g k)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω p) g₀))) :
    Tendsto (fun k ↦ paramADPBetaForwardOp T f (y k) hα hm hR_sc hR_lsc hR_coerc
        hR_bot hR_dom (g k))
      atTop (𝓝 (paramADPBetaForwardOp T f y₀ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom g₀)) := by
  have hcomp : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := p)) :=
    TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hΩ hb
  have hval : Tendsto (fun k ↦ TauCeti.W1p.value (g k)) atTop (𝓝 (TauCeti.W1p.value g₀)) := by
    simpa only [TauCeti.W1p.valueL_apply] using
      ContinuousLinearMap.isDunfordPettis_def.mp hcomp.isDunfordPettis hg
  have hT : Tendsto (fun k ↦ T (TauCeti.W1p.value (g k))) atTop
      (𝓝 (T (TauCeti.W1p.value g₀))) :=
    (T.continuous.tendsto _).comp hval
  have hx := ContinuousLinearMap.tendsto_erealTikhonovMinimizer hα hm hR_sc hR_lsc hR_coerc
    hR_bot hR_dom hT hy
  simpa only [paramADPBetaForwardOp_apply, Function.comp_def] using
    ((T (TauCeti.W1p.value f)).continuous.tendsto _).comp hx

/-- **Weak-to-strong sequential continuity of `paramADPBetaForwardOp`** on a bounded Lipschitz
domain `Ω` for every `1 ≤ p ≤ ∞`: if `g_k ⇀ g₀` weakly in `W^{1,p}(Ω)`, then `g_k → g₀` in
`L^p(Ω)` by Rellich–Kondrachov compactness and Dunford–Pettis, the inner Tikhonov minimizers
`x_{g_k}` converge to `x_{g₀}` in `L^2(Ω)`, and `paramADPBetaForwardOp ... (g_k)` converges in norm
to `paramADPBetaForwardOp ... g₀` in `Y`. -/
theorem tendsto_paramADPBetaForwardOp_of_tendsto_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) (yδ : Y) {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    {g : ℕ → TauCeti.W1p volume Ω p} {g₀ : TauCeti.W1p volume Ω p}
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω p) (g k)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω p) g₀))) :
    Tendsto (fun k ↦ paramADPBetaForwardOp T f yδ hα hm hR_sc hR_lsc hR_coerc
        hR_bot hR_dom (g k))
      atTop (𝓝 (paramADPBetaForwardOp T f yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom g₀)) :=
  tendsto_paramADPBetaForwardOp_perturbation hΩ hb T f hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom
    tendsto_const_nhds hg

/-- **Existence of parametrized `ADP-β` solutions** on a bounded Lipschitz domain `Ω` for
`1 < p < ∞`, `0 < α`, `0 < β`, and strongly convex, sequentially weakly lower semicontinuous,
norm-coercive proper penalty `R`. -/
theorem exists_isParamADPBetaSolution {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) (yδ : Y) {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    ∃ (g₀ : TauCeti.W1p volume Ω p)
      (x₀ : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))),
      IsParamADPBetaSolution T f yδ α β R g₀ x₀ := by
  let F : TauCeti.W1p volume Ω p → Y :=
    paramADPBetaForwardOp T f yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom
  let J : TauCeti.W1p volume Ω p → ℝ :=
    fun g ↦ (1 / 2 : ℝ) * ‖F g - yδ‖ ^ 2 + β * ‖f - g‖ ^ 2
  have hJ_bdd : BddBelow (range J) :=
    ⟨0, forall_mem_range.mpr fun g ↦ by dsimp only [J]; positivity⟩
  set μ : ℝ := sInf (range J)
  have hex (n : ℕ) : ∃ g : TauCeti.W1p volume Ω p, J g < μ + 1 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ :=
      exists_lt_of_csInf_lt (range_nonempty J) (lt_add_of_pos_right μ hpos)
    exact ⟨g, hg⟩
  choose g hg_lt using hex
  have hμ_le_f : μ ≤ J f := csInf_le hJ_bdd (mem_range_self f)
  have hJ_f_nn : 0 ≤ J f := by dsimp only [J]; positivity
  have hg_bdd : IsBounded (range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖f‖ + Real.sqrt ((J f + 1) / β), ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hJn : J (g n) ≤ J f + 1 := (hg_lt n).le.trans (by linarith)
    have hle_J : β * ‖f - g n‖ ^ 2 ≤ J (g n) := by
      dsimp only [J]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖F (g n) - yδ‖ ^ 2 by positivity]
    have hsq : ‖f - g n‖ ^ 2 ≤ (J f + 1) / β := (le_div_iff₀ hβ).mpr (by linarith)
    have hnorm_sub : ‖f - g n‖ ≤ Real.sqrt ((J f + 1) / β) := by
      rw [← Real.sqrt_sq (norm_nonneg (f - g n))]
      exact Real.sqrt_le_sqrt hsq
    calc ‖g n‖ = ‖f - (f - g n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f‖ + ‖f - g n‖ := norm_sub_le f (f - g n)
      _ ≤ ‖f‖ + Real.sqrt ((J f + 1) / β) := add_le_add le_rfl hnorm_sub
  obtain ⟨g₀, φ, hφ, hweak⟩ := TauCeti.W1p.exists_subseq_tendsto_toWeakSpace hp hp_top hg_bdd
  have hF_lim : Tendsto (fun l ↦ (1 / 2 : ℝ) * ‖F (g (φ l)) - yδ‖ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖F g₀ - yδ‖ ^ 2)) := by
    have hF := tendsto_paramADPBetaForwardOp_of_tendsto_toWeakSpace hΩ hb T f yδ hα hm hR_sc
      hR_lsc hR_coerc hR_bot hR_dom hweak
    exact (((hF.sub tendsto_const_nhds).norm.pow 2).const_mul (1 / 2))
  have hc_lim : Tendsto (fun l ↦ μ + 1 / ((φ l : ℝ) + 1)) atTop (𝓝 μ) := by
    simpa only [add_zero, Function.comp_def] using
      (tendsto_const_nhds (x := μ)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hJ_g₀_le : J g₀ ≤ μ :=
    (add_mul_norm_sq_le_and_tendsto_of_tendsto_toWeakSpace (f := f) hweak hβ hF_lim).1 hc_lim
      fun l ↦ (hg_lt (φ l)).le
  refine ⟨g₀, (T (TauCeti.W1p.value g₀)).erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc
    hR_bot hR_dom, ?_⟩
  rw [isParamADPBetaSolution_iff_erealTikhonovMinimizer T f yδ β hα hm hR_sc hR_lsc hR_coerc
    hR_bot hR_dom]
  refine ⟨rfl, isMinOn_iff.mpr fun g' _ ↦ ?_⟩
  exact hJ_g₀_le.trans (csInf_le hJ_bdd (mem_range_self g'))

/-- **Weak-to-norm subsequence upgrading and limit optimality** for parametrized `ADP-β` solutions
on a bounded Lipschitz domain (`1 < p < ∞`): if `y_k → ŷ` in `Y`, `(g_k, x_k)` solves the
parametrized `ADP-β` problem for `y_k`, and `g_{ψ(l)} ⇀ ĝ` weakly in `W^{1,p}(Ω)`, then
`g_{ψ(l)} → ĝ` in `W^{1,p}(Ω)` norm (by uniform convexity and the Kadec–Klee property) and `ĝ`
together with its inner minimizer solves the parametrized `ADP-β` problem for `ŷ`. -/
theorem tendsto_of_tendsto_toWeakSpace_isParamADPBetaSolution
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω p) {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    {y : ℕ → Y} {yHat : Y} (hy : Tendsto y atTop (𝓝 yHat))
    {g : ℕ → TauCeti.W1p volume Ω p}
    {x : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))}
    (hg : ∀ k, IsParamADPBetaSolution T f (y k) α β R (g k) (x k))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {gHat : TauCeti.W1p volume Ω p}
    (hweak : Tendsto (fun l ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω p) (g (ψ l))) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω p) gHat))) :
    Tendsto (fun l ↦ g (ψ l)) atTop (𝓝 gHat) ∧
      ∃ xHat : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
        IsParamADPBetaSolution T f yHat α β R gHat xHat := by
  have hyψ : Tendsto (fun l ↦ y (ψ l)) atTop (𝓝 yHat) := hy.comp hψ.tendsto_atTop
  have hF_sub : Tendsto (fun l ↦ paramADPBetaForwardOp T f (y (ψ l)) hα hm hR_sc hR_lsc
      hR_coerc hR_bot hR_dom (g (ψ l))) atTop
      (𝓝 (paramADPBetaForwardOp T f yHat hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom gHat)) :=
    tendsto_paramADPBetaForwardOp_perturbation hΩ hb T f hα hm hR_sc hR_lsc hR_coerc hR_bot
      hR_dom hyψ hweak
  have ha : Tendsto (fun l ↦ (1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f (y (ψ l)) hα hm hR_sc
      hR_lsc hR_coerc hR_bot hR_dom (g (ψ l)) - y (ψ l)‖ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f yHat hα hm hR_sc hR_lsc hR_coerc
        hR_bot hR_dom gHat - yHat‖ ^ 2)) :=
    (((hF_sub.sub hyψ).norm.pow 2).const_mul (1 / 2))
  have hc_tendsto : ∀ g' : TauCeti.W1p volume Ω p,
      Tendsto (fun l ↦ (1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f (y (ψ l)) hα hm hR_sc hR_lsc
          hR_coerc hR_bot hR_dom g' - y (ψ l)‖ ^ 2 + β * ‖f - g'‖ ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f yHat hα hm hR_sc hR_lsc hR_coerc
            hR_bot hR_dom g' - yHat‖ ^ 2 + β * ‖f - g'‖ ^ 2)) := fun g' ↦ by
    have hFg' := tendsto_paramADPBetaForwardOp_perturbation hΩ hb T f hα hm hR_sc hR_lsc hR_coerc
      hR_bot hR_dom hyψ (tendsto_const_nhds (x := toWeakSpace ℝ (TauCeti.W1p volume Ω p) g'))
    exact ((((hFg'.sub hyψ).norm.pow 2).const_mul (1 / 2)).add tendsto_const_nhds)
  have hle_all : ∀ (g' : TauCeti.W1p volume Ω p) (l : ℕ),
      (1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f (y (ψ l)) hα hm hR_sc hR_lsc hR_coerc
          hR_bot hR_dom (g (ψ l)) - y (ψ l)‖ ^ 2 + β * ‖f - g (ψ l)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f (y (ψ l)) hα hm hR_sc hR_lsc hR_coerc
            hR_bot hR_dom g' - y (ψ l)‖ ^ 2 + β * ‖f - g'‖ ^ 2 := fun g' l ↦ by
    have hmin_l := ((isParamADPBetaSolution_iff_erealTikhonovMinimizer T f (y (ψ l)) β hα hm
      hR_sc hR_lsc hR_coerc hR_bot hR_dom (g (ψ l)) (x (ψ l))).mp (hg (ψ l))).2
    exact isMinOn_iff.mp hmin_l g' (mem_univ g')
  obtain ⟨hopt_lim, hnorm_lim⟩ :=
    add_mul_norm_sq_le_and_tendsto_of_tendsto_toWeakSpace (f := f) hweak hβ ha
  have hnorm_sub : Tendsto (fun l ↦ ‖f - g (ψ l)‖) atTop (𝓝 ‖f - gHat‖) :=
    hnorm_lim (hc_tendsto gHat) (hle_all gHat)
  have hweak_sub : Tendsto (fun l ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω p) (f - g (ψ l))) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω p) (f - gHat))) := by
    simpa only [map_sub] using
      (tendsto_const_nhds (x := toWeakSpace ℝ (TauCeti.W1p volume Ω p) f)).sub hweak
  have huc : UniformConvexSpace (TauCeti.W1p volume Ω p) :=
    TauCeti.W1p.uniformConvexSpace hp hp_top
  have hsub_tendsto : Tendsto (fun l ↦ f - g (ψ l)) atTop (𝓝 (f - gHat)) :=
    NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hweak_sub hnorm_sub
  have hg_tendsto : Tendsto (fun l ↦ g (ψ l)) atTop (𝓝 gHat) := by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := f)).sub hsub_tendsto
  refine ⟨hg_tendsto,
    (T (TauCeti.W1p.value gHat)).erealTikhonovMinimizer yHat hα hm hR_sc hR_lsc hR_coerc
      hR_bot hR_dom, ?_⟩
  rw [isParamADPBetaSolution_iff_erealTikhonovMinimizer T f yHat β hα hm hR_sc hR_lsc hR_coerc
    hR_bot hR_dom]
  exact ⟨rfl, isMinOn_iff.mpr fun g' _ ↦ hopt_lim (hc_tendsto g') (hle_all g')⟩

/-- **Strong stability of parametrized `ADP-β` solutions** on a bounded Lipschitz domain `Ω` at
`p = 2`: if `y_k → ŷ` in `Y` and `(g_k, x_k)` is a parametrized `ADP-β` solution in `W^{1,2}(Ω)`
for each `y_k` (`0 < α`, `0 < β`, `0 < m`), then `(g_k)` admits a norm-convergent subsequence in
`W^{1,2}(Ω)` whose limit solves the parametrized `ADP-β` problem for `ŷ`, and the limit of every
norm-convergent subsequence of `(g_k)` is likewise a parametrized `ADP-β` solution for `ŷ`. -/
theorem stability_isParamADPBetaSolution
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (T : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      (Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ] Y))
    (f : TauCeti.W1p volume Ω 2) {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    {R : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    (y : ℕ → Y) (yHat : Y) (hy : Tendsto y atTop (𝓝 yHat))
    (g : ℕ → TauCeti.W1p volume Ω 2)
    (x : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hg : ∀ k, IsParamADPBetaSolution T f (y k) α β R (g k) (x k)) :
    (∃ gHat : TauCeti.W1p volume Ω 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun l ↦ g (φ l)) atTop (𝓝 gHat) ∧
      ∃ xHat : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
        IsParamADPBetaSolution T f yHat α β R gHat xHat) ∧
      (∀ (ψ : ℕ → ℕ) (gInf : TauCeti.W1p volume Ω 2), StrictMono ψ →
        Tendsto (fun l ↦ g (ψ l)) atTop (𝓝 gInf) →
        ∃ xInf : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
          IsParamADPBetaSolution T f yHat α β R gInf xInf) := by
  have hp2 : (1 : ℝ≥0∞) < 2 := ENNReal.one_lt_two
  have hp2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  constructor
  · have hFf_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) *
        ‖paramADPBetaForwardOp T f (y k) hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom f -
          y k‖ ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) *
          ‖paramADPBetaForwardOp T f yHat hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom f -
            yHat‖ ^ 2)) := by
      have hFf := tendsto_paramADPBetaForwardOp_perturbation hΩ hb T f hα hm hR_sc hR_lsc
        hR_coerc hR_bot hR_dom hy
        (tendsto_const_nhds (x := toWeakSpace ℝ (TauCeti.W1p volume Ω 2) f))
      exact (((hFf.sub hy).norm.pow 2).const_mul (1 / 2))
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ hFf_lim)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self 0))
    have hg_bdd : IsBounded (range g) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨‖f‖ + Real.sqrt (M / β), ?_⟩
      rintro _ ⟨k, rfl⟩
      have hmin_k := ((isParamADPBetaSolution_iff_erealTikhonovMinimizer T f (y k) β hα hm
        hR_sc hR_lsc hR_coerc hR_bot hR_dom (g k) (x k)).mp (hg k)).2
      have hle_f := isMinOn_iff.mp hmin_k f (mem_univ f)
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle_f
      have hMk : (1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f (y k) hα hm hR_sc hR_lsc hR_coerc
          hR_bot hR_dom f - y k‖ ^ 2 ≤ M :=
        (Real.le_norm_self _).trans (hM _ (mem_range_self k))
      have hfid_nn : 0 ≤ (1 / 2 : ℝ) * ‖paramADPBetaForwardOp T f (y k) hα hm hR_sc hR_lsc
          hR_coerc hR_bot hR_dom (g k) - y k‖ ^ 2 := by positivity
      have hsq : ‖f - g k‖ ^ 2 ≤ M / β := (le_div_iff₀ hβ).mpr (by linarith)
      have hnorm_sub : ‖f - g k‖ ≤ Real.sqrt (M / β) := by
        rw [← Real.sqrt_sq (norm_nonneg (f - g k))]
        exact Real.sqrt_le_sqrt hsq
      calc ‖g k‖ = ‖f - (f - g k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖f‖ + ‖f - g k‖ := norm_sub_le f (f - g k)
        _ ≤ ‖f‖ + Real.sqrt (M / β) := add_le_add le_rfl hnorm_sub
    obtain ⟨gHat, φ, hφ, hweak⟩ := TauCeti.W1p.exists_subseq_tendsto_toWeakSpace hp2 hp2_top hg_bdd
    obtain ⟨hnorm, hsol⟩ := tendsto_of_tendsto_toWeakSpace_isParamADPBetaSolution hp2 hp2_top
      hΩ hb T f hα hβ hm hR_sc hR_lsc hR_coerc hR_bot hR_dom hy hg hφ hweak
    exact ⟨gHat, φ, hφ, hnorm, hsol⟩
  · intro ψ gInf hψ hlim
    have hweak : Tendsto (fun l ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (g (ψ l))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) gInf)) :=
      ((toWeakSpaceCLM ℝ (TauCeti.W1p volume Ω 2)).continuous.tendsto gInf).comp hlim
    exact (tendsto_of_tendsto_toWeakSpace_isParamADPBetaSolution hp2 hp2_top hΩ hb T f hα hβ hm
      hR_sc hR_lsc hR_coerc hR_bot hR_dom hy hg hψ hweak).2

end ExistenceAndStability

/-! ### Bregman Convergence Rate for General Hilbert-Space `ADP-β` -/

section BregmanConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Linear Bregman distance convergence rate (`O(δ)`) for `ADP-β`** under the adjoint source
condition `A† w ∈ ∂R(xExact)`: for sequentially weakly lower semicontinuous and norm-coercive
`R : X → EReal`, exact datum `A xExact = yExact`, `0 < β`, and linear regularization parameter rule
`c₁ * δ ≤ α ≤ c₂ * δ` (`0 < c₁`), there exists a constant `C ≥ 0` independent of `δ, yδ, α, BHat,
xHat` such that every `ADP-β` solution `(BHat, xHat)` with `‖yδ - yExact‖ ≤ δ` (`0 < δ`) admits a
finite nonnegative Bregman distance element `d ∈ D_R(xHat, xExact)` satisfying `d ≤ C * δ`. -/
theorem erealBregmanDistance_adpBeta_le_of_source
    (A : X →L[ℝ] Y) {R : X → EReal}
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    {xExact : X} {yExact w : Y} (hxEq : A xExact = yExact)
    (hsrc : A.adjoint w ∈ TauCeti.subdifferential (innerₗ X) R xExact)
    {β c₁ c₂ : ℝ} (hβ : 0 < β) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃δ : ℝ⦄ ⦃yδ : Y⦄ ⦃α : ℝ⦄ ⦃BHat : X →L[ℝ] Y⦄ ⦃xHat : X⦄,
        0 < δ → ‖yδ - yExact‖ ≤ δ → c₁ * δ ≤ α → α ≤ c₂ * δ →
        IsADPBetaSolution A yδ α β R BHat xHat →
        ∃ d : ℝ, (d : EReal) ∈ InnerProductSpace.erealBregmanDistance R xHat xExact ∧
          0 ≤ d ∧ d ≤ C * δ := by
  let c₂' : ℝ := max c₁ c₂
  have hc₂' : 0 < c₂' := hc₁.trans_le (le_max_left c₁ c₂)
  let M_res : ℝ := 1 + 2 * c₂' * ‖w‖
  have hM_res_nn : 0 ≤ M_res := by dsimp only [M_res]; positivity
  let M_op : ℝ := M_res / Real.sqrt (2 * β)
  have hM_op_nn : 0 ≤ M_op := by dsimp only [M_op]; positivity
  let C : ℝ := (‖xExact‖ * M_op + 1) ^ 2 / (2 * c₁) + ‖w‖ * (M_res + 1)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro δ yδ α BHat xHat hδ hnoise hα_lo hα_hi hsol
  have hα : 0 < α := (mul_pos hc₁ hδ).trans_le hα_lo
  have hα_hi' : α ≤ c₂' * δ := hα_hi.trans (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hδ.le)
  have hbot : ∀ z, R z ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hsrc
  have hxExact_top : R xExact ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hsrc
  obtain ⟨xA, hxA_min⟩ := A.exists_isMinOn_erealTikhonovFunctional yδ hα hR_lsc hR_coerc
  have hxA_res : ‖A xA - yδ‖ ≤ M_res * δ := by
    have h1 := InnerProductSpace.norm_apply_erealTikhonov_sub_le_of_source A hα hxEq hnoise
      hsrc hxA_min
    have h2 : 2 * α * ‖w‖ ≤ 2 * (c₂' * δ) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_hi' zero_le_two) (norm_nonneg w)
    calc ‖A xA - yδ‖ ≤ δ + 2 * α * ‖w‖ := h1
      _ ≤ δ + 2 * (c₂' * δ) * ‖w‖ := add_le_add le_rfl h2
      _ = M_res * δ := by dsimp only [M_res]; ring
  have hxA_res_sq : ‖A xA - yδ‖ ^ 2 ≤ (M_res * δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hxA_res 2
  obtain ⟨hxHat_min, houter⟩ := isADPBetaSolution_iff.mp hsol
  have houter_A := houter A xA hxA_min
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at houter_A
  have hxHat_res : ‖A xHat - yδ‖ ≤ M_res * δ := by
    have hsq : ‖A xHat - yδ‖ ^ 2 ≤ (M_res * δ) ^ 2 := by
      have hβ_nn : 0 ≤ β * ‖BHat - A‖ ^ 2 := by positivity
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM_res_nn hδ.le) hsq
  have hxHat_exact : ‖A xHat - yExact‖ ≤ (M_res + 1) * δ := by
    calc ‖A xHat - yExact‖ = ‖(A xHat - yδ) + (yδ - yExact)‖ := by congr 1; abel
      _ ≤ ‖A xHat - yδ‖ + ‖yδ - yExact‖ := norm_add_le _ _
      _ ≤ M_res * δ + δ := add_le_add hxHat_res hnoise
      _ = (M_res + 1) * δ := by ring
  have hBHat_A : ‖BHat - A‖ ≤ M_op * δ := by
    have hsq : ‖BHat - A‖ ^ 2 ≤ (M_op * δ) ^ 2 := by
      have hfid_nn : 0 ≤ (1 / 2 : ℝ) * ‖A xHat - yδ‖ ^ 2 := by positivity
      have hβ_le : β * ‖BHat - A‖ ^ 2 ≤ (1 / 2 : ℝ) * (M_res * δ) ^ 2 := by linarith
      have hdiv : ‖BHat - A‖ ^ 2 ≤ ((1 / 2 : ℝ) * (M_res * δ) ^ 2) / β :=
        (le_div_iff₀ hβ).mpr (by linarith)
      have hrhs : (M_op * δ) ^ 2 = ((1 / 2 : ℝ) * (M_res * δ) ^ 2) / β := by
        dsimp only [M_op]
        rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * β)]
        field_simp [hβ.ne']
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM_op_nn hδ.le) hsq
  have hmin_exact := isMinOn_iff.mp hxHat_min xExact (mem_univ xExact)
  rw [BHat.erealTikhonovFunctional_def, BHat.erealTikhonovFunctional_def] at hmin_exact
  have hxHat_top : R xHat ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_mul_top_of_pos hα, EReal.coe_add_top,
      ← EReal.coe_toReal hxExact_top (hbot xExact), ← EReal.coe_mul, ← EReal.coe_add] at hmin_exact
    exact EReal.coe_ne_top _ (top_le_iff.mp hmin_exact)
  rw [← EReal.coe_toReal hxHat_top (hbot xHat), ← EReal.coe_toReal hxExact_top (hbot xExact),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hmin_exact
  have hR_diff : (R xHat).toReal - (R xExact).toReal ≤ ‖BHat xExact - yδ‖ ^ 2 / (2 * α) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * α)]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖BHat xHat - yδ‖ ^ 2 := by positivity
    linarith
  have hBHat_res : ‖BHat xExact - yδ‖ ≤ (‖xExact‖ * M_op + 1) * δ := by
    have hdecomp : BHat xExact - yδ = (BHat - A) xExact - (yδ - yExact) := by
      rw [sub_apply, hxEq]
      abel
    rw [hdecomp]
    calc ‖(BHat - A) xExact - (yδ - yExact)‖
        ≤ ‖(BHat - A) xExact‖ + ‖yδ - yExact‖ := norm_sub_le _ _
      _ ≤ ‖BHat - A‖ * ‖xExact‖ + δ :=
          add_le_add ((BHat - A).le_opNorm xExact) hnoise
      _ ≤ (M_op * δ) * ‖xExact‖ + δ :=
          add_le_add (mul_le_mul_of_nonneg_right hBHat_A (norm_nonneg xExact)) le_rfl
      _ = (‖xExact‖ * M_op + 1) * δ := by ring
  have hR_diff_δ : (R xHat).toReal - (R xExact).toReal ≤
      ((‖xExact‖ * M_op + 1) ^ 2 / (2 * c₁)) * δ := by
    have hsq : ‖BHat xExact - yδ‖ ^ 2 ≤ ((‖xExact‖ * M_op + 1) * δ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hBHat_res 2
    have hden : 2 * (c₁ * δ) ≤ 2 * α := mul_le_mul_of_nonneg_left hα_lo zero_le_two
    calc (R xHat).toReal - (R xExact).toReal
        ≤ ‖BHat xExact - yδ‖ ^ 2 / (2 * α) := hR_diff
      _ ≤ ((‖xExact‖ * M_op + 1) * δ) ^ 2 / (2 * α) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ ((‖xExact‖ * M_op + 1) * δ) ^ 2 / (2 * (c₁ * δ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ = ((‖xExact‖ * M_op + 1) ^ 2 / (2 * c₁)) * δ := by
          field_simp [hc₁.ne', hδ.ne']
  let d : ℝ := (R xHat).toReal - (R xExact).toReal - ⟪A.adjoint w, xHat - xExact⟫_ℝ
  have hd_mem : (d : EReal) ∈ InnerProductSpace.erealBregmanDistance R xHat xExact := by
    rw [InnerProductSpace.mem_erealBregmanDistance_iff]
    refine ⟨A.adjoint w, hsrc, ?_⟩
    rw [← EReal.coe_toReal hxHat_top (hbot xHat), ← EReal.coe_toReal hxExact_top (hbot xExact),
      ← EReal.coe_sub, ← EReal.coe_sub]
  have hd_nn : 0 ≤ d := EReal.coe_nonneg.mp (InnerProductSpace.erealBregmanDistance_nonneg hd_mem)
  have hinner_bd : -⟪A.adjoint w, xHat - xExact⟫_ℝ ≤ (‖w‖ * (M_res + 1)) * δ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hxEq]
    calc -⟪w, A xHat - yExact⟫_ℝ
        ≤ |⟪w, A xHat - yExact⟫_ℝ| := neg_le_abs _
      _ ≤ ‖w‖ * ‖A xHat - yExact‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * ((M_res + 1) * δ) :=
          mul_le_mul_of_nonneg_left hxHat_exact (norm_nonneg w)
      _ = (‖w‖ * (M_res + 1)) * δ := by ring
  refine ⟨d, hd_mem, hd_nn, ?_⟩
  dsimp only [d, C]
  linarith

end BregmanConvergence

end Papers.arxiv_2205_06493
