module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, "Regularization Theory of
   the Analytic Deep Prior Approach", arXiv:2205.06493 (v2), https://arxiv.org/abs/2205.06493,
   DOI: https://doi.org/10.1088/1361-6420/ac9011. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ERealTikhonov

/-!
# Analytic Deep Prior Foundations and Inner Minimizer Continuity

This module sets up the core operator-learning optimization formulations for the Analytic Deep Prior
(ADP) and early-stopped ADP-`\beta` inverse-problem approaches on real Hilbert spaces `X` and `Y`.

The underlying extended-real Bregman distance and inner Tikhonov variational theory are reused
directly from `PaperLib.Analysis.InnerProductSpace.ERealTikhonov`
(`InnerProductSpace.erealBregmanDistance`, `ContinuousLinearMap.erealTikhonovFunctional`, and
`ContinuousLinearMap.erealTikhonovMinimizer`).

## Main declarations

* `Papers.arxiv_2205_06493.adpDualFunctional`: the extended-real dual constraint functional
  `\tilde{R}(x) = \inf_{v \in \partial R(x)} \langle v, x \rangle` for a penalty `R : X → EReal`.
* `Papers.arxiv_2205_06493.adpCandidateSet`: the set `U_{\alpha R}` of all global minimizers of
  inner Tikhonov functionals `(1 / 2) ‖B x - y^\delta‖^2 + \alpha R(x)` as `B` ranges over
  `L(X, Y)`.
* `Papers.arxiv_2205_06493.adpDualConstraintSet`: the subdifferential side-constraint set
  `\{x \in X \mid \exists v \in \partial R(x), \alpha \langle v, x \rangle \le \|y^\delta\|^2/4\}`.
* `Papers.arxiv_2205_06493.IsADPSolution`,
  `Papers.arxiv_2205_06493.isADPSolution_iff_forall_pair`,
  `Papers.arxiv_2205_06493.isADPSolution_iff_erealTikhonovMinimizer`: bilevel solution predicate
  for ADP.
* `Papers.arxiv_2205_06493.IsADPBetaSolution`,
  `Papers.arxiv_2205_06493.isADPBetaSolution_iff_erealTikhonovMinimizer`: bilevel solution
  predicate for the regularized ADP-`\beta` model.
* `Papers.arxiv_2205_06493.continuous_adpInnerMinimizer`: norm continuity of `B ↦ x(B)` on
  `L(X, Y)` for strongly convex, weakly lower semicontinuous, norm-coercive, nonnegative proper
  penalties `R`.

## Source correspondence

* `main_v2.tex`:
  * `\label{def_assumptions}` (lines 116–123): carried directly via Hilbert-space and penalty
    regularity hypotheses without packed `Prop`-fielded records.
  * Bregman distance (lines 127–132): canonical `InnerProductSpace.erealBregmanDistance`.
  * Inner Tikhonov problem (`\label{eq_minproblemB}`, line 145): canonical
    `ContinuousLinearMap.erealTikhonovFunctional`.
  * ADP bilevel problem (`\label{eq_ADP}`, lines 150–155):
    `Papers.arxiv_2205_06493.IsADPSolution`.
  * ADP-`\beta` bilevel problem (`\label{eq_ADPbeta}`, lines 159–163):
    `Papers.arxiv_2205_06493.IsADPBetaSolution`.
  * Inner minimizer continuity (`\label{theo_xBstetig}`, lines 169–175):
    `Papers.arxiv_2205_06493.continuous_adpInnerMinimizer`.
  * Candidate set `U_{\alpha R}` (line 196): `Papers.arxiv_2205_06493.adpCandidateSet`.
  * Dual side constraint and `\tilde{R}` (`\label{eq_altForm_allg}`,
    lines 234–240, 362–368): `Papers.arxiv_2205_06493.adpDualConstraintSet`,
    `Papers.arxiv_2205_06493.adpDualFunctional`.

## Formalization Notes

* `\label{theo_xBstetig}` (`main_v2.tex`, lines 169–175) omits the
  explicit `0 < α` assumption (as well as properness `R ≢ ∞` from `\label{def_assumptions}`): at
  `α = 0` with `R(x) = (1 / 2) * (x - 1) ^ 2` on `ℝ`, `B_n = (1 / (n + 1)) • id → 0` has unique
  minimizers `n + 1 → ∞` while every `x : ℝ` minimizes the limit `B = 0`; see
  `README.md#formalization-notes` and
  `Papers.arxiv_2205_06493.not_unique_or_tendsto_innerMinimizer_alpha_zero` in `Errata.lean`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2205_06493

section DualFunctional

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The extended-real dual constraint functional
`\tilde{R}(x) = \inf_{v \in \partial R(x)} \langle v, x \rangle` associated with a penalty
`R : X → EReal`. When `\partial R(x)` is empty, this equals `⊤` in `EReal`. -/
noncomputable def adpDualFunctional (R : X → EReal) (x : X) : EReal :=
  sInf ((fun v : X ↦ (⟪v, x⟫_ℝ : EReal)) '' TauCeti.subdifferential (innerₗ X) R x)

/-- Definitional formula for `Papers.arxiv_2205_06493.adpDualFunctional`. -/
theorem adpDualFunctional_def (R : X → EReal) (x : X) :
    adpDualFunctional R x =
      sInf ((fun v : X ↦ (⟪v, x⟫_ℝ : EReal)) '' TauCeti.subdifferential (innerₗ X) R x) := by
  rfl

/-- Characterization of lower bounds on `Papers.arxiv_2205_06493.adpDualFunctional`. -/
theorem le_adpDualFunctional_iff {R : X → EReal} {x : X} {a : EReal} :
    a ≤ adpDualFunctional R x ↔
      ∀ v ∈ TauCeti.subdifferential (innerₗ X) R x, a ≤ (⟪v, x⟫_ℝ : EReal) := by
  rw [adpDualFunctional_def, le_sInf_iff]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- When `∂R(x)` is empty, `Papers.arxiv_2205_06493.adpDualFunctional R x` equals `⊤`. -/
theorem adpDualFunctional_eq_top_of_subdifferential_eq_empty {R : X → EReal} {x : X}
    (hempty : TauCeti.subdifferential (innerₗ X) R x = ∅) :
    adpDualFunctional R x = ⊤ := by
  rw [adpDualFunctional_def, hempty, image_empty, sInf_empty]

/-- Every subgradient `v ∈ ∂R(x)` bounds `Papers.arxiv_2205_06493.adpDualFunctional R x` from
above by `⟪v, x⟫_ℝ`. -/
theorem adpDualFunctional_le_of_mem_subdifferential {R : X → EReal} {x v : X}
    (hv : v ∈ TauCeti.subdifferential (innerₗ X) R x) :
    adpDualFunctional R x ≤ (⟪v, x⟫_ℝ : EReal) := by
  rw [adpDualFunctional_def]
  exact sInf_le ⟨v, hv, rfl⟩

/-- If `R` is finite at `0` (`R 0 ≠ ⊤`) and `v ∈ ∂R(x)`, then `R x - R 0 ≤ ⟪v, x⟫_ℝ`. -/
theorem sub_coe_le_inner_of_mem_subdifferential {R : X → EReal} (hR0 : R 0 ≠ ⊤)
    {x v : X} (hv : v ∈ TauCeti.subdifferential (innerₗ X) R x) :
    (R x).toReal - (R 0).toReal ≤ ⟪v, x⟫_ℝ := by
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hv hR0
  rw [innerₗ_apply_apply, zero_sub, inner_neg_left, real_inner_comm] at hsub
  linarith

/-- If `R` is finite at `0`, then `R x - R 0 ≤ adpDualFunctional R x`. -/
theorem sub_le_adpDualFunctional {R : X → EReal} (hR0 : R 0 ≠ ⊤) (x : X) :
    R x - (((R 0).toReal : ℝ) : EReal) ≤ adpDualFunctional R x := by
  rw [le_adpDualFunctional_iff]
  intro v hv
  have hRx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hv
  have hRx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hv
  have hle := sub_coe_le_inner_of_mem_subdifferential hR0 hv
  rw [← EReal.coe_toReal hRx_top hRx_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact hle

/-- If `R` is nonnegative everywhere and finite at `0`, then
`(-(R 0).toReal : EReal) ≤ adpDualFunctional R x`. -/
theorem neg_coe_le_adpDualFunctional_of_nonneg {R : X → EReal} (hR_nn : ∀ z, 0 ≤ R z)
    (hR0 : R 0 ≠ ⊤) (x : X) :
    (((-(R 0).toReal : ℝ) : EReal)) ≤ adpDualFunctional R x := by
  have hsub := sub_le_adpDualFunctional hR0 x
  have h0x : (((0 : ℝ) - (R 0).toReal : ℝ) : EReal) ≤ R x - (((R 0).toReal : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_zero]
    exact EReal.sub_le_sub (hR_nn x) le_rfl
  simpa only [zero_sub] using h0x.trans hsub

/-- Nonnegativity and finiteness of `R` at `0` prevent `adpDualFunctional R x` from taking `⊥`. -/
theorem adpDualFunctional_ne_bot_of_nonneg {R : X → EReal} (hR_nn : ∀ z, 0 ≤ R z)
    (hR0 : R 0 ≠ ⊤) (x : X) : adpDualFunctional R x ≠ ⊥ :=
  (EReal.bot_lt_coe (-(R 0).toReal) |>.trans_le
    (neg_coe_le_adpDualFunctional_of_nonneg hR_nn hR0 x)).ne'

end DualFunctional

section DualConstraint

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]

/-- The subdifferential side-constraint set
`\{x \in X \mid \exists v \in \partial R(x), \alpha \langle v, x \rangle \le \|y^\delta\|^2 / 4\}`
characterizing the ADP feasible region. -/
def adpDualConstraintSet (yδ : Y) (α : ℝ) (R : X → EReal) : Set X :=
  {x : X | ∃ v ∈ TauCeti.subdifferential (innerₗ X) R x, α * ⟪v, x⟫_ℝ ≤ ‖yδ‖ ^ 2 / 4}

/-- Definitional characterization of `Papers.arxiv_2205_06493.adpDualConstraintSet`. -/
theorem adpDualConstraintSet_def (yδ : Y) (α : ℝ) (R : X → EReal) :
    adpDualConstraintSet yδ α R =
      {x : X | ∃ v ∈ TauCeti.subdifferential (innerₗ X) R x,
        α * ⟪v, x⟫_ℝ ≤ ‖yδ‖ ^ 2 / 4} := by
  rfl

@[simp, grind =]
theorem mem_adpDualConstraintSet_iff {yδ : Y} {α : ℝ} {R : X → EReal} {x : X} :
    x ∈ adpDualConstraintSet yδ α R ↔
      ∃ v ∈ TauCeti.subdifferential (innerₗ X) R x, α * ⟪v, x⟫_ℝ ≤ ‖yδ‖ ^ 2 / 4 := by
  rfl

end DualConstraint

section ProblemDefinitions

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The ADP candidate set `U_{\alpha R}` of all global minimizers of inner Tikhonov functionals
`(1 / 2) ‖B x - y^\delta‖^2 + \alpha R(x)` as the operator `B` ranges over `X →L[ℝ] Y`. -/
def adpCandidateSet (yδ : Y) (α : ℝ) (R : X → EReal) : Set X :=
  {x₀ : X | ∃ B : X →L[ℝ] Y, IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀}

/-- Definitional characterization of `Papers.arxiv_2205_06493.adpCandidateSet`. -/
theorem adpCandidateSet_def (yδ : Y) (α : ℝ) (R : X → EReal) :
    adpCandidateSet yδ α R =
      {x₀ : X | ∃ B : X →L[ℝ] Y, IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀} := by
  rfl

@[simp, grind =]
theorem mem_adpCandidateSet_iff {yδ : Y} {α : ℝ} {R : X → EReal} {x₀ : X} :
    x₀ ∈ adpCandidateSet yδ α R ↔
      ∃ B : X →L[ℝ] Y, IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀ := by
  rfl

/-- For strongly convex, weakly lower semicontinuous, norm-coercive proper `R`, the canonical
inner minimizer belongs to `adpCandidateSet`. -/
theorem erealTikhonovMinimizer_mem_adpCandidateSet [CompleteSpace X]
    (B : X →L[ℝ] Y) (yδ : Y) {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {R : X → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    B.erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom ∈
      adpCandidateSet yδ α R :=
  ⟨B, B.erealTikhonovMinimizer_spec yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom⟩

/-- Bilevel solution predicate for the Analytic Deep Prior (ADP) problem: `(B, x₀)` is an ADP
solution for forward operator `A`, datum `y^\delta`, parameter `\alpha`, and penalty `R` when
`x₀` globally minimizes the inner functional `B.erealTikhonovFunctional y^\delta \alpha R` and
minimizes the data fidelity `(1 / 2) ‖A x - y^\delta‖^2` over `adpCandidateSet y^\delta \alpha R`.
-/
def IsADPSolution (A : X →L[ℝ] Y) (yδ : Y) (α : ℝ) (R : X → EReal)
    (B : X →L[ℝ] Y) (x₀ : X) : Prop :=
  IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀ ∧
    IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2) (adpCandidateSet yδ α R) x₀

/-- Definitional characterization of `Papers.arxiv_2205_06493.IsADPSolution`. -/
theorem isADPSolution_def (A : X →L[ℝ] Y) (yδ : Y) (α : ℝ) (R : X → EReal)
    (B : X →L[ℝ] Y) (x₀ : X) :
    IsADPSolution A yδ α R B x₀ ↔
      IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀ ∧
        IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2) (adpCandidateSet yδ α R) x₀ := by
  rfl

/-- Characterization of `Papers.arxiv_2205_06493.IsADPSolution` via quantification over all inner
minimizer pairs `(B', x')`. -/
@[simp, grind =]
theorem isADPSolution_iff_forall_pair {A : X →L[ℝ] Y} {yδ : Y} {α : ℝ} {R : X → EReal}
    {B : X →L[ℝ] Y} {x₀ : X} :
    IsADPSolution A yδ α R B x₀ ↔
      IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀ ∧
        ∀ (B' : X →L[ℝ] Y) (x' : X), IsMinOn (B'.erealTikhonovFunctional yδ α R) univ x' →
          (1 / 2 : ℝ) * ‖A x₀ - yδ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖A x' - yδ‖ ^ 2 := by
  rw [isADPSolution_def]
  constructor
  · rintro ⟨hmin_in, hmin_out⟩
    exact ⟨hmin_in, fun B' x' hx' ↦ isMinOn_iff.mp hmin_out x' ⟨B', hx'⟩⟩
  · rintro ⟨hmin_in, hpair⟩
    refine ⟨hmin_in, isMinOn_iff.mpr fun x' hx' ↦ ?_⟩
    obtain ⟨B', hB'⟩ := hx'
    exact hpair B' x' hB'

/-- Characterization of existential solvability `∃ B, IsADPSolution A yδ α R B x₀` as constrained
minimization of `(1 / 2) ‖A x - y^\delta‖^2` over `adpCandidateSet yδ α R`. -/
theorem exists_isADPSolution_iff {A : X →L[ℝ] Y} {yδ : Y} {α : ℝ} {R : X → EReal} {x₀ : X} :
    (∃ B : X →L[ℝ] Y, IsADPSolution A yδ α R B x₀) ↔
      x₀ ∈ adpCandidateSet yδ α R ∧
        IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2) (adpCandidateSet yδ α R) x₀ := by
  constructor
  · rintro ⟨B, hmin_in, hmin_out⟩
    exact ⟨⟨B, hmin_in⟩, hmin_out⟩
  · rintro ⟨⟨B, hmin_in⟩, hmin_out⟩
    exact ⟨B, hmin_in, hmin_out⟩

/-- Single-valued inner-minimizer characterization of `IsADPSolution` when `R` is strongly convex
and satisfies the standard variational regularity hypotheses. -/
theorem isADPSolution_iff_erealTikhonovMinimizer [CompleteSpace X]
    (A : X →L[ℝ] Y) (yδ : Y) {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {R : X → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    (B : X →L[ℝ] Y) (x₀ : X) :
    IsADPSolution A yδ α R B x₀ ↔
      x₀ = B.erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom ∧
        IsMinOn (fun B' : X →L[ℝ] Y ↦
          (1 / 2 : ℝ) * ‖A (B'.erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc
            hR_bot hR_dom) - yδ‖ ^ 2) univ B := by
  rw [isADPSolution_iff_forall_pair]
  constructor
  · rintro ⟨hmin_in, hpair⟩
    have hx_eq := B.erealTikhonovMinimizer_eq yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom hmin_in
    refine ⟨hx_eq, isMinOn_iff.mpr fun B' _ ↦ ?_⟩
    rw [← hx_eq]
    exact hpair B' _ (B'.erealTikhonovMinimizer_spec yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom)
  · rintro ⟨rfl, hminB⟩
    refine ⟨B.erealTikhonovMinimizer_spec yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom, ?_⟩
    intro B' x' hx'
    have hx'_eq :=
      B'.erealTikhonovMinimizer_eq yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom hx'
    rw [hx'_eq]
    exact isMinOn_iff.mp hminB B' (mem_univ B')

/-- Bilevel solution predicate for the early-stopped regularized ADP-`\beta` model: `(B, x₀)` is an
ADP-`\beta` solution when `x₀` minimizes the inner Tikhonov problem for `B` and `(B, x₀)` minimizes
`(1 / 2) ‖A x - y^\delta‖^2 + \beta ‖B - A‖^2` over all inner-optimal pairs `(B', x')`. -/
def IsADPBetaSolution (A : X →L[ℝ] Y) (yδ : Y) (α β : ℝ) (R : X → EReal)
    (B : X →L[ℝ] Y) (x₀ : X) : Prop :=
  IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀ ∧
    ∀ (B' : X →L[ℝ] Y) (x' : X), IsMinOn (B'.erealTikhonovFunctional yδ α R) univ x' →
      (1 / 2 : ℝ) * ‖A x₀ - yδ‖ ^ 2 + β * ‖B - A‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖A x' - yδ‖ ^ 2 + β * ‖B' - A‖ ^ 2

/-- Definitional characterization of `Papers.arxiv_2205_06493.IsADPBetaSolution`. -/
theorem isADPBetaSolution_def (A : X →L[ℝ] Y) (yδ : Y) (α β : ℝ) (R : X → EReal)
    (B : X →L[ℝ] Y) (x₀ : X) :
    IsADPBetaSolution A yδ α β R B x₀ ↔
      IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀ ∧
        ∀ (B' : X →L[ℝ] Y) (x' : X), IsMinOn (B'.erealTikhonovFunctional yδ α R) univ x' →
          (1 / 2 : ℝ) * ‖A x₀ - yδ‖ ^ 2 + β * ‖B - A‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖A x' - yδ‖ ^ 2 + β * ‖B' - A‖ ^ 2 := by
  rfl

/-- Simp characterization of `Papers.arxiv_2205_06493.IsADPBetaSolution`. -/
@[simp, grind =]
theorem isADPBetaSolution_iff {A : X →L[ℝ] Y} {yδ : Y} {α β : ℝ} {R : X → EReal}
    {B : X →L[ℝ] Y} {x₀ : X} :
    IsADPBetaSolution A yδ α β R B x₀ ↔
      IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀ ∧
        ∀ (B' : X →L[ℝ] Y) (x' : X), IsMinOn (B'.erealTikhonovFunctional yδ α R) univ x' →
          (1 / 2 : ℝ) * ‖A x₀ - yδ‖ ^ 2 + β * ‖B - A‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖A x' - yδ‖ ^ 2 + β * ‖B' - A‖ ^ 2 := by
  rfl

/-- Single-valued inner-minimizer characterization of `IsADPBetaSolution` when `R` is strongly
convex and satisfies the standard variational regularity hypotheses. -/
theorem isADPBetaSolution_iff_erealTikhonovMinimizer [CompleteSpace X]
    (A : X →L[ℝ] Y) (yδ : Y) {α m : ℝ} (β : ℝ) (hα : 0 < α) (hm : 0 < m) {R : X → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    (B : X →L[ℝ] Y) (x₀ : X) :
    IsADPBetaSolution A yδ α β R B x₀ ↔
      x₀ = B.erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom ∧
        IsMinOn (fun B' : X →L[ℝ] Y ↦
          (1 / 2 : ℝ) * ‖A (B'.erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc
            hR_bot hR_dom) - yδ‖ ^ 2 + β * ‖B' - A‖ ^ 2) univ B := by
  rw [isADPBetaSolution_iff]
  constructor
  · rintro ⟨hmin_in, hpair⟩
    have hx_eq := B.erealTikhonovMinimizer_eq yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom hmin_in
    refine ⟨hx_eq, isMinOn_iff.mpr fun B' _ ↦ ?_⟩
    rw [← hx_eq]
    exact hpair B' _ (B'.erealTikhonovMinimizer_spec yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom)
  · rintro ⟨rfl, hminB⟩
    refine ⟨B.erealTikhonovMinimizer_spec yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom, ?_⟩
    intro B' x' hx'
    have hx'_eq :=
      B'.erealTikhonovMinimizer_eq yδ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom hx'
    rw [hx'_eq]
    exact isMinOn_iff.mp hminB B' (mem_univ B')

end ProblemDefinitions

section InnerMinimizerContinuity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Continuity of the unique inner Tikhonov minimizer `B ↦ x(B)` in the operator norm topology
on `X →L[ℝ] Y`, for strongly convex (`0 < m`), weakly lower semicontinuous, norm-coercive,
nonnegative proper penalties `R : X → [0, ∞]` and `0 < α`. -/
theorem continuous_adpInnerMinimizer (yδ : Y) {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    {R : X → EReal} (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_nonneg : ∀ z, 0 ≤ R z) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    Continuous (fun B : X →L[ℝ] Y ↦
      B.erealTikhonovMinimizer yδ hα hm hR_sc hR_lsc hR_coerc
        (fun z ↦ (EReal.bot_lt_zero.trans_le (hR_nonneg z)).ne') hR_dom) :=
  continuous_iff_seqContinuous.mpr fun _ _ hB ↦
    ContinuousLinearMap.tendsto_erealTikhonovMinimizer hα hm hR_sc hR_lsc hR_coerc
      (fun z ↦ (EReal.bot_lt_zero.trans_le (hR_nonneg z)).ne') hR_dom hB tendsto_const_nhds

end InnerMinimizerContinuity

end Papers.arxiv_2205_06493
