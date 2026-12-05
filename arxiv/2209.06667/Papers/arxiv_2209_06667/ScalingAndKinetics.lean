module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dimensional Scaling, Conservation Laws, and QSSA Algebraic Root

This module formalizes under standard Lean axioms the dimensional and nondimensional kinetic
models, bidirectional scaling equivalence, mass conservation laws, and the algebraic
quasi-steady-state root `qssaRoot` (together with its sharp existence criterion, monotonicity, and
implicit derivative) for intracellular lipolysis with diacylglycerol transacylation
(`arXiv:2209.06667v1`, Sections 1–2 and the opening of Section 4).

## Main declarations

- `Papers.arxiv_2209_06667.dimM1`, `Papers.arxiv_2209_06667.dimM2`,
  `Papers.arxiv_2209_06667.dimTau`, `Papers.arxiv_2209_06667.IsDimLipolysisSolution`,
  `Papers.arxiv_2209_06667.dim_fattyAcid_conservation`,
  `Papers.arxiv_2209_06667.dim_glycerol_conservation`: dimensional Michaelis–Menten and
  mass-action rates, four-species dimensional ODE solution predicate on `[0, ∞)`, and exact
  conservation of fatty acid and glycerol moieties.
- `Papers.arxiv_2209_06667.m1`, `Papers.arxiv_2209_06667.m2`,
  `Papers.arxiv_2209_06667.dgLoss`, `Papers.arxiv_2209_06667.IsLipolysisSolution`,
  `Papers.arxiv_2209_06667.IsSQSubsystemSolution`,
  `Papers.arxiv_2209_06667.isDimLipolysisSolution_iff_nondim`,
  `Papers.arxiv_2209_06667.hasDerivWithinAt_rescaled_q`,
  `Papers.arxiv_2209_06667.nondim_fattyAcid_conservation`,
  `Papers.arxiv_2209_06667.nondim_glycerol_conservation`: nondimensional reaction rates and their
  calculus/monotonicity API, closed `(s, q)` subsystem and downstream integral reconstruction of
  `(p, f)`, bidirectional scaling equivalence, and nondimensional conservation laws.
- `Papers.arxiv_2209_06667.existsUnique_dgLoss_eq`,
  `Papers.arxiv_2209_06667.not_exists_dgLoss_eq_of_kappa_eq_zero`,
  `Papers.arxiv_2209_06667.qssaRoot`, `Papers.arxiv_2209_06667.qssaRoot_spec`,
  `Papers.arxiv_2209_06667.hasDerivAt_qssaRoot`: existence, uniqueness, sharpness, smoothness,
  and implicit derivative of the nonnegative QSSA root solving `V * dgLoss κ q = m1 K s`.

## Source correspondence

- `ArXiv.tex`, Section 1 (`\eqref{eq:01}`, `\eqref{eq:masscons}`,
  lines 304–349): `dimM1`, `dimM2`, `dimTau`, `IsDimLipolysisSolution`,
  `dim_fattyAcid_conservation`, `dim_glycerol_conservation`.
- `ArXiv.tex`, Section 2 (`\eqref{eq:scaleq}`, `\eqref{eq:02a}`,
  `\eqref{eq:02b}`, `\eqref{eq:02c}`, lines 523–595): `m1`, `m2`, `dgLoss`,
  `IsLipolysisSolution`, `IsSQSubsystemSolution`, `hasDerivWithinAt_rescaled_q`,
  `isDimLipolysisSolution_iff_nondim`, `nondim_fattyAcid_conservation`,
  `nondim_glycerol_conservation`, `nondim_reduced_fattyAcid_conservation`.
- `ArXiv.tex`, Section 4 (`\eqref{QSSA}`, `\eqref{useful}`,
  lines 840–877, 1028–1039): `existsUnique_dgLoss_eq`, `not_exists_dgLoss_eq_of_kappa_eq_zero`,
  `qssaRoot`, `qssaRoot_spec`, `hasDerivAt_qssaRoot`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

/-! ## 1. Dimensional Kinetics, ODE System, and Mass Conservation -/

/-- Dimensional Michaelis–Menten reaction rate `V₁ * s / (K₁ + s)` for triacylglycerol (TG)
hydrolysis. -/
def dimM1 (V₁ K₁ s : ℝ) : ℝ := V₁ * s / (K₁ + s)

/-- Defining equality for `dimM1`. -/
theorem dimM1_def (V₁ K₁ s : ℝ) : dimM1 V₁ K₁ s = V₁ * s / (K₁ + s) := rfl

/-- Pointwise evaluation of `dimM1` at zero substrate concentration. -/
@[simp, grind =]
theorem dimM1_zero (V₁ K₁ : ℝ) : dimM1 V₁ K₁ 0 = 0 := by simp [dimM1]

/-- Dimensional Michaelis–Menten reaction rate `V₂ * q / (K₂ + q)` for diacylglycerol (DG)
hydrolysis. -/
def dimM2 (V₂ K₂ q : ℝ) : ℝ := V₂ * q / (K₂ + q)

/-- Defining equality for `dimM2`. -/
theorem dimM2_def (V₂ K₂ q : ℝ) : dimM2 V₂ K₂ q = V₂ * q / (K₂ + q) := rfl

/-- Pointwise evaluation of `dimM2` at zero intermediate concentration. -/
@[simp, grind =]
theorem dimM2_zero (V₂ K₂ : ℝ) : dimM2 V₂ K₂ 0 = 0 := by simp [dimM2]

/-- Dimensional mass-action reaction rate `σ * q ^ 2` for diacylglycerol (DG) transacylation
`2 DG → TG + MG`. -/
def dimTau (σ q : ℝ) : ℝ := σ * q ^ 2

/-- Defining equality for `dimTau`. -/
theorem dimTau_def (σ q : ℝ) : dimTau σ q = σ * q ^ 2 := rfl

/-- Pointwise evaluation of `dimTau` at zero intermediate concentration. -/
@[simp, grind =]
theorem dimTau_zero (σ : ℝ) : dimTau σ 0 = 0 := by simp [dimTau]

/-- Solution predicate on `[0, ∞)` for the dimensional four-species intracellular lipolysis ODE
system governing TG (`s`), DG (`q`), MG (`p`), and fatty acids (`f`). -/
def IsDimLipolysisSolution (V₁ K₁ V₂ K₂ σ : ℝ) (s q p f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt s (-dimM1 V₁ K₁ (s t) + dimTau σ (q t)) (Ici 0) t ∧
    HasDerivWithinAt q (dimM1 V₁ K₁ (s t) - dimM2 V₂ K₂ (q t) - 2 * dimTau σ (q t)) (Ici 0) t ∧
    HasDerivWithinAt p (dimM2 V₂ K₂ (q t) + dimTau σ (q t)) (Ici 0) t ∧
    HasDerivWithinAt f (dimM1 V₁ K₁ (s t) + dimM2 V₂ K₂ (q t)) (Ici 0) t

/-- Defining equality for `IsDimLipolysisSolution`. -/
theorem isDimLipolysisSolution_def (V₁ K₁ V₂ K₂ σ : ℝ) (s q p f : ℝ → ℝ) :
    IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f =
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-dimM1 V₁ K₁ (s t) + dimTau σ (q t)) (Ici 0) t ∧
        HasDerivWithinAt q
          (dimM1 V₁ K₁ (s t) - dimM2 V₂ K₂ (q t) - 2 * dimTau σ (q t)) (Ici 0) t ∧
        HasDerivWithinAt p (dimM2 V₂ K₂ (q t) + dimTau σ (q t)) (Ici 0) t ∧
        HasDerivWithinAt f (dimM1 V₁ K₁ (s t) + dimM2 V₂ K₂ (q t)) (Ici 0) t := rfl

/-- Unfolding characterization of `IsDimLipolysisSolution`. -/
@[simp, grind =]
theorem isDimLipolysisSolution_iff {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ} :
    IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-dimM1 V₁ K₁ (s t) + dimTau σ (q t)) (Ici 0) t ∧
        HasDerivWithinAt q
          (dimM1 V₁ K₁ (s t) - dimM2 V₂ K₂ (q t) - 2 * dimTau σ (q t)) (Ici 0) t ∧
        HasDerivWithinAt p (dimM2 V₂ K₂ (q t) + dimTau σ (q t)) (Ici 0) t ∧
        HasDerivWithinAt f (dimM1 V₁ K₁ (s t) + dimM2 V₂ K₂ (q t)) (Ici 0) t := Iff.rfl

/-- Right-continuity of `s` on `[0, ∞)` for a dimensional lipolysis solution. -/
theorem IsDimLipolysisSolution.continuousOn_s {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) : ContinuousOn s (Ici 0) :=
  fun t ht ↦ (h t ht).1.continuousWithinAt

/-- Continuity of `q` on `[0, ∞)` for a dimensional lipolysis solution. -/
theorem IsDimLipolysisSolution.continuousOn_q {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) : ContinuousOn q (Ici 0) :=
  fun t ht ↦ (h t ht).2.1.continuousWithinAt

/-- Continuity of `p` on `[0, ∞)` for a dimensional lipolysis solution. -/
theorem IsDimLipolysisSolution.continuousOn_p {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) : ContinuousOn p (Ici 0) :=
  fun t ht ↦ (h t ht).2.2.1.continuousWithinAt

/-- Continuity of `f` on `[0, ∞)` for a dimensional lipolysis solution. -/
theorem IsDimLipolysisSolution.continuousOn_f {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) : ContinuousOn f (Ici 0) :=
  fun t ht ↦ (h t ht).2.2.2.continuousWithinAt

/-- Two-sided derivative of `s` at `0 < t` for a dimensional lipolysis solution. -/
theorem IsDimLipolysisSolution.hasDerivAt_s {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (-dimM1 V₁ K₁ (s t) + dimTau σ (q t)) t :=
  (h t ht.le).1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `q` at `0 < t` for a dimensional lipolysis solution. -/
theorem IsDimLipolysisSolution.hasDerivAt_q {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt q (dimM1 V₁ K₁ (s t) - dimM2 V₂ K₂ (q t) - 2 * dimTau σ (q t)) t :=
  (h t ht.le).2.1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `p` at `0 < t` for a dimensional lipolysis solution. -/
theorem IsDimLipolysisSolution.hasDerivAt_p {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt p (dimM2 V₂ K₂ (q t) + dimTau σ (q t)) t :=
  (h t ht.le).2.2.1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `f` at `0 < t` for a dimensional lipolysis solution. -/
theorem IsDimLipolysisSolution.hasDerivAt_f {V₁ K₁ V₂ K₂ σ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (dimM1 V₁ K₁ (s t) + dimM2 V₂ K₂ (q t)) t :=
  (h t ht.le).2.2.2.hasDerivAt (Ici_mem_nhds ht)

/-- Helper: any function on `[0, ∞)` whose right-hand derivative vanishes identically on `[0, ∞)` is
constant (`g t = g 0` for all `t ≥ 0`). -/
theorem eq_zero_on_Ici_of_hasDerivWithinAt_zero {g : ℝ → ℝ}
    (hg : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  have hc : ContinuousOn g (Ici 0) := fun τ hτ ↦ (hg τ hτ).continuousWithinAt
  have hd : ∀ τ ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt g 0 (interior (Ici 0)) τ :=
    fun τ hτ ↦ (hg τ (interior_subset hτ)).mono interior_subset
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hc hd (fun _ _ ↦ le_rfl) le_rfl ht ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc hd (fun _ _ ↦ le_rfl) le_rfl ht ht)

/-- Dimensional conservation of total fatty acid moieties:
`3 * s(t) + 2 * q(t) + p(t) + f(t) = 3 * s₀ + 2 * q₀` for all `t ≥ 0`. -/
theorem dim_fattyAcid_conservation {V₁ K₁ V₂ K₂ σ s₀ q₀ : ℝ} {s q p f : ℝ → ℝ}
    (hsol : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f)
    (hs0 : s 0 = s₀) (hq0 : q 0 = q₀) (hp0 : p 0 = 0) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    3 * s t + 2 * q t + p t + f t = 3 * s₀ + 2 * q₀ := by
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero
    (g := fun τ ↦ 3 * s τ + 2 * q τ + p τ + f τ) (fun τ hτ ↦ by
      obtain ⟨hs, hq, hp, hf⟩ := hsol τ hτ
      exact ((((hs.const_mul 3).add (hq.const_mul 2)).add hp).add hf).congr_deriv (by ring)) ht
  simpa [hs0, hq0, hp0, hf0] using hconst

/-- Dimensional conservation of total glycerol backbone moieties:
`s(t) + q(t) + p(t) = s₀ + q₀` for all `t ≥ 0`. -/
theorem dim_glycerol_conservation {V₁ K₁ V₂ K₂ σ s₀ q₀ : ℝ} {s q p f : ℝ → ℝ}
    (hsol : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f)
    (hs0 : s 0 = s₀) (hq0 : q 0 = q₀) (hp0 : p 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    s t + q t + p t = s₀ + q₀ := by
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero
    (g := fun τ ↦ s τ + q τ + p τ) (fun τ hτ ↦ by
      obtain ⟨hs, hq, hp, _⟩ := hsol τ hτ
      exact ((hs.add hq).add hp).congr_deriv (by ring)) ht
  simpa [hs0, hq0, hp0] using hconst

/-! ## 2. Nondimensional Kinetics, Rescaling Equivalence, and Conservation Laws -/

/-- Nondimensional Michaelis–Menten rate `s / (K + s)` for TG hydrolysis. -/
def m1 (K s : ℝ) : ℝ := s / (K + s)

/-- Defining equality for `m1`. -/
theorem m1_def (K s : ℝ) : m1 K s = s / (K + s) := rfl

@[simp, grind =]
theorem m1_zero (K : ℝ) : m1 K 0 = 0 := by simp [m1]

/-- Nondimensional Michaelis–Menten rate `q / (1 + q)` for DG hydrolysis. -/
def m2 (q : ℝ) : ℝ := q / (1 + q)

/-- Defining equality for `m2`. -/
theorem m2_def (q : ℝ) : m2 q = q / (1 + q) := rfl

@[simp, grind =]
theorem m2_zero : m2 0 = 0 := by simp [m2]

/-- Combined nondimensional DG processing rate `d(q) = m2(q) + 2 * κ * q ^ 2`. -/
def dgLoss (κ q : ℝ) : ℝ := m2 q + 2 * κ * q ^ 2

/-- Defining equality for `dgLoss`. -/
theorem dgLoss_def (κ q : ℝ) : dgLoss κ q = m2 q + 2 * κ * q ^ 2 := rfl

@[simp, grind =]
theorem dgLoss_zero (κ : ℝ) : dgLoss κ 0 = 0 := by simp [dgLoss]

/-- Nonnegativity of `m1 K s` for `0 < K` and `0 ≤ s`. -/
theorem m1_nonneg {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) : 0 ≤ m1 K s :=
  div_nonneg hs (by linarith)

/-- Strict positivity of `m1 K s` for `0 < K` and `0 < s`. -/
theorem m1_pos {K s : ℝ} (hK : 0 < K) (hs : 0 < s) : 0 < m1 K s :=
  div_pos hs (by linarith)

/-- Strict upper bound `m1 K s < 1` for `0 < K` and `0 ≤ s`. -/
theorem m1_lt_one {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) : m1 K s < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- Nonnegativity of `m2 q` for `0 ≤ q`. -/
theorem m2_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ m2 q :=
  div_nonneg hq (by linarith)

/-- Strict positivity of `m2 q` for `0 < q`. -/
theorem m2_pos {q : ℝ} (hq : 0 < q) : 0 < m2 q :=
  div_pos hq (by linarith)

/-- Strict upper bound `m2 q < 1` for `0 ≤ q`. -/
theorem m2_lt_one {q : ℝ} (hq : 0 ≤ q) : m2 q < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- Nonnegativity of `dgLoss κ q` for `0 ≤ κ` and `0 ≤ q`. -/
theorem dgLoss_nonneg {κ q : ℝ} (hκ : 0 ≤ κ) (hq : 0 ≤ q) : 0 ≤ dgLoss κ q :=
  add_nonneg (m2_nonneg hq) (by positivity)

/-- Strict positivity of `dgLoss κ q` for `0 ≤ κ` and `0 < q`. -/
theorem dgLoss_pos {κ q : ℝ} (hκ : 0 ≤ κ) (hq : 0 < q) : 0 < dgLoss κ q :=
  add_pos_of_pos_of_nonneg (m2_pos hq) (by positivity)

/-- First derivative of `m1 K` at any `s` with `K + s ≠ 0`: `(m1 K)'(s) = K / (K + s) ^ 2`. -/
theorem hasDerivAt_m1 {K s : ℝ} (hKs : K + s ≠ 0) :
    HasDerivAt (m1 K) (K / (K + s) ^ 2) s := by
  have hd : HasDerivAt (fun x : ℝ ↦ x / (K + x))
      ((1 * (K + s) - s * 1) / (K + s) ^ 2) s :=
    (hasDerivAt_id s).div ((hasDerivAt_id s).const_add K) hKs
  exact hd.congr_deriv (by ring)

/-- Second derivative of `m1 K` at any `s` with `K + s ≠ 0`:
`(m1 K)''(s) = -2 * K / (K + s) ^ 3`. -/
theorem hasDerivAt_deriv_m1 {K s : ℝ} (hKs : K + s ≠ 0) :
    HasDerivAt (fun x ↦ K / (K + x) ^ 2) (-2 * K / (K + s) ^ 3) s := by
  have hKs' : HasDerivAt (fun x : ℝ ↦ K + x) 1 s := (hasDerivAt_id s).const_add K
  have hsq : HasDerivAt (fun x : ℝ ↦ (K + x) ^ 2) (2 * (K + s)) s := by
    convert (hKs'.mul hKs') using 1
    · ext x; dsimp only [Pi.mul_apply]; ring
    · ring
  have hd := (hasDerivAt_const s K).div hsq (pow_ne_zero 2 hKs)
  refine hd.congr_deriv ?_
  field_simp [hKs]
  ring

/-- `deriv (m1 K)` agrees with `fun x ↦ K / (K + x) ^ 2` on `{x | K + x ≠ 0}`, so `deriv (deriv
(m1 K)) s = -2 * K / (K + s) ^ 3` whenever `0 < K + s`. -/
theorem hasDerivAt_secondDeriv_m1 {K s : ℝ} (hKs : 0 < K + s) :
    HasDerivAt (deriv (m1 K)) (-2 * K / (K + s) ^ 3) s := by
  have hev : deriv (m1 K) =ᶠ[𝓝 s] fun x ↦ K / (K + x) ^ 2 := by
    have hopen : IsOpen {x : ℝ | 0 < K + x} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds hKs] with x hx
    exact (hasDerivAt_m1 (ne_of_gt hx)).deriv
  exact (hasDerivAt_deriv_m1 (ne_of_gt hKs)).congr_of_eventuallyEq hev

private lemma m2_eq_m1_one : m2 = m1 1 := rfl

/-- First derivative of `m2` at any `q` with `1 + q ≠ 0`: `m2'(q) = 1 / (1 + q) ^ 2`. -/
theorem hasDerivAt_m2 {q : ℝ} (hq : 1 + q ≠ 0) :
    HasDerivAt m2 (1 / (1 + q) ^ 2) q := by
  rw [m2_eq_m1_one]; exact hasDerivAt_m1 hq

/-- First derivative of `dgLoss κ` at any `q` with `1 + q ≠ 0`:
`(dgLoss κ)'(q) = 1 / (1 + q) ^ 2 + 4 * κ * q`. -/
theorem hasDerivAt_dgLoss (κ : ℝ) {q : ℝ} (hq : 1 + q ≠ 0) :
    HasDerivAt (dgLoss κ) (1 / (1 + q) ^ 2 + 4 * κ * q) q := by
  have hquad : HasDerivAt (fun x : ℝ ↦ 2 * κ * x ^ 2) (4 * κ * q) q := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * q) q := by
      convert (hasDerivAt_id q).mul (hasDerivAt_id q) using 1
      · ext x; simp [sq]
      · simp [two_mul]
    exact (hp.const_mul (2 * κ)).congr_deriv (by ring)
  exact (hasDerivAt_m2 hq).add hquad

/-- Strict monotonicity of `m1 K` on `(-K, ∞)` for `0 < K`. -/
theorem strictMonoOn_m1 {K : ℝ} (hK : 0 < K) : StrictMonoOn (m1 K) (Ioi (-K)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (-K)) ?_ fun s hs ↦ ?_
  · intro s hs
    exact (hasDerivAt_m1 (by linarith [mem_Ioi.mp hs])).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hs
    have hKs : 0 < K + s := by linarith [mem_Ioi.mp hs]
    rw [(hasDerivAt_m1 hKs.ne').deriv]
    positivity

/-- Strict monotonicity of `m1 K` on `[0, ∞)` for `0 < K`. -/
theorem strictMonoOn_m1_Ici {K : ℝ} (hK : 0 < K) : StrictMonoOn (m1 K) (Ici 0) :=
  (strictMonoOn_m1 hK).mono fun s (hs : 0 ≤ s) ↦ mem_Ioi.mpr (by linarith)

/-- Strict monotonicity of `m2` on `(-1, ∞)`. -/
theorem strictMonoOn_m2 : StrictMonoOn m2 (Ioi (-1)) := by
  rw [m2_eq_m1_one]; exact strictMonoOn_m1 zero_lt_one

/-- Strict monotonicity of `m2` on `[0, ∞)`. -/
theorem strictMonoOn_m2_Ici : StrictMonoOn m2 (Ici 0) :=
  strictMonoOn_m2.mono fun q (hq : 0 ≤ q) ↦ mem_Ioi.mpr (by linarith)

/-- Strict monotonicity of `dgLoss κ` on `[0, ∞)` for `0 ≤ κ`. -/
theorem strictMonoOn_dgLoss {κ : ℝ} (hκ : 0 ≤ κ) : StrictMonoOn (dgLoss κ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun q hq ↦ ?_
  · intro q (hq : 0 ≤ q)
    exact (hasDerivAt_dgLoss κ (by linarith)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hq
    have h1q : 0 < 1 + q := by linarith [mem_Ioi.mp hq]
    rw [(hasDerivAt_dgLoss κ h1q.ne').deriv]
    have hpos1 : 0 < 1 / (1 + q) ^ 2 := by positivity
    have hnonneg2 : 0 ≤ 4 * κ * q := mul_nonneg (mul_nonneg (by norm_num) hκ) (mem_Ioi.mp hq).le
    linarith

/-- Solution predicate on `[0, ∞)` for the nondimensional four-species lipolysis ODE system. -/
def IsLipolysisSolution (K L V κ : ℝ) (s q p f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt s (-m1 K (s t) + V * κ * q t ^ 2) (Ici 0) t ∧
    HasDerivWithinAt q (L * (m1 K (s t) - V * dgLoss κ (q t))) (Ici 0) t ∧
    HasDerivWithinAt p (V * (m2 (q t) + κ * q t ^ 2)) (Ici 0) t ∧
    HasDerivWithinAt f (m1 K (s t) + V * m2 (q t)) (Ici 0) t

/-- Defining equality for `IsLipolysisSolution`. -/
theorem isLipolysisSolution_def (K L V κ : ℝ) (s q p f : ℝ → ℝ) :
    IsLipolysisSolution K L V κ s q p f =
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-m1 K (s t) + V * κ * q t ^ 2) (Ici 0) t ∧
        HasDerivWithinAt q (L * (m1 K (s t) - V * dgLoss κ (q t))) (Ici 0) t ∧
        HasDerivWithinAt p (V * (m2 (q t) + κ * q t ^ 2)) (Ici 0) t ∧
        HasDerivWithinAt f (m1 K (s t) + V * m2 (q t)) (Ici 0) t := rfl

@[simp, grind =]
theorem isLipolysisSolution_iff {K L V κ : ℝ} {s q p f : ℝ → ℝ} :
    IsLipolysisSolution K L V κ s q p f ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-m1 K (s t) + V * κ * q t ^ 2) (Ici 0) t ∧
        HasDerivWithinAt q (L * (m1 K (s t) - V * dgLoss κ (q t))) (Ici 0) t ∧
        HasDerivWithinAt p (V * (m2 (q t) + κ * q t ^ 2)) (Ici 0) t ∧
        HasDerivWithinAt f (m1 K (s t) + V * m2 (q t)) (Ici 0) t := Iff.rfl

/-- Continuity of `s` on `[0, ∞)` for a nondimensional lipolysis solution. -/
theorem IsLipolysisSolution.continuousOn_s {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) : ContinuousOn s (Ici 0) :=
  fun t ht ↦ (h t ht).1.continuousWithinAt

/-- Continuity of `q` on `[0, ∞)` for a nondimensional lipolysis solution. -/
theorem IsLipolysisSolution.continuousOn_q {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) : ContinuousOn q (Ici 0) :=
  fun t ht ↦ (h t ht).2.1.continuousWithinAt

/-- Continuity of `p` on `[0, ∞)` for a nondimensional lipolysis solution. -/
theorem IsLipolysisSolution.continuousOn_p {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) : ContinuousOn p (Ici 0) :=
  fun t ht ↦ (h t ht).2.2.1.continuousWithinAt

/-- Continuity of `f` on `[0, ∞)` for a nondimensional lipolysis solution. -/
theorem IsLipolysisSolution.continuousOn_f {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) : ContinuousOn f (Ici 0) :=
  fun t ht ↦ (h t ht).2.2.2.continuousWithinAt

/-- Two-sided derivative of `s` at `0 < t` for a nondimensional lipolysis solution. -/
theorem IsLipolysisSolution.hasDerivAt_s {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (-m1 K (s t) + V * κ * q t ^ 2) t :=
  (h t ht.le).1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `q` at `0 < t` for a nondimensional lipolysis solution. -/
theorem IsLipolysisSolution.hasDerivAt_q {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt q (L * (m1 K (s t) - V * dgLoss κ (q t))) t :=
  (h t ht.le).2.1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `p` at `0 < t` for a nondimensional lipolysis solution. -/
theorem IsLipolysisSolution.hasDerivAt_p {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt p (V * (m2 (q t) + κ * q t ^ 2)) t :=
  (h t ht.le).2.2.1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `f` at `0 < t` for a nondimensional lipolysis solution. -/
theorem IsLipolysisSolution.hasDerivAt_f {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (m1 K (s t) + V * m2 (q t)) t :=
  (h t ht.le).2.2.2.hasDerivAt (Ici_mem_nhds ht)

/-- Solution predicate on `[0, ∞)` for the closed nondimensional `(s, q)` subsystem. -/
def IsSQSubsystemSolution (K L V κ : ℝ) (s q : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt s (-m1 K (s t) + V * κ * q t ^ 2) (Ici 0) t ∧
    HasDerivWithinAt q (L * (m1 K (s t) - V * dgLoss κ (q t))) (Ici 0) t

/-- Defining equality for `IsSQSubsystemSolution`. -/
theorem isSQSubsystemSolution_def (K L V κ : ℝ) (s q : ℝ → ℝ) :
    IsSQSubsystemSolution K L V κ s q =
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-m1 K (s t) + V * κ * q t ^ 2) (Ici 0) t ∧
        HasDerivWithinAt q (L * (m1 K (s t) - V * dgLoss κ (q t))) (Ici 0) t := rfl

@[simp, grind =]
theorem isSQSubsystemSolution_iff {K L V κ : ℝ} {s q : ℝ → ℝ} :
    IsSQSubsystemSolution K L V κ s q ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-m1 K (s t) + V * κ * q t ^ 2) (Ici 0) t ∧
        HasDerivWithinAt q (L * (m1 K (s t) - V * dgLoss κ (q t))) (Ici 0) t := Iff.rfl

/-- Continuity of `s` on `[0, ∞)` for an `(s, q)` subsystem solution. -/
theorem IsSQSubsystemSolution.continuousOn_s {K L V κ : ℝ} {s q : ℝ → ℝ}
    (h : IsSQSubsystemSolution K L V κ s q) : ContinuousOn s (Ici 0) :=
  fun t ht ↦ (h t ht).1.continuousWithinAt

/-- Continuity of `q` on `[0, ∞)` for an `(s, q)` subsystem solution. -/
theorem IsSQSubsystemSolution.continuousOn_q {K L V κ : ℝ} {s q : ℝ → ℝ}
    (h : IsSQSubsystemSolution K L V κ s q) : ContinuousOn q (Ici 0) :=
  fun t ht ↦ (h t ht).2.continuousWithinAt

/-- Two-sided derivative of `s` at `0 < t` for an `(s, q)` subsystem solution. -/
theorem IsSQSubsystemSolution.hasDerivAt_s {K L V κ : ℝ} {s q : ℝ → ℝ}
    (h : IsSQSubsystemSolution K L V κ s q) {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (-m1 K (s t) + V * κ * q t ^ 2) t :=
  (h t ht.le).1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `q` at `0 < t` for an `(s, q)` subsystem solution. -/
theorem IsSQSubsystemSolution.hasDerivAt_q {K L V κ : ℝ} {s q : ℝ → ℝ}
    (h : IsSQSubsystemSolution K L V κ s q) {t : ℝ} (ht : 0 < t) :
    HasDerivAt q (L * (m1 K (s t) - V * dgLoss κ (q t))) t :=
  (h t ht.le).2.hasDerivAt (Ici_mem_nhds ht)

/-- Projection of a full four-species nondimensional solution to the `(s, q)` subsystem. -/
theorem IsLipolysisSolution.toSQSubsystem {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (h : IsLipolysisSolution K L V κ s q p f) : IsSQSubsystemSolution K L V κ s q :=
  fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1⟩

private lemma hasDerivWithinAt_integral_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g t) (Ici 0) t := by
  let T : ℝ := t + 1
  have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc 0 T) := ⟨ht_mem⟩
  have hprim : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g t) (Icc 0 T) t :=
    integral_hasDerivWithinAt_right
      ((hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hg.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg.mono Icc_subset_Ici_self) t ht_mem)
  exact hprim.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (show t < T by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

/-- Downstream integration of any `(s, q)` subsystem solution (avoiding denominator singularities
`K + s = 0` and `1 + q = 0` on `[0, ∞)`) reconstructs a full four-species `IsLipolysisSolution`. -/
theorem IsSQSubsystemSolution.toLipolysisSolution {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs_denom : ∀ t ∈ Ici (0 : ℝ), K + s t ≠ 0)
    (hq_denom : ∀ t ∈ Ici (0 : ℝ), 1 + q t ≠ 0) :
    IsLipolysisSolution K L V κ s q
      (fun t ↦ ∫ τ in (0 : ℝ)..t, V * (m2 (q τ) + κ * q τ ^ 2))
      (fun t ↦ ∫ τ in (0 : ℝ)..t, (m1 K (s τ) + V * m2 (q τ))) := by
  have hm1_cont : ContinuousOn (fun τ ↦ m1 K (s τ)) (Ici 0) :=
    hsq.continuousOn_s.div (continuousOn_const.add hsq.continuousOn_s) hs_denom
  have hm2_cont : ContinuousOn (fun τ ↦ m2 (q τ)) (Ici 0) :=
    hsq.continuousOn_q.div (continuousOn_const.add hsq.continuousOn_q) hq_denom
  have hp_cont : ContinuousOn (fun τ ↦ V * (m2 (q τ) + κ * q τ ^ 2)) (Ici 0) :=
    continuousOn_const.mul (hm2_cont.add (continuousOn_const.mul (hsq.continuousOn_q.pow 2)))
  have hf_cont : ContinuousOn (fun τ ↦ m1 K (s τ) + V * m2 (q τ)) (Ici 0) :=
    hm1_cont.add (continuousOn_const.mul hm2_cont)
  exact fun t ht ↦ ⟨(hsq t ht).1, (hsq t ht).2,
    hasDerivWithinAt_integral_Ici hp_cont ht, hasDerivWithinAt_integral_Ici hf_cont ht⟩

private lemma mm_scale_id {V_c K_c x c : ℝ} (hc : c ≠ 0) :
    V_c * x / (K_c + x) = V_c * ((x / c) / (K_c / c + x / c)) := by
  have hden : K_c + x = c * (K_c / c + x / c) := by field_simp [hc]
  rw [hden, mul_div_assoc]
  congr 1
  rw [div_mul_eq_div_div_swap, div_right_comm]

/-- General `Q_ref > 0` rescaled `q` equation with `T_ref = s₀ / V₁`, `S_ref = s₀`, and
`K = K₁ / s₀`. -/
theorem hasDerivWithinAt_rescaled_q {V₁ K₁ V₂ K₂ σ s₀ Q_ref : ℝ} {s q p f : ℝ → ℝ}
    (hV₁ : 0 < V₁) (hs₀ : 0 < s₀) (hQ : 0 < Q_ref)
    (hdim : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f) {τ : ℝ} (hτ : τ ∈ Ici (0 : ℝ)) :
    let T_ref := s₀ / V₁
    let K := K₁ / s₀
    let sHat := fun u ↦ s (T_ref * u) / s₀
    let qHat := fun u ↦ q (T_ref * u) / Q_ref
    HasDerivWithinAt qHat
      ((s₀ / Q_ref) * (sHat τ / (K + sHat τ)) -
        (s₀ / Q_ref) * (V₂ / V₁) * (qHat τ / (K₂ / Q_ref + qHat τ)) -
        2 * (s₀ / Q_ref) * (σ * Q_ref ^ 2 / V₁) * qHat τ ^ 2) (Ici 0) τ := by
  intro T_ref K sHat qHat
  have hT_pos : 0 < T_ref := div_pos hs₀ hV₁
  have hlin : HasDerivWithinAt (fun u : ℝ ↦ T_ref * u) T_ref (Ici 0) τ := by
    simpa [mul_one] using (hasDerivWithinAt_id τ (Ici 0)).const_mul T_ref
  have hmaps : MapsTo (fun u : ℝ ↦ T_ref * u) (Ici 0) (Ici 0) :=
    fun u (hu : 0 ≤ u) ↦ mul_nonneg hT_pos.le hu
  have hq_comp := ((hdim (T_ref * τ) (hmaps hτ)).2.1.comp τ hlin hmaps).div_const Q_ref
  refine hq_comp.congr_deriv ?_
  have hs0_ne : s₀ ≠ 0 := hs₀.ne'
  have hV1_ne : V₁ ≠ 0 := hV₁.ne'
  have hQ_ne : Q_ref ≠ 0 := hQ.ne'
  have hm1_eq : dimM1 V₁ K₁ (s (T_ref * τ)) = V₁ * (sHat τ / (K + sHat τ)) :=
    mm_scale_id hs0_ne
  have hm2_eq : dimM2 V₂ K₂ (q (T_ref * τ)) = V₂ * (qHat τ / (K₂ / Q_ref + qHat τ)) :=
    mm_scale_id hQ_ne
  have htau_eq : dimTau σ (q (T_ref * τ)) = σ * Q_ref ^ 2 * qHat τ ^ 2 := by
    simp only [dimTau, qHat]; field_simp [hQ_ne]
  rw [hm1_eq, hm2_eq, htau_eq]
  simp only [T_ref]
  field_simp [hs0_ne, hV1_ne, hQ_ne]

/-- Exact bidirectional equivalence between dimensional solutions of the lipolysis ODE system and
nondimensional solutions under the canonical scaling `T_ref = s₀ / V₁`,
`S_ref = P_ref = F_ref = s₀`, `Q_ref = K₂`, `K = K₁ / s₀`, `L = s₀ / K₂`, `V = V₂ / V₁`, and
`κ = σ * K₂ ^ 2 / V₂`. -/
theorem isDimLipolysisSolution_iff_nondim {V₁ K₁ V₂ K₂ σ s₀ : ℝ} {s q p f : ℝ → ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hK₂ : 0 < K₂) (hs₀ : 0 < s₀) :
    IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f ↔
      IsLipolysisSolution (K₁ / s₀) (s₀ / K₂) (V₂ / V₁) (σ * K₂ ^ 2 / V₂)
        (fun τ ↦ s ((s₀ / V₁) * τ) / s₀)
        (fun τ ↦ q ((s₀ / V₁) * τ) / K₂)
        (fun τ ↦ p ((s₀ / V₁) * τ) / s₀)
        (fun τ ↦ f ((s₀ / V₁) * τ) / s₀) := by
  set T_ref := s₀ / V₁
  set K := K₁ / s₀
  set L := s₀ / K₂
  set V := V₂ / V₁
  set κ := σ * K₂ ^ 2 / V₂
  have hT_pos : 0 < T_ref := div_pos hs₀ hV₁
  have hs0_ne : s₀ ≠ 0 := hs₀.ne'
  have hV1_ne : V₁ ≠ 0 := hV₁.ne'
  have hV2_ne : V₂ ≠ 0 := hV₂.ne'
  have hK2_ne : K₂ ≠ 0 := hK₂.ne'
  have hT_ne : T_ref ≠ 0 := hT_pos.ne'
  have hm1_id : ∀ x : ℝ, dimM1 V₁ K₁ x = V₁ * m1 K (x / s₀) := fun _ ↦ mm_scale_id hs0_ne
  have hm2_id : ∀ y : ℝ, dimM2 V₂ K₂ y = V₂ * m2 (y / K₂) := fun y ↦ by
    simpa [dimM2, m2, div_self hK2_ne] using mm_scale_id (V_c := V₂) (K_c := K₂) (x := y) hK2_ne
  have htau_id : ∀ y : ℝ, dimTau σ y = V₂ * κ * (y / K₂) ^ 2 := fun y ↦ by
    simp only [dimTau, κ]; field_simp [hV2_ne, hK2_ne]
  constructor
  · intro hdim τ hτ
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ T_ref * u) T_ref (Ici 0) τ := by
      simpa [mul_one] using (hasDerivWithinAt_id τ (Ici 0)).const_mul T_ref
    have hmaps : MapsTo (fun u : ℝ ↦ T_ref * u) (Ici 0) (Ici 0) :=
      fun u (hu : 0 ≤ u) ↦ mul_nonneg hT_pos.le hu
    obtain ⟨hs, hq, hp, hf⟩ := hdim (T_ref * τ) (hmaps hτ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((hs.comp τ hlin hmaps).div_const s₀).congr_deriv ?_
      rw [hm1_id, htau_id]; simp only [T_ref, V]; field_simp [hs0_ne, hV1_ne]
    · refine ((hq.comp τ hlin hmaps).div_const K₂).congr_deriv ?_
      rw [hm1_id, hm2_id, htau_id]; simp only [T_ref, L, V, dgLoss]
      field_simp [hs0_ne, hV1_ne, hK2_ne]; ring
    · refine ((hp.comp τ hlin hmaps).div_const s₀).congr_deriv ?_
      rw [hm2_id, htau_id]; simp only [T_ref, V]; field_simp [hs0_ne, hV1_ne]
    · refine ((hf.comp τ hlin hmaps).div_const s₀).congr_deriv ?_
      rw [hm1_id, hm2_id]; simp only [T_ref, V]; field_simp [hs0_ne, hV1_ne]
  · intro hnondim t ht
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ u / T_ref) (1 / T_ref) (Ici 0) t := by
      simpa [one_div] using (hasDerivWithinAt_id t (Ici 0)).div_const T_ref
    have hmaps : MapsTo (fun u : ℝ ↦ u / T_ref) (Ici 0) (Ici 0) :=
      fun u (hu : 0 ≤ u) ↦ div_nonneg hu hT_pos.le
    obtain ⟨hs, hq, hp, hf⟩ := hnondim (t / T_ref) (hmaps ht)
    have hcancel : ∀ g : ℝ → ℝ, ∀ c : ℝ, c ≠ 0 →
        (fun y ↦ ((fun τ ↦ g (T_ref * τ) / c) ∘ fun u ↦ u / T_ref) y * c) = g := fun g c hc ↦ by
      ext u; simp only [Function.comp_apply]
      rw [mul_div_cancel₀ _ hT_ne, div_mul_cancel₀ _ hc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc := (hs.comp t hlin hmaps).mul_const s₀
      rw [hcancel s s₀ hs0_ne] at hc
      refine hc.congr_deriv ?_
      dsimp only
      rw [mul_div_cancel₀ t hT_ne, hm1_id, htau_id]
      simp only [T_ref, V]; field_simp [hs0_ne, hV1_ne]
    · have hc := (hq.comp t hlin hmaps).mul_const K₂
      rw [hcancel q K₂ hK2_ne] at hc
      refine hc.congr_deriv ?_
      dsimp only
      rw [mul_div_cancel₀ t hT_ne, hm1_id, hm2_id, htau_id]
      simp only [T_ref, L, V, dgLoss]; field_simp [hs0_ne, hV1_ne, hK2_ne]; ring
    · have hc := (hp.comp t hlin hmaps).mul_const s₀
      rw [hcancel p s₀ hs0_ne] at hc
      refine hc.congr_deriv ?_
      dsimp only
      rw [mul_div_cancel₀ t hT_ne, hm2_id, htau_id]
      simp only [T_ref, V]; field_simp [hs0_ne, hV1_ne]
    · have hc := (hf.comp t hlin hmaps).mul_const s₀
      rw [hcancel f s₀ hs0_ne] at hc
      refine hc.congr_deriv ?_
      dsimp only
      rw [mul_div_cancel₀ t hT_ne, hm1_id, hm2_id]
      simp only [T_ref, V]; field_simp [hs0_ne, hV1_ne]

/-- Nondimensional conservation of total fatty acid moieties:
`3 * s(t) + 2 * q(t) / L + p(t) + f(t) = 3 + 2 * q(0) / L` for `0 < L`, `s(0) = 1`, `p(0) = 0`,
`f(0) = 0`, and `t ≥ 0`. -/
theorem nondim_fattyAcid_conservation {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hL : 0 < L) (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hp0 : p 0 = 0) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    3 * s t + 2 * q t / L + p t + f t = 3 + 2 * q 0 / L := by
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero
    (g := fun τ ↦ 3 * s τ + 2 * q τ / L + p τ + f τ) (fun τ hτ ↦ by
      obtain ⟨hs, hq, hp, hf⟩ := hsol τ hτ
      refine ((((hs.const_mul 3).add ((hq.const_mul 2).div_const L)).add hp).add hf).congr_deriv ?_
      simp only [dgLoss]
      field_simp [hL.ne']
      ring) ht
  simpa [hs0, hp0, hf0] using hconst

/-- Nondimensional conservation of total glycerol moieties:
`s(t) + q(t) / L + p(t) = 1 + q(0) / L` for `0 < L`, `s(0) = 1`, `p(0) = 0`, and `t ≥ 0`. -/
theorem nondim_glycerol_conservation {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hL : 0 < L) (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hp0 : p 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    s t + q t / L + p t = 1 + q 0 / L := by
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero
    (g := fun τ ↦ s τ + q τ / L + p τ) (fun τ hτ ↦ by
      obtain ⟨hs, hq, hp, _⟩ := hsol τ hτ
      refine ((hs.add (hq.div_const L)).add hp).congr_deriv ?_
      simp only [dgLoss]
      field_simp [hL.ne']
      ring) ht
  simpa [hs0, hp0] using hconst

/-- Reduced fatty acid minus glycerol conservation law:
`2 * s(t) + q(t) / L + f(t) = 2 + q(0) / L` for `0 < L`, `s(0) = 1`, `p(0) = 0`, `f(0) = 0`, and
`t ≥ 0`. -/
theorem nondim_reduced_fattyAcid_conservation {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hL : 0 < L) (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hp0 : p 0 = 0) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    2 * s t + q t / L + f t = 2 + q 0 / L := by
  have hfa := nondim_fattyAcid_conservation hL hsol hs0 hp0 hf0 ht
  have hgl := nondim_glycerol_conservation hL hsol hs0 hp0 ht
  have h2t : 2 * q t / L = 2 * (q t / L) := mul_div_assoc 2 (q t) L
  have h20 : 2 * q 0 / L = 2 * (q 0 / L) := mul_div_assoc 2 (q 0) L
  linarith

/-! ## 3. Quasi-Steady-State Algebraic Root `qssaRoot` -/

/-- When `κ = 0` and `1 ≤ m1 K s / V` (with `0 < V`), the algebraic QSSA equation
`V * dgLoss 0 q = m1 K s` admits no solution `q ≥ 0` because `m2(q) < 1` on `[0, ∞)`. -/
theorem not_exists_dgLoss_eq_of_kappa_eq_zero {K V s : ℝ}
    (hV : 0 < V) (hs_ge : 1 ≤ m1 K s / V) :
    ¬ ∃ q : ℝ, 0 ≤ q ∧ V * dgLoss 0 q = m1 K s := by
  rintro ⟨q, hq, heq⟩
  have hm2 : m2 q < 1 := m2_lt_one hq
  have hdg : dgLoss 0 q = m2 q := by simp [dgLoss]
  rw [hdg] at heq
  have hlt : m1 K s / V < 1 := by rw [← heq, mul_div_cancel_left₀ _ hV.ne']; exact hm2
  linarith

/-- Necessary and sufficient condition for the existence (and uniqueness) of a nonnegative QSSA
root solving `V * dgLoss κ q = m1 K s` for `0 < K`, `0 < V`, `0 ≤ κ`, and `0 ≤ s`: a root exists
if and only if `0 < κ ∨ m1 K s < V`, and whenever it exists it is unique on `[0, ∞)`. -/
theorem existsUnique_dgLoss_eq {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    (∃! q : ℝ, 0 ≤ q ∧ V * dgLoss κ q = m1 K s) ↔ (0 < κ ∨ m1 K s < V) := by
  constructor
  · rintro ⟨q, ⟨hq, heq⟩, _⟩
    rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · right
      have hdg : dgLoss 0 q < 1 := by simpa [dgLoss] using m2_lt_one hq
      nlinarith [heq, hV]
    · exact Or.inl hκ_pos
  · intro hcond
    have hm1_nn : 0 ≤ m1 K s := m1_nonneg hK hs
    obtain ⟨B, hB_nn, hB_ge⟩ : ∃ B : ℝ, 0 ≤ B ∧ m1 K s ≤ V * dgLoss κ B := by
      rcases hcond with hκ_pos | hltV
      · refine ⟨Real.sqrt (m1 K s / (2 * V * κ)), Real.sqrt_nonneg _, ?_⟩
        have hsq : (Real.sqrt (m1 K s / (2 * V * κ))) ^ 2 = m1 K s / (2 * V * κ) :=
          Real.sq_sqrt (div_nonneg hm1_nn (by positivity))
        have hm2_nn : 0 ≤ m2 (Real.sqrt (m1 K s / (2 * V * κ))) :=
          m2_nonneg (Real.sqrt_nonneg _)
        calc m1 K s = V * (2 * κ * (m1 K s / (2 * V * κ))) := by
              field_simp [hV.ne', hκ_pos.ne']
          _ = V * (2 * κ * (Real.sqrt (m1 K s / (2 * V * κ))) ^ 2) := by rw [hsq]
          _ ≤ V * dgLoss κ (Real.sqrt (m1 K s / (2 * V * κ))) := by
              simp only [dgLoss]; nlinarith [hV]
      · have hr_lt : m1 K s / V < 1 := (div_lt_one hV).mpr hltV
        have hr_nn : 0 ≤ m1 K s / V := div_nonneg hm1_nn hV.le
        let B := (m1 K s / V) / (1 - m1 K s / V)
        have hB0 : 0 ≤ B := div_nonneg hr_nn (by linarith)
        have hm2B : m2 B = m1 K s / V := by
          simp only [m2, B]
          have h1 : 1 - m1 K s / V ≠ 0 := by linarith
          field_simp [h1]
          ring
        refine ⟨B, hB0, ?_⟩
        simp only [dgLoss, hm2B]
        have hsq_nn : 0 ≤ 2 * κ * B ^ 2 := by positivity
        have hVm : V * (m1 K s / V) = m1 K s := mul_div_cancel₀ _ hV.ne'
        nlinarith [hV]
    have hcont : ContinuousOn (fun q ↦ V * dgLoss κ q) (Icc 0 B) := by
      refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
      · exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
          fun q hq ↦ by linarith [hq.1]
      · exact continuousOn_const.mul (continuousOn_id.pow 2)
    have hmem : m1 K s ∈ Icc (V * dgLoss κ 0) (V * dgLoss κ B) := by
      simpa using ⟨hm1_nn, hB_ge⟩
    obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc hB_nn hcont hmem
    refine ⟨q, ⟨hq_mem.1, hq_eq⟩, fun q' ⟨hq'_nn, hq'_eq⟩ ↦ ?_⟩
    have hd_eq : dgLoss κ q' = dgLoss κ q :=
      mul_left_cancel₀ hV.ne' (hq'_eq.trans hq_eq.symm)
    exact (strictMonoOn_dgLoss hκ).injOn hq'_nn hq_mem.1 hd_eq

/-- Algebraic quasi-steady-state concentration `q̃(s)` on `[0, ∞)`, returning the unique `q ≥ 0`
solving `V * dgLoss κ q = m1 K s` when `0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ s ∧ (0 < κ ∨ m1 K s < V)`,
and `0` otherwise. -/
noncomputable def qssaRoot (K V κ s : ℝ) : ℝ :=
  if h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ s ∧ (0 < κ ∨ m1 K s < V) then
    ((existsUnique_dgLoss_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1).mpr h.2.2.2.2).exists.choose
  else 0

/-- Defining equality for `qssaRoot`. -/
theorem qssaRoot_def (K V κ s : ℝ) :
    qssaRoot K V κ s =
      if h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ s ∧ (0 < κ ∨ m1 K s < V) then
        ((existsUnique_dgLoss_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1).mpr h.2.2.2.2).exists.choose
      else 0 := rfl

/-- Nonnegativity of `qssaRoot K V κ s` for all parameters `(K, V, κ, s)`. -/
theorem qssaRoot_nonneg (K V κ s : ℝ) : 0 ≤ qssaRoot K V κ s := by
  rw [qssaRoot_def]
  split_ifs with h
  · exact (((existsUnique_dgLoss_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1).mpr
      h.2.2.2.2).exists.choose_spec).1
  · exact le_rfl

/-- Defining algebraic identity `V * dgLoss κ (qssaRoot K V κ s) = m1 K s`. -/
theorem qssaRoot_spec {K V κ s : ℝ} (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hcond : 0 < κ ∨ m1 K s < V) :
    V * dgLoss κ (qssaRoot K V κ s) = m1 K s := by
  have h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ s ∧ (0 < κ ∨ m1 K s < V) := ⟨hK, hV, hκ, hs, hcond⟩
  rw [qssaRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (((existsUnique_dgLoss_eq hK hV hκ hs).mpr hcond).exists.choose_spec).2

/-- Uniqueness characterization: any `q ≥ 0` solving `V * dgLoss κ q = m1 K s` equals
`qssaRoot K V κ s`. -/
theorem eq_qssaRoot_of_dgLoss_eq {K V κ s q : ℝ} (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (heq : V * dgLoss κ q = m1 K s) :
    q = qssaRoot K V κ s := by
  have hcond : 0 < κ ∨ m1 K s < V := by
    rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · right
      have hdg : dgLoss 0 q < 1 := by simpa [dgLoss] using m2_lt_one hq
      nlinarith [heq, hV]
    · exact Or.inl hκ_pos
  have hspec := qssaRoot_spec hK hV hκ hs hcond
  have hd_eq : dgLoss κ q = dgLoss κ (qssaRoot K V κ s) :=
    mul_left_cancel₀ hV.ne' (heq.trans hspec.symm)
  exact (strictMonoOn_dgLoss hκ).injOn hq (qssaRoot_nonneg K V κ s) hd_eq

@[simp, grind =]
theorem qssaRoot_zero (K V κ : ℝ) : qssaRoot K V κ 0 = 0 := by
  by_cases h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ (0 : ℝ) ∧ (0 < κ ∨ m1 K 0 < V)
  · symm
    exact eq_qssaRoot_of_dgLoss_eq h.1 h.2.1 h.2.2.1 le_rfl le_rfl (by simp)
  · rw [qssaRoot_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Strict positivity of `qssaRoot K V κ s` for `0 < s` in the admissible regime. -/
theorem qssaRoot_pos {K V κ s : ℝ} (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hcond : 0 < κ ∨ m1 K s < V) :
    0 < qssaRoot K V κ s := by
  rcases eq_or_lt_of_le (qssaRoot_nonneg K V κ s) with h0 | hpos
  · exfalso
    have hspec := qssaRoot_spec hK hV hκ hs.le hcond
    rw [← h0, dgLoss_zero, mul_zero] at hspec
    linarith [m1_pos hK hs]
  · exact hpos

/-- Strict monotonicity of `qssaRoot K V κ` on `{s | 0 ≤ s ∧ (0 < κ ∨ m1 K s < V)}`. -/
theorem strictMonoOn_qssaRoot {K V κ : ℝ} (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) :
    StrictMonoOn (qssaRoot K V κ) {s : ℝ | 0 ≤ s ∧ (0 < κ ∨ m1 K s < V)} := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hspec₁ := qssaRoot_spec hK hV hκ hs₁.1 hs₁.2
  have hspec₂ := qssaRoot_spec hK hV hκ hs₂.1 hs₂.2
  have hm1_lt : m1 K s₁ < m1 K s₂ := strictMonoOn_m1_Ici hK hs₁.1 hs₂.1 hlt
  have hd_lt : dgLoss κ (qssaRoot K V κ s₁) < dgLoss κ (qssaRoot K V κ s₂) := by
    nlinarith [hV]
  by_contra hnot
  have hge : qssaRoot K V κ s₂ ≤ qssaRoot K V κ s₁ := not_lt.mp hnot
  have hd_ge : dgLoss κ (qssaRoot K V κ s₂) ≤ dgLoss κ (qssaRoot K V κ s₁) :=
    (strictMonoOn_dgLoss hκ).monotoneOn (qssaRoot_nonneg _ _ _ _) (qssaRoot_nonneg _ _ _ _) hge
  linarith

private lemma eventually_qssaExt_domain {K V κ s₀ : ℝ}
    (hK : 0 < K) (hs₀ : 0 ≤ s₀) (hcond₀ : 0 < κ ∨ m1 K s₀ < V) :
    ∀ᶠ s in 𝓝 s₀, -K < s ∧ (0 < κ ∨ m1 K (max s 0) < V) := by
  have h1 : ∀ᶠ s in 𝓝 s₀, -K < s := Ioi_mem_nhds (by linarith)
  have h2 : ∀ᶠ s in 𝓝 s₀, 0 < κ ∨ m1 K (max s 0) < V := by
    rcases hcond₀ with hκ_pos | hltV
    · exact Eventually.of_forall fun _ ↦ Or.inl hκ_pos
    · have hmax_at : ContinuousAt (fun s : ℝ ↦ max s 0) s₀ :=
        (continuous_id.max continuous_const).continuousAt
      have hm_cont : ContinuousAt (fun s ↦ m1 K (max s 0)) s₀ :=
        hmax_at.div (continuousAt_const.add hmax_at) (by linarith [le_max_right s₀ 0])
      exact (hm_cont.eventually (gt_mem_nhds (by simpa [max_eq_left hs₀] using hltV))).mono
        fun _ hs ↦ Or.inr hs
  exact h1.and h2

private lemma qssaExt_continuousAt {K V κ s₀ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs₀ : 0 ≤ s₀) (hcond₀ : 0 < κ ∨ m1 K s₀ < V) :
    let g : ℝ → ℝ := fun s ↦ if 0 ≤ s then qssaRoot K V κ s else m1 K s / V
    ContinuousAt g s₀ := by
  intro g
  let F : ℝ → ℝ := fun q ↦ if 0 ≤ q then V * dgLoss κ q else V * q
  have hF_strict : StrictMono F := by
    intro q₁ q₂ hlt
    simp only [F]
    split_ifs with h1 h2 h2
    · exact mul_lt_mul_of_pos_left (strictMonoOn_dgLoss hκ h1 h2 hlt) hV
    · exfalso; linarith
    · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hV (not_le.mp h1))
        (mul_nonneg hV.le (dgLoss_nonneg hκ h2))
    · exact mul_lt_mul_of_pos_left hlt hV
  have hF_g : ∀ s, (-K < s ∧ (0 < κ ∨ m1 K (max s 0) < V)) → F (g s) = m1 K s := by
    intro s ⟨hsK, hcs⟩
    by_cases hs : 0 ≤ s
    · have hgs : g s = qssaRoot K V κ s := ite_eq_left_iff.mpr fun h ↦ absurd hs h
      have hcond_s : 0 < κ ∨ m1 K s < V := by simpa [max_eq_left hs] using hcs
      change (if 0 ≤ g s then V * dgLoss κ (g s) else V * g s) = m1 K s
      rw [hgs, ite_eq_left_iff.mpr fun h ↦ absurd (qssaRoot_nonneg K V κ s) h]
      exact qssaRoot_spec hK hV hκ hs hcond_s
    · push Not at hs
      have hgs : g s = m1 K s / V := ite_eq_right_iff.mpr fun h ↦ absurd h hs.not_ge
      have hm1_neg : m1 K s < 0 := div_neg_of_neg_of_pos hs (by linarith)
      have hg_neg : g s < 0 := by rw [hgs]; exact div_neg_of_neg_of_pos hm1_neg hV
      change (if 0 ≤ g s then V * dgLoss κ (g s) else V * g s) = m1 K s
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg_neg.not_ge, hgs]
      exact mul_div_cancel₀ _ hV.ne'
  have hs₀_negK : -K < s₀ := by linarith
  have hcond₀_max : 0 < κ ∨ m1 K (max s₀ 0) < V := by simpa [max_eq_left hs₀] using hcond₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let q₀ := g s₀
  have hlt_l : F (q₀ - ε) < m1 K s₀ := by
    rw [← hF_g s₀ ⟨hs₀_negK, hcond₀_max⟩]; exact hF_strict (by linarith)
  have hlt_r : m1 K s₀ < F (q₀ + ε) := by
    rw [← hF_g s₀ ⟨hs₀_negK, hcond₀_max⟩]; exact hF_strict (by linarith)
  have hm1_cont : ContinuousAt (m1 K) s₀ := (hasDerivAt_m1 (by linarith)).continuousAt
  have hev_m1 : ∀ᶠ s in 𝓝 s₀, F (q₀ - ε) < m1 K s ∧ m1 K s < F (q₀ + ε) :=
    hm1_cont.eventually (Ioo_mem_nhds hlt_l hlt_r)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_qssaExt_domain hK hs₀ hcond₀).and hev_m1)
  refine ⟨δ, hδ, fun {s} hs_dist ↦ ?_⟩
  obtain ⟨hsU, hl, hr⟩ := hδ_spec hs_dist
  rw [← hF_g s hsU] at hl hr
  have h1 : q₀ - ε < g s := by
    by_contra hle; exact not_le_of_gt hl (hF_strict.monotone (not_lt.mp hle))
  have h2 : g s < q₀ + ε := by
    by_contra hge; exact not_le_of_gt hr (hF_strict.monotone (not_lt.mp hge))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `qssaRoot K V κ` on `{s | 0 ≤ s ∧ (0 < κ ∨ m1 K s < V)}`. -/
theorem continuousOn_qssaRoot {K V κ : ℝ} (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) :
    ContinuousOn (qssaRoot K V κ) {s : ℝ | 0 ≤ s ∧ (0 < κ ∨ m1 K s < V)} := by
  intro s₀ ⟨hs₀, hcond₀⟩
  have hg_cont := qssaExt_continuousAt hK hV hκ hs₀ hcond₀
  refine hg_cont.continuousWithinAt.congr
    (fun s hs ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h).symm)
    (ite_eq_left_iff.mpr fun h ↦ absurd hs₀ h).symm

/-- Right-hand derivative of `qssaRoot K V κ` within `[0, ∞)` at any `s ≥ 0` in the admissible
regime (valid including at the boundary `s = 0`):
`(qssaRoot K V κ)'(s) = (K / (K + s) ^ 2) / (V * (1 / (1 + q̃(s)) ^ 2 + 4 * κ * q̃(s)))`. -/
theorem hasDerivWithinAt_qssaRoot {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hcond : 0 < κ ∨ m1 K s < V) :
    HasDerivWithinAt (qssaRoot K V κ)
      ((K / (K + s) ^ 2) /
        (V * (1 / (1 + qssaRoot K V κ s) ^ 2 + 4 * κ * qssaRoot K V κ s))) (Ici 0) s := by
  let F : ℝ → ℝ := fun q ↦ if 0 ≤ q then V * dgLoss κ q else V * q
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then qssaRoot K V κ x else m1 K x / V
  have hgs : g s = qssaRoot K V κ s := ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hq_nn : 0 ≤ qssaRoot K V κ s := qssaRoot_nonneg K V κ s
  have hF_deriv : HasDerivAt F
      (V * (1 / (1 + qssaRoot K V κ s) ^ 2 + 4 * κ * qssaRoot K V κ s)) (g s) := by
    rw [hgs]
    rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · rw [← hq0]
      have hd_right : HasDerivWithinAt (fun q ↦ V * dgLoss κ q)
          (V * (1 / (1 + 0) ^ 2 + 4 * κ * 0)) (Ici 0) 0 :=
        ((hasDerivAt_dgLoss κ (by norm_num : (1 : ℝ) + 0 ≠ 0)).const_mul V).hasDerivWithinAt
      have hd_left : HasDerivWithinAt (fun q ↦ V * q)
          (V * (1 / (1 + 0) ^ 2 + 4 * κ * 0)) (Iic 0) 0 := by
        have h1 : V * (1 / (1 + (0 : ℝ)) ^ 2 + 4 * κ * 0) = V := by ring
        rw [h1]
        simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul V |>.hasDerivWithinAt
      have hF_right : HasDerivWithinAt F (V * (1 / (1 + 0) ^ 2 + 4 * κ * 0)) (Ici 0) 0 :=
        hd_right.congr (fun q (hq : 0 ≤ q) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hq h) (by simp [F])
      have hF_left : HasDerivWithinAt F (V * (1 / (1 + 0) ^ 2 + 4 * κ * 0)) (Iic 0) 0 :=
        hd_left.congr (fun q (hq : q ≤ 0) ↦ by
          rcases eq_or_lt_of_le hq with rfl | hneg
          · simp [F]
          · exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_ge) (by simp [F])
      have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ := by
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ (le_total 0 x).imp id id⟩
      have hF_univ := hF_right.union hF_left
      rwa [hunion, hasDerivWithinAt_univ] at hF_univ
    · have hev : F =ᶠ[𝓝 (qssaRoot K V κ s)] fun q ↦ V * dgLoss κ q := by
        filter_upwards [Ioi_mem_nhds hq_pos] with q hq
        exact ite_eq_left_iff.mpr fun h ↦ absurd hq.le h
      exact ((hasDerivAt_dgLoss κ (by linarith)).const_mul V).congr_of_eventuallyEq hev
  have hF_ne : V * (1 / (1 + qssaRoot K V κ s) ^ 2 + 4 * κ * qssaRoot K V κ s) ≠ 0 := by
    have hpos1 : 0 < 1 / (1 + qssaRoot K V κ s) ^ 2 := by positivity
    have hnn2 : 0 ≤ 4 * κ * qssaRoot K V κ s := by positivity
    exact (mul_pos hV (by linarith)).ne'
  have hcomp : F ∘ g =ᶠ[𝓝 s] m1 K := by
    filter_upwards [eventually_qssaExt_domain hK hs hcond] with x ⟨hxK, hcx⟩
    simp only [Function.comp_apply]
    by_cases hx : 0 ≤ x
    · have hgx : g x = qssaRoot K V κ x := ite_eq_left_iff.mpr fun h ↦ absurd hx h
      have hcond_x : 0 < κ ∨ m1 K x < V := by simpa [max_eq_left hx] using hcx
      change (if 0 ≤ g x then V * dgLoss κ (g x) else V * g x) = m1 K x
      rw [hgx, ite_eq_left_iff.mpr fun h ↦ absurd (qssaRoot_nonneg K V κ x) h]
      exact qssaRoot_spec hK hV hκ hx hcond_x
    · push Not at hx
      have hgx : g x = m1 K x / V := ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge
      have hm1_neg : m1 K x < 0 := div_neg_of_neg_of_pos hx (by linarith)
      have hg_neg : g x < 0 := by rw [hgx]; exact div_neg_of_neg_of_pos hm1_neg hV
      change (if 0 ≤ g x then V * dgLoss κ (g x) else V * g x) = m1 K x
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg_neg.not_ge, hgx]
      exact mul_div_cancel₀ _ hV.ne'
  have hg_deriv : HasDerivAt g
      ((K / (K + s) ^ 2) /
        (V * (1 / (1 + qssaRoot K V κ s) ^ 2 + 4 * κ * qssaRoot K V κ s))) s :=
    HasDerivAt.of_comp_left (qssaExt_continuousAt hK hV hκ hs hcond)
      hF_deriv (hasDerivAt_m1 (by linarith)) hF_ne hcomp
  exact hg_deriv.hasDerivWithinAt.congr
    (fun x (hx : 0 ≤ x) ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm) hgs.symm

/-- Exact two-sided derivative of `qssaRoot K V κ` at any interior substrate concentration `0 < s`
in the admissible regime (`0 < κ ∨ m1 K s < V`):
`(qssaRoot K V κ)'(s) = (K / (K + s) ^ 2) / (V * (1 / (1 + q̃(s)) ^ 2 + 4 * κ * q̃(s)))`. -/
theorem hasDerivAt_qssaRoot {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 < s) (hcond : 0 < κ ∨ m1 K s < V) :
    HasDerivAt (qssaRoot K V κ)
      ((K / (K + s) ^ 2) /
        (V * (1 / (1 + qssaRoot K V κ s) ^ 2 + 4 * κ * qssaRoot K V κ s))) s :=
  (hasDerivWithinAt_qssaRoot hK hV hκ hs.le hcond).hasDerivAt (Ici_mem_nhds hs)

end Papers.arxiv_2209_06667
end
