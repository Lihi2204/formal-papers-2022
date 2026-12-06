module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Molinarolo, "Existence of
   solutions for a singularly perturbed nonlinear non-autonomous transmission problem",
   arXiv:2211.12533, https://arxiv.org/abs/2211.12533. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12533.ExteriorTransmission

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 6 (Part II): Limiting System, Theorem 6.2, Sharp Repair, and Counterexample

This module formalizes the limiting integral system `\eqref{limsys}`, the linearized exterior
transmission problem `\eqref{LP}`, and Theorem 6.2 (`\label{limsysthm}`) of Riccardo Molinarolo,
*Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
(`arXiv:2211.12533v1`), including a sharp spatial-regularity repair and a standard-Lean-axioms
counterexample for the unamended existence assertion.

## Main declarations

* `Papers.arxiv_2211_12533.IsLimitingSystemSol`,
  `Papers.arxiv_2211_12533.IsLimitingTransmissionSol`:
  limiting integral system (`limsys`) and linear exterior transmission problem (`LP`).
* `Papers.arxiv_2211_12533.isLimitingSystemSol_iff`,
  `Papers.arxiv_2211_12533.limitingTransmissionSol_unique`,
  `Papers.arxiv_2211_12533.limitingSystemSol_unique`:
  equivalence and uniqueness parts of Theorem 6.2 under `zetaicond` and `F1` alone.
* `Papers.arxiv_2211_12533.existsUnique_limitingTransmissionSol`,
  `Papers.arxiv_2211_12533.existsUnique_limitingSystemSol`:
  sharp repaired existence-and-uniqueness part of Theorem 6.2 under spatial Hölder regularity of
  `∂_ε F(0, ·, ζ^i) ∈ C^{1,α}(∂Ω^i)` and `G(0, ·, ζ^i) ∈ C^{0,α}(∂Ω^i)`.
* `Papers.arxiv_2211_12533.exists_limitingTransmission_unsolvable_without_spatial_regularity`,
  `Papers.arxiv_2211_12533.exists_limitingSystem_unsolvable_without_spatial_regularity`:
  `3`-dimensional concentric-ball counterexamples showing that the existence assertion of
  Theorem 6.2 requires spatial boundary regularity beyond `zetaicond` and `F1` (the PDE
  counterexample follows directly from boundary continuity under standard Lean axioms).

## Source correspondence

* `main.tex` (`arXiv:2211.12533v1`, lines 555–566, 617–655):
  Equations `limsys`, `limsysthm.eq1`, `LP`, and Theorem 6.2 (`limsysthm`).
  See `README.md#formalization-notes` for details on the spatial boundary regularity hypothesis
  in Theorem 6.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12533

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section Theorem6_2

/-- Limiting integral system `\eqref{limsys}` (`main.tex:558–566`) obtained at `ε = 0`. -/
def IsLimitingSystemSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fo : BoundaryC1Holder α Ωo) (ζi : ℝ)
    (q : DensityQuadruple α Ωo Ωi) : Prop :=
  (∀ x : frontier Ωo,
    (2 : ℝ)⁻¹ * q.1 x + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1 x = 0) ∧
  (∀ t : frontier Ωi,
    (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 +
      (-(2 : ℝ)⁻¹ * q.2.1 t +
        doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder t) +
      q.2.2.1 * laplaceFundamentalSolution n t.1 +
      doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
        ⟨0, subset_closure hdom.h0_mem_Ωo⟩ =
      partialEps F 0 t.1 ζi +
        partialZeta F 0 t.1 ζi *
          ((2 : ℝ)⁻¹ * q.2.2.2 t +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t)) ∧
  (∀ t : frontier Ωi,
    let ν := TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1
    (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ ν +
      doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        q.2.1.toBoundaryC1Holder t +
      q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν -
      HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2) t =
      G 0 t.1 ζi)

theorem zero_mem_Ioo_criticalRadius {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    (0 : ℝ) ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) :=
  Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr (criticalRadius_pos hdom), criticalRadius_pos hdom⟩

theorem isIntegralSystemSol_zero_iff_isLimitingSystemSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fo : BoundaryC1Holder α Ωo) (ζi : ℝ)
    (q : DensityQuadruple α Ωo Ωi) :
    IsIntegralSystemSol hdom F G fo ζi 0 (zero_mem_Ioo_criticalRadius hdom) q ↔
      IsLimitingSystemSol hdom F G fo ζi q := by
  rw [isIntegralSystemSol_iff, IsLimitingSystemSol]
  have hp1 : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (by have := hdom.hn; omega)
  have hp2 : (0 : ℝ) ^ (n - 2) = 0 := zero_pow (by have := hdom.hn; omega)
  refine and_congr (forall_congr' fun x ↦ ?_) (and_congr (forall_congr' fun t ↦ ?_)
    (forall_congr' fun t ↦ ?_))
  · simp [hp1, hp2]
  · have hsub : (⟨(0 : ℝ) • t.1, subset_closure (smul_mem_open_of_mem_Ioo
        (zero_mem_Ioo_criticalRadius hdom)
        (frontier_subset_closure t.2))⟩ : closure Ωo) = ⟨0, subset_closure hdom.h0_mem_Ωo⟩ :=
      Subtype.ext (zero_smul ℝ t.1)
    rw [hsub]
    simp
  · have hsub : (⟨(0 : ℝ) • t.1, subset_closure (smul_mem_open_of_mem_Ioo
        (zero_mem_Ioo_criticalRadius hdom)
        (frontier_subset_closure t.2))⟩ : closure Ωo) = ⟨0, subset_closure hdom.h0_mem_Ωo⟩ :=
      Subtype.ext (zero_smul ℝ t.1)
    dsimp only
    rw [hsub]
    simp

/-- Linearized limiting exterior transmission problem `LP` (`main.tex:633–640`), stated directly on
the canonical exterior and closure Hölder carriers. -/
def IsLimitingTransmissionSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fo : BoundaryC1Holder α Ωo) (ζi : ℝ)
    (vMinus : ExteriorC1Holder α Ωi) (vPlus : ClosureC1Holder α Ωi ℝ) : Prop :=
  HarmonicOnNhd vMinus (closure Ωi)ᶜ ∧
  HarmonicOnNhd vPlus.extZero Ωi ∧
  (∀ t : frontier Ωi,
    vMinus t.1 =
      partialZeta F 0 t.1 ζi * vPlus ⟨t.1, frontier_subset_closure t.2⟩ +
        partialEps F 0 t.1 ζi -
        (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1) ∧
  (∀ t : frontier Ωi,
    let ν := TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1
    vMinus.normalDeriv hdom.hΩi t -
      vPlus.gradHolder ⟨t.1, frontier_subset_closure t.2⟩ ν =
      G 0 t.1 ζi -
        (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ ν) ∧
  Tendsto vMinus (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)

theorem isLimitingTransmissionSol_iff {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fo : BoundaryC1Holder α Ωo) (ζi : ℝ)
    (vMinus : ExteriorC1Holder α Ωi) (vPlus : ClosureC1Holder α Ωi ℝ) :
    IsLimitingTransmissionSol hdom F G fo ζi vMinus vPlus ↔
      HarmonicOnNhd vMinus (closure Ωi)ᶜ ∧
      HarmonicOnNhd vPlus.extZero Ωi ∧
      (∀ t : frontier Ωi,
        vMinus t.1 =
          partialZeta F 0 t.1 ζi * vPlus ⟨t.1, frontier_subset_closure t.2⟩ +
            partialEps F 0 t.1 ζi -
            (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1) ∧
      (∀ t : frontier Ωi,
        let ν := TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1
        vMinus.normalDeriv hdom.hΩi t -
          vPlus.gradHolder ⟨t.1, frontier_subset_closure t.2⟩ ν =
          G 0 t.1 ζi -
            (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ ν) ∧
      Tendsto vMinus (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  rw [IsLimitingTransmissionSol]

/-- **Theorem 6.2 (Equivalence)** (`\label{limsysthm}`, `main.tex:619–641`):
Under `\eqref{zetaicond}` and `\eqref{F1}`, `(φ^o_0, φ^i_0, ζ_0, ψ^i_0)` solves `\eqref{limsys}`
if and only if `φ^o_0 = 0` and `(w^-_{Ωi}[φ^i_0] + ζ_0 S_n, w^+_{Ωi}[ψ^i_0])` solves `\eqref{LP}`.
-/
theorem isLimitingSystemSol_iff {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (_hζ : HasZeroOrderMatch hdom fo F ζi)
    (_hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (q : DensityQuadruple α Ωo Ωi) :
    IsLimitingSystemSol hdom F G fo ζi q ↔
      q.1 = 0 ∧
      IsLimitingTransmissionSol hdom F G fo ζi
        (doubleLayerExterior hdom q.2.1.toBoundaryC1Holder +
          q.2.2.1 • fundamentalSolutionExterior hdom)
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2).toClosureC1Holder := by
  let vMinus : ExteriorC1Holder α Ωi :=
    doubleLayerExterior hdom q.2.1.toBoundaryC1Holder +
      q.2.2.1 • fundamentalSolutionExterior hdom
  let vPlusH := doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2
  have hvM_harm : HarmonicOnNhd vMinus (closure Ωi)ᶜ := fun x hx ↦ by
    have hev : (vMinus : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] fun y ↦
        doubleLayerPotential hdom.hn_pos Ωi
          (extFrontierFun Ωi fun z ↦ q.2.1.toBoundaryC1Holder z) y +
        q.2.2.1 * laplaceFundamentalSolution n y := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
        doubleLayerExterior_apply_compl_closure hdom _ hy,
        fundamentalSolutionExterior_apply_compl hdom (fun ho ↦ hy (subset_closure ho))]
    exact (harmonicAt_congr_nhds hev.symm).mp
      ((doubleLayer_harmonicOnNhd hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder x
        (fun hf ↦ hx (frontier_subset_closure hf))).add
        ((harmonicAt_laplaceFundamentalSolution n
          (by rintro rfl; exact hx (subset_closure hdom.h0_mem_Ωi))).const_smul))
  have hvP_harm : HarmonicOnNhd vPlusH.toClosureC1Holder.extZero Ωi := by
    have h := vPlusH.harmonicOnNhd_extZero
    rwa [hdom.hΩi.isOpen.interior_eq] at h
  have hvM_lim : Tendsto vMinus (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    obtain ⟨R₀, hR₀⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have h1 := (doubleLayer_isHarmonicAtInfinity hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      q.2.1.toBoundaryC1Holder).tendsto_zero hdom.hn
    have h2 : Tendsto (fun x ↦ q.2.2.1 * laplaceFundamentalSolution n x) (cocompact _) (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_laplaceFundamentalSolution_atTop hdom.hn).const_mul q.2.2.1
    have h12 : Tendsto
        (fun x ↦ doubleLayerPotential hdom.hn_pos Ωi
            (extFrontierFun Ωi fun w ↦ q.2.1.toBoundaryC1Holder w) x +
          q.2.2.1 * laplaceFundamentalSolution n x)
        (cocompact _) (𝓝 0) := by
      simpa using h1.add h2
    refine h12.congr' ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n))).eventually
      (eventually_ge_atTop (max R₀ 0 + 1))] with x hx
    have hxc : x ∈ (closure Ωi)ᶜ := fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (closure_minimal hR₀ isClosed_closedBall hm)
      linarith [le_max_left R₀ 0]
    rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
      doubleLayerExterior_apply_compl_closure hdom _ hxc,
      fundamentalSolutionExterior_apply_compl hdom (fun ho ↦ hxc (subset_closure ho))]
  have h1_iff : (∀ x : frontier Ωo,
      (2 : ℝ)⁻¹ * q.1 x + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1 x = 0) ↔
      q.1 = 0 := by
    constructor
    · intro h
      refine (doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo
        hdom.hΩo_ext_conn).injective ?_
      rw [map_zero]
      ext x
      rw [doubleLayerHalfAddCLE_apply, BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
        smul_eq_mul, BoundaryC1Holder.zero_apply]
      exact h x
    · intro hq0 x
      simp [hq0, map_zero]
  rw [IsLimitingSystemSol, isLimitingTransmissionSol_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hq1 : q.1 = 0 := h1_iff.mp h1
    refine ⟨hq1, hvM_harm, hvP_harm, fun t ↦ ?_, fun t ↦ ?_, hvM_lim⟩
    · have ht2 := h2 t
      rw [hq1, map_zero, HarmonicClosureC1Holder.zero_apply, add_zero] at ht2
      rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
        doubleLayerExterior_frontier, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
        fundamentalSolutionExterior_apply_compl hdom
          (frontier_subset_compl_of_isOpen hdom.hΩi.isOpen t.2),
        HarmonicClosureC1Holder.toClosureC1Holder_apply,
        doubleLayerPlusCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t.2]
      linarith
    · have ht3 := h3 t
      dsimp only at ht3 ⊢
      rw [ExteriorC1Holder.normalDeriv_add, ExteriorC1Holder.normalDeriv_smul,
        TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul,
        normalDeriv_doubleLayerExterior, normalDeriv_fundamentalSolutionExterior,
        ← HarmonicClosureC1Holder.gradHolder_eq,
        ← HarmonicClosureC1Holder.normalDerivCLM_apply hdom.hΩi]
      linarith
  · rintro ⟨hq1, _, _, hv, hn, _⟩
    refine ⟨h1_iff.mpr hq1, fun t ↦ ?_, fun t ↦ ?_⟩
    · have hvt := hv t
      rw [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
        doubleLayerExterior_frontier, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
        fundamentalSolutionExterior_apply_compl hdom
          (frontier_subset_compl_of_isOpen hdom.hΩi.isOpen t.2),
        HarmonicClosureC1Holder.toClosureC1Holder_apply,
        doubleLayerPlusCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t.2]
        at hvt
      rw [hq1, map_zero, HarmonicClosureC1Holder.zero_apply, add_zero]
      linarith
    · have hnt := hn t
      dsimp only at hnt ⊢
      rw [ExteriorC1Holder.normalDeriv_add, ExteriorC1Holder.normalDeriv_smul,
        TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul,
        normalDeriv_doubleLayerExterior, normalDeriv_fundamentalSolutionExterior,
        ← HarmonicClosureC1Holder.gradHolder_eq,
        ← HarmonicClosureC1Holder.normalDerivCLM_apply hdom.hΩi]
        at hnt
      linarith

/-- **Theorem 6.2 (Uniqueness for `\eqref{LP}`)** under `\eqref{zetaicond}` and `\eqref{F1}` alone.
-/
theorem limitingTransmissionSol_unique {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (_hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    {vM₁ vM₂ : ExteriorC1Holder α Ωi} {vP₁ vP₂ : ClosureC1Holder α Ωi ℝ}
    (h₁ : IsLimitingTransmissionSol hdom F G fo ζi vM₁ vP₁)
    (h₂ : IsLimitingTransmissionSol hdom F G fo ζi vM₂ vP₂) :
    vM₁ = vM₂ ∧ vP₁ = vP₂ := by
  have hdiff : IsExteriorAuxTransmissionSol hdom (zeroOrderMatchConst hζ) 0 0
      (vM₁ - vM₂) (vP₁ - vP₂) := by
    rcases h₁ with ⟨hm1, hp1, hv1, hn1, hl1⟩
    rcases h₂ with ⟨hm2, hp2, hv2, hn2, hl2⟩
    rw [isExteriorAuxTransmissionSol_iff]
    refine ⟨fun x hx ↦ (hm1 x hx).sub (hm2 x hx), ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · intro x hx
      have hev : (vP₁ - vP₂).extZero =ᶠ[𝓝 x] vP₁.extZero - vP₂.extZero := by
        filter_upwards [hdom.hΩi.isOpen.mem_nhds hx] with y hy
        simp [ClosureC1Holder.extZero_of_mem _ (subset_closure hy)]
      exact (harmonicAt_congr_nhds hev.symm).mp ((hp1 x hx).sub (hp2 x hx))
    · rw [ExteriorC1Holder.sub_apply, ClosureC1Holder.sub_apply, BoundaryC1Holder.zero_apply,
        hv1 t, hv2 t, partialZeta_zero_eq_zeroOrderMatchConst hζ t.2]
      ring
    · rw [ExteriorC1Holder.normalDeriv_sub, TauCeti.HolderSpace.sub_apply,
        ClosureC1Holder.gradHolder_sub, TauCeti.HolderSpace.sub_apply,
        _root_.sub_apply, TauCeti.HolderSpace.zero_apply]
      linarith [hn1 t, hn2 t]
    · have hsub := hl1.sub hl2
      rw [sub_zero] at hsub
      exact hsub.congr fun x ↦ (ExteriorC1Holder.sub_apply vM₁ vM₂ x).symm
  obtain ⟨hm0, hp0⟩ := exteriorAuxTransmission_eq_zero_of_homogeneous hdom
    (zeroOrderMatchConst_pos hζ) hdiff
  exact ⟨sub_eq_zero.mp hm0, sub_eq_zero.mp hp0⟩

/-- **Theorem 6.2 (Uniqueness for `\eqref{limsys}`)** under `\eqref{zetaicond}` and `\eqref{F1}`
alone. -/
theorem limitingSystemSol_unique {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    {q₁ q₂ : DensityQuadruple α Ωo Ωi}
    (h₁ : IsLimitingSystemSol hdom F G fo ζi q₁)
    (h₂ : IsLimitingSystemSol hdom F G fo ζi q₂) :
    q₁ = q₂ := by
  obtain ⟨hq1_o, hLP₁⟩ := (isLimitingSystemSol_iff hdom hζ hF q₁).mp h₁
  obtain ⟨hq2_o, hLP₂⟩ := (isLimitingSystemSol_iff hdom hζ hF q₂).mp h₂
  obtain ⟨hvM_eq, hvP_eq⟩ := limitingTransmissionSol_unique hdom hζ hF hLP₁ hLP₂
  have hvP_H : doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q₁.2.2.2 =
      doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q₂.2.2.2 :=
    HarmonicClosureC1Holder.toClosureC1Holder_injective hvP_eq
  have hψ_eq : q₁.2.2.2 = q₂.2.2.2 := by
    refine (doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      hdom.hΩi_ext_conn).injective ?_
    have htr := congrArg (HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩi) hvP_H
    rwa [boundaryTrace_doubleLayerPlusCLM, boundaryTrace_doubleLayerPlusCLM,
      ← doubleLayerHalfAddCLE_apply hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn,
      ← doubleLayerHalfAddCLE_apply hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn] at htr
  have hp_eq : (q₁.2.1, q₁.2.2.1) = (q₂.2.1, q₂.2.2.1) := by
    refine (innerBoundaryRepCLE hdom).injective ?_
    ext t
    have hvt := congrArg (fun u : ExteriorC1Holder α Ωi ↦ u t.1) hvM_eq
    simp only [ExteriorC1Holder.add_apply, ExteriorC1Holder.smul_apply,
      doubleLayerExterior_frontier, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
      fundamentalSolutionExterior_apply_compl hdom
        (frontier_subset_compl_of_isOpen hdom.hΩi.isOpen t.2)] at hvt
    rw [innerBoundaryRepCLE_apply, innerBoundaryRepCLE_apply]
    exact hvt
  rcases q₁ with ⟨φo₁, φi₁, ζ₁, ψi₁⟩
  rcases q₂ with ⟨φo₂, φi₂, ζ₂, ψi₂⟩
  dsimp only at hq1_o hq2_o hψ_eq hp_eq
  rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
  subst hq1_o hq2_o hψ_eq
  rfl

/-- **Theorem 6.2 (Repaired Existence and Uniqueness for `\eqref{LP}`)** (`\label{limsysthm}`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and spatial regularity
`∂_ε F(0, ·, ζ^i) ∈ C^{1,α}(∂Ω^i)` and `G(0, ·, ζ^i) ∈ C^{0,α}(∂Ω^i)`, there exists a unique
solution `(v^-, v^+)` of `\eqref{LP}`. -/
theorem existsUnique_limitingTransmissionSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (_hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hF_eps : ∃ f₁ : BoundaryC1Holder α Ωi, ∀ t : frontier Ωi, f₁ t = partialEps F 0 t.1 ζi)
    (hG_zero : ∃ g₀ : TauCeti.HolderSpace α (frontier Ωi) ℝ,
      ∀ t : frontier Ωi, g₀ t = G 0 t.1 ζi) :
    ∃! p : ExteriorC1Holder α Ωi × ClosureC1Holder α Ωi ℝ,
      IsLimitingTransmissionSol hdom F G fo ζi p.1 p.2 := by
  obtain ⟨f₁, hf₁⟩ := hF_eps
  obtain ⟨g₀, hg₀⟩ := hG_zero
  let L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩
  let gradBdry : BoundaryC1Holder α Ωi :=
    BoundaryC1Holder.ofClosureC1HolderCLM hdom.hΩi
      (dilationPullback α Ωi Set.univ L₀ 1)
  have hgradBdry : ∀ t : frontier Ωi, gradBdry t = L₀ t.1 := fun t ↦ by
    dsimp only [gradBdry]
    rw [BoundaryC1Holder.ofClosureC1HolderCLM_apply,
      dilationPullback_apply hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one isOpen_univ
        (L₀.analyticOnNhd Set.univ) (fun _ _ ↦ Set.mem_univ _), one_smul]
  let gradNorm : TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    TauCeti.HolderSpace.compLeftL L₀ (c1OutwardNormalHolder hdom.hα_le_one hdom.hΩi)
  have hgradNorm : ∀ t : frontier Ωi,
      gradNorm t = L₀ (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1) := fun t ↦ by
    dsimp only [gradNorm]
    rw [TauCeti.HolderSpace.compLeftL_apply, c1OutwardNormalHolder_apply]
  have hex := existsUnique_exteriorAuxTransmission hdom (zeroOrderMatchConst_pos hζ)
    (f₁ - gradBdry) (g₀ - gradNorm)
  have hequiv : ∀ p : ExteriorC1Holder α Ωi × ClosureC1Holder α Ωi ℝ,
      IsExteriorAuxTransmissionSol hdom (zeroOrderMatchConst hζ)
        (f₁ - gradBdry) (g₀ - gradNorm) p.1 p.2 ↔
      IsLimitingTransmissionSol hdom F G fo ζi p.1 p.2 := fun ⟨vM, vP⟩ ↦ by
    rw [isExteriorAuxTransmissionSol_iff, isLimitingTransmissionSol_iff]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun t ↦ ?_)
      (and_congr (forall_congr' fun t ↦ ?_) Iff.rfl)))
    · rw [BoundaryC1Holder.sub_apply, hf₁ t, hgradBdry t,
        partialZeta_zero_eq_zeroOrderMatchConst hζ t.2, add_sub_assoc]
    · rw [TauCeti.HolderSpace.sub_apply, hg₀ t, hgradNorm t]
  obtain ⟨p, hp, huniq⟩ := hex
  exact ⟨p, (hequiv p).mp hp, fun q hq ↦ huniq q ((hequiv q).mpr hq)⟩

/-- **Theorem 6.2 (Repaired Existence and Uniqueness for `\eqref{limsys}`)** (`\label{limsysthm}`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and spatial regularity
`∂_ε F(0, ·, ζ^i) ∈ C^{1,α}(∂Ω^i)` and `G(0, ·, ζ^i) ∈ C^{0,α}(∂Ω^i)`, there exists a unique
quadruple `(φ^o_0, φ^i_0, ζ_0, ψ^i_0)` solving `\eqref{limsys}`. -/
theorem existsUnique_limitingSystemSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hF_eps : ∃ f₁ : BoundaryC1Holder α Ωi, ∀ t : frontier Ωi, f₁ t = partialEps F 0 t.1 ζi)
    (hG_zero : ∃ g₀ : TauCeti.HolderSpace α (frontier Ωi) ℝ,
      ∀ t : frontier Ωi, g₀ t = G 0 t.1 ζi) :
    ∃! q : DensityQuadruple α Ωo Ωi, IsLimitingSystemSol hdom F G fo ζi q := by
  obtain ⟨⟨vM, vP⟩, hLP, _⟩ := existsUnique_limitingTransmissionSol hdom hζ hF hF_eps hG_zero
  obtain ⟨⟨φi₀, ζ₀⟩, hvM_eq, _⟩ :=
    exterior_eq_doubleLayer_add_fundamentalSolution hdom vM hLP.1 hLP.2.2.2.2
  let vPH : HarmonicClosureC1Holder α Ωi :=
    HarmonicClosureC1Holder.mkOfHarmonic vP
      (harmonicOnNhd_interior_of_open hdom.hΩi.isOpen hLP.2.1)
  let ψi₀ : BoundaryC1Holder α Ωi :=
    (doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn).symm
      (HarmonicClosureC1Holder.boundaryTraceCLM hdom.hΩi vPH)
  have hvP_eq : vP =
      (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψi₀).toClosureC1Holder := by
    have hH : vPH = doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψi₀ := by
      apply boundaryTraceCLM_injective hdom.hΩi
      rw [boundaryTrace_doubleLayerPlusCLM,
        ← doubleLayerHalfAddCLE_apply hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn]
      exact ((doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        hdom.hΩi_ext_conn).apply_symm_apply _).symm
    exact (HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic vP _).symm.trans
      (congrArg HarmonicClosureC1Holder.toClosureC1Holder hH)
  let q₀ : DensityQuadruple α Ωo Ωi := (0, φi₀, ζ₀, ψi₀)
  have hq₀ : IsLimitingSystemSol hdom F G fo ζi q₀ := by
    rw [isLimitingSystemSol_iff hdom hζ hF q₀]
    refine ⟨rfl, ?_⟩
    dsimp only [q₀]
    rwa [← hvM_eq, ← hvP_eq]
  exact ⟨q₀, hq₀, fun q hq ↦ limitingSystemSol_unique hdom hζ hF hq hq₀⟩

end Theorem6_2

section CounterexampleTheorem6_2

private lemma isPreconnected_compl_closedBall_fin3 {R : ℝ} (hR : 0 < R) :
    IsPreconnected (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let S : Set E3 := (Metric.closedBall 0 R)ᶜ
  have hmem_S : ∀ {z : E3}, R < ‖z‖ ↔ z ∈ S := fun {z} ↦ by
    simp [S, Metric.mem_closedBall, dist_zero_right]
  let M : ℝ := 2 * R + 2
  have hM_pos : 0 < M := by positivity
  have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have he1_norm : ‖(EuclideanSpace.single 1 (1 : ℝ) : E3)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1
  have he01_orth :
      ⟪(EuclideanSpace.single 0 (1 : ℝ) : E3), EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide)
  let p₀ : E3 := M • EuclideanSpace.single 0 1
  let p₁ : E3 := M • EuclideanSpace.single 1 1
  have hp₀_norm : ‖p₀‖ = M := by
    rw [norm_smul, Real.norm_of_nonneg hM_pos.le, he0_norm, mul_one]
  have hp₁_norm : ‖p₁‖ = M := by
    rw [norm_smul, Real.norm_of_nonneg hM_pos.le, he1_norm, mul_one]
  have hp₀_mem : p₀ ∈ S := hmem_S.mp (by rw [hp₀_norm]; linarith)
  have hseg_sub : ∀ {u v : E3}, M ≤ ‖u‖ → M ≤ ‖v‖ → 0 ≤ ⟪u, v⟫_ℝ →
      (fun t : ℝ ↦ (1 - t) • u + t • v) '' Set.Icc 0 1 ⊆ S := by
    rintro u v hu hv huv _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine hmem_S.mp ?_
    have hsq : R ^ 2 < ‖(1 - t) • u + t • v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg ht0, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
      have hu2 : M ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hM_pos, abs_of_nonneg (norm_nonneg u)]; exact hu)
      have hv2 : M ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hM_pos, abs_of_nonneg (norm_nonneg v)]; exact hv)
      have hquad : 2⁻¹ * M ^ 2 ≤ ((1 - t) ^ 2 + t ^ 2) * M ^ 2 := by
        have : (0 : ℝ) ≤ (2 * t - 1) ^ 2 := sq_nonneg _
        nlinarith
      have hRM : R ^ 2 < 2⁻¹ * M ^ 2 := by dsimp only [M]; nlinarith
      have hterm_uv : 0 ≤ 2 * ((1 - t) * (t * ⟪u, v⟫_ℝ)) :=
        mul_nonneg zero_le_two (mul_nonneg (by linarith) (mul_nonneg ht0 huv))
      nlinarith
    nlinarith [norm_nonneg ((1 - t) • u + t • v)]
  have hseg_conn : ∀ {u v : E3},
      IsPreconnected ((fun t : ℝ ↦ (1 - t) • u + t • v) '' Set.Icc 0 1) := fun {u v} ↦
    isPreconnected_Icc.image _
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
  have hp₀_p₁ : ⟪p₀, p₁⟫_ℝ = 0 := by
    dsimp only [p₀, p₁]
    rw [real_inner_smul_left, real_inner_smul_right, he01_orth, mul_zero, mul_zero]
  have hp₀_np₁ : ⟪-p₁, p₀⟫_ℝ = 0 := by
    rw [inner_neg_left, real_inner_comm, hp₀_p₁, neg_zero]
  have hconn_to_p₀ : ∀ x ∈ S, ∃ C ⊆ S, IsPreconnected C ∧ x ∈ C ∧ p₀ ∈ C := fun x hx ↦ by
    have hxR : R < ‖x‖ := hmem_S.mpr hx
    let T : ℝ := M / R + 1
    have hT_ge : 1 ≤ T := by dsimp only [T]; linarith [div_pos hM_pos hR]
    let ray : Set E3 := (fun t : ℝ ↦ t • x) '' Set.Icc 1 T
    have hray_sub : ray ⊆ S := by
      rintro _ ⟨t, ⟨ht1, _⟩, rfl⟩
      refine hmem_S.mp ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have hray_conn : IsPreconnected ray :=
      isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
    have hx_ray : x ∈ ray := ⟨1, ⟨le_rfl, hT_ge⟩, one_smul ℝ x⟩
    let u : E3 := T • x
    have hu_ray : u ∈ ray := ⟨T, ⟨hT_ge, le_rfl⟩, rfl⟩
    have hu_M : M ≤ ‖u‖ := by
      dsimp only [u, T]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [div_pos hM_pos hR])]
      have h1 : M / R * R = M := div_mul_cancel₀ M hR.ne'
      nlinarith
    by_cases hup0 : 0 ≤ ⟪u, p₀⟫_ℝ
    · let seg := (fun t : ℝ ↦ (1 - t) • u + t • p₀) '' Set.Icc 0 1
      refine ⟨ray ∪ seg, union_subset hray_sub (hseg_sub hu_M hp₀_norm.ge hup0),
        hray_conn.union u hu_ray ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_conn,
        Or.inl hx_ray, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
    · by_cases hup1 : 0 ≤ ⟪u, p₁⟫_ℝ
      · let seg1 := (fun t : ℝ ↦ (1 - t) • u + t • p₁) '' Set.Icc 0 1
        let seg2 := (fun t : ℝ ↦ (1 - t) • p₁ + t • p₀) '' Set.Icc 0 1
        have hc1 : IsPreconnected (ray ∪ seg1) :=
          hray_conn.union u hu_ray ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_conn
        refine ⟨(ray ∪ seg1) ∪ seg2,
          union_subset (union_subset hray_sub (hseg_sub hu_M hp₁_norm.ge hup1))
            (hseg_sub hp₁_norm.ge hp₀_norm.ge (by rw [real_inner_comm, hp₀_p₁])),
          hc1.union p₁ (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)
            ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_conn,
          Or.inl (Or.inl hx_ray), Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
      · have hunp1 : 0 ≤ ⟪u, -p₁⟫_ℝ := by rw [inner_neg_right]; linarith
        let seg1 := (fun t : ℝ ↦ (1 - t) • u + t • (-p₁)) '' Set.Icc 0 1
        let seg2 := (fun t : ℝ ↦ (1 - t) • (-p₁) + t • p₀) '' Set.Icc 0 1
        have hc1 : IsPreconnected (ray ∪ seg1) :=
          hray_conn.union u hu_ray ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_conn
        refine ⟨(ray ∪ seg1) ∪ seg2,
          union_subset (union_subset hray_sub (hseg_sub hu_M (by simp [hp₁_norm]) hunp1))
            (hseg_sub (by simp [hp₁_norm]) hp₀_norm.ge hp₀_np₁.ge),
          hc1.union (-p₁) (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)
            ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_conn,
          Or.inl (Or.inl hx_ray), Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
  refine isPreconnected_of_forall_pair fun x hx y hy ↦ ?_
  obtain ⟨Cx, hCxS, hCx, hxC, hpCx⟩ := hconn_to_p₀ x hx
  obtain ⟨Cy, hCyS, hCy, hyC, hpCy⟩ := hconn_to_p₀ y hy
  exact ⟨Cx ∪ Cy, union_subset hCxS hCyS, Or.inl hxC, Or.inr hyC, hCx.union p₀ hpCx hpCy hCy⟩

/-- Concentric-ball `3`-dimensional transmission domain pair `B(0, 2), B(0, 1) ⊆ ℝ³` (`α = 1/2`),
proved strictly under standard Lean axioms. -/
theorem isTransmissionDomainPair_concentricBalls_fin3 :
    IsTransmissionDomainPair (2⁻¹ : ℝ≥0)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [isTransmissionDomainPair_def]
  have hcl2 : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) = Metric.closedBall 0 2 :=
    closure_ball 0 (by norm_num)
  have hcl1 : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Metric.closedBall 0 1 :=
    closure_ball 0 (by norm_num)
  refine ⟨le_rfl, ⟨by norm_num, by norm_num⟩,
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl (by norm_num) (by norm_num)
      zero_lt_two 0,
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl (by norm_num) (by norm_num)
      zero_lt_one 0,
    (convex_ball 0 2).isPreconnected, (convex_ball 0 1).isPreconnected,
    by rw [hcl2]; exact isPreconnected_compl_closedBall_fin3 zero_lt_two,
    by rw [hcl1]; exact isPreconnected_compl_closedBall_fin3 zero_lt_one,
    mem_ball_self zero_lt_two, mem_ball_self zero_lt_one⟩

/-- **Counterexample to unamended Theorem 6.2 (`LP`)** under standard Lean axioms alone:
on `Ωo = B(0, 2), Ωi = B(0, 1) ⊆ ℝ³`, `α = 1/2`, `f^o = 0`, `ζ^i = 0`,
`F(ε, t, ζ) = ζ`, and `G(ε, t, ζ) = 1_{t = e_0}`, all standing domain assumptions together with
`\eqref{zetaicond}` (`HasZeroOrderMatch`) and `\eqref{F1}` (`HasC2BoundaryData`) hold, yet
`\eqref{LP}` (`IsLimitingTransmissionSol`) admits no solution. -/
theorem exists_limitingTransmission_unsolvable_without_spatial_regularity :
    let Ωo := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2
    let Ωi := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let hdom := isTransmissionDomainPair_concentricBalls_fin3
    let fo : BoundaryC1Holder (2⁻¹ : ℝ≥0) Ωo := 0
    let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ζ ↦ ζ
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let G : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ t _ ↦ by classical exact if t = e₀ then 1 else 0
    HasZeroOrderMatch hdom fo F 0 ∧
    HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F ∧
    ¬ ∃ p : ExteriorC1Holder (2⁻¹ : ℝ≥0) Ωi × ClosureC1Holder (2⁻¹ : ℝ≥0) Ωi ℝ,
        IsLimitingTransmissionSol hdom F G fo 0 p.1 p.2 := by
  intro Ωo Ωi hdom fo F e₀ G
  have hu0 : outerDirichletSol hdom fo = 0 := outerDirichletSol_zero hdom
  have hζ : HasZeroOrderMatch hdom fo F 0 := by
    rw [hasZeroOrderMatch_iff, hu0, HarmonicClosureC1Holder.zero_apply]
    exact ⟨fun _ _ ↦ rfl, 1, zero_lt_one, fun _ _ ↦ hasDerivAt_id 0⟩
  have hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F := by
    rw [hasC2BoundaryData_iff]
    exact fun _ _ ↦ contDiff_snd.contDiffOn
  refine ⟨hζ, hF, ?_⟩
  rintro ⟨⟨vM, vP⟩, hLP⟩
  rcases (isLimitingTransmissionSol_iff hdom F G fo 0 vM vP).mp hLP with ⟨_, _, _, hn, _⟩
  have hu0_grad :
      (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ = 0 := by
    rw [hu0, HarmonicClosureC1Holder.gradHolder_eq, HarmonicClosureC1Holder.toClosureC1Holder_zero,
      ClosureC1Holder.gradHolder_zero, TauCeti.HolderSpace.zero_apply]
  let hH : TauCeti.HolderSpace (2⁻¹ : ℝ≥0) (frontier Ωi) ℝ :=
    vM.normalDeriv hdom.hΩi -
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).compHolder₂
        (TauCeti.HolderSpace.compLipschitzL
          (Set.inclusion (frontier_subset_closure : frontier Ωi ⊆ closure Ωi))
          (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by simp [Subtype.dist_eq]) vP.gradHolder)
        (c1OutwardNormalHolder hdom.hα_le_one hdom.hΩi)
  have hhH_eq : ∀ t : frontier Ωi, hH t = G 0 t.1 0 := fun t ↦ by
    have hnt := hn t
    dsimp only at hnt
    rw [hu0_grad, _root_.zero_apply, sub_zero] at hnt
    dsimp only [hH]
    rw [TauCeti.HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.id_apply, TauCeti.HolderSpace.compLipschitzL_apply,
      c1OutwardNormalHolder_apply]
    exact hnt
  have hfr_eq : frontier Ωi = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    frontier_ball 0 one_ne_zero
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let γ_vec : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ ↦ Real.cos θ • e₀ + Real.sin θ • e₁
  have hγ_sphere : ∀ θ : ℝ, γ_vec θ ∈ frontier Ωi := fun θ ↦ by
    rw [hfr_eq, mem_sphere_zero_iff_norm]
    have hsq : ‖γ_vec θ‖ ^ 2 = 1 := by
      dsimp only [γ_vec]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      have he0 : ‖e₀‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
      have he1 : ‖e₁‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1
      have he01 : ⟪e₀, e₁⟫_ℝ = 0 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide)
      rw [he0, he1, he01, one_pow, mul_one, mul_one, mul_zero, mul_zero, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (γ_vec θ)]
  let γ : ℝ → frontier Ωi := fun θ ↦ ⟨γ_vec θ, hγ_sphere θ⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk
      (((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const))) hγ_sphere
  have he₀_sphere : e₀ ∈ frontier Ωi := by simpa [γ_vec] using hγ_sphere 0
  have hγ0 : γ 0 = ⟨e₀, he₀_sphere⟩ := by
    apply Subtype.ext; simp [γ, γ_vec]
  have hh_γ0 : hH (γ 0) = 1 := by
    rw [hγ0, hhH_eq]
    dsimp only [G]
    classical exact ite_eq_left rfl
  have hh_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, hH (γ θ) = 0 := fun θ ⟨hθ0, hθ1⟩ ↦ by
    rw [hhH_eq]
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])
    have hne : γ_vec θ ≠ e₀ := fun heq ↦ by
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) heq
      have hc1' : Real.sin θ = 0 := by simpa [γ_vec, e₀, e₁] using hc1
      exact hsin_pos.ne' hc1'
    dsimp only [G]
    classical exact ite_eq_right hne
  have hlim_seq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    exact h
  have hlim_val : Tendsto (fun m : ℕ ↦ hH (γ (((m : ℝ) + 2)⁻¹))) atTop (𝓝 (hH (γ 0))) :=
    ((hH.continuous.comp hγ_cont).tendsto 0).comp hlim_seq
  have hseq_zero : (fun m : ℕ ↦ hH (γ (((m : ℝ) + 2)⁻¹))) = fun _ ↦ 0 := funext fun m ↦
    hh_pos _ ⟨inv_pos.mpr (by positivity),
      inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])⟩
  rw [hseq_zero, hh_γ0] at hlim_val
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim_val)

/-- Corollary for `\eqref{limsys}` (`IsLimitingSystemSol`): for the same concentric-ball data,
`\eqref{limsys}` admits no solution under `\eqref{zetaicond}` and `\eqref{F1}` alone. -/
theorem exists_limitingSystem_unsolvable_without_spatial_regularity :
    let Ωo := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2
    let Ωi := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let hdom := isTransmissionDomainPair_concentricBalls_fin3
    let fo : BoundaryC1Holder (2⁻¹ : ℝ≥0) Ωo := 0
    let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ζ ↦ ζ
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let G : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ t _ ↦ by classical exact if t = e₀ then 1 else 0
    HasZeroOrderMatch hdom fo F 0 ∧
    HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F ∧
    ¬ ∃ q : DensityQuadruple (2⁻¹ : ℝ≥0) Ωo Ωi, IsLimitingSystemSol hdom F G fo 0 q := by
  intro Ωo Ωi hdom fo F e₀ G
  obtain ⟨hζ, hF, hnoLP⟩ := exists_limitingTransmission_unsolvable_without_spatial_regularity
  refine ⟨hζ, hF, fun ⟨q, hq⟩ ↦ hnoLP ?_⟩
  obtain ⟨_, hLP⟩ := (isLimitingSystemSol_iff hdom hζ hF q).mp hq
  exact ⟨(_, _), hLP⟩

end CounterexampleTheorem6_2

end Papers.arxiv_2211_12533

end
