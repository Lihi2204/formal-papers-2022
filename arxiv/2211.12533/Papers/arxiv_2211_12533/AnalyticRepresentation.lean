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

public import Papers.arxiv_2211_12533.ImplicitFunctionAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 8: Real Analytic Representation of the Family of Solutions

This module formalizes Section 8 (`\label{analrapprfamsol}`) of Riccardo Molinarolo,
*Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
(`arXiv:2211.12533v1`), constructing the canonical solution family `(u^o_ε, u^i_ε)` for
`ε ∈ (0, ε')`, proving that it solves `\eqref{princeq}` (Theorem 8.2), proving its macroscopic
and microscopic real-analytic continuation representations around `ε = 0` (Theorem 8.3 (i)–(iii)),
and exhibiting an unconditional 3D genuinely nonlinear non-vacuity witness.

## Main declarations

* `Papers.arxiv_2211_12533.standardOuterSol`, `Papers.arxiv_2211_12533.standardInnerSol`:
  Definition 8.1 (`defstandardsolution`).
* `Papers.arxiv_2211_12533.isTransmissionSolution_standardSol`:
  Theorem 8.2 (`uesol`).
* `Papers.arxiv_2211_12533.analytic_representation_standardInnerSol`:
  Theorem 8.3(i) (`uanal` (i)).
* `Papers.arxiv_2211_12533.analytic_representation_standardOuterSol_macroscopic`:
  Theorem 8.3(ii) (`uanal` (ii)).
* `Papers.arxiv_2211_12533.analytic_representation_standardOuterSol_microscopic`:
  Theorem 8.3(iii) (`uanal` (iii)).
* `Papers.arxiv_2211_12533.exists_nonlinear_transmission_problem_witness`:
  unconditional 3D concentric-ball nonlinear witness (`F(ε, t, ζ) = ζ + ζ²`,
  `G(ε, t, ζ) = 1 + ζ²`) satisfying all standing hypotheses and yielding a non-trivial solution
  branch.

## Source correspondence

* `main.tex` (`arXiv:2211.12533v1`, lines 919–1064):
  Definition 8.1 (`defstandardsolution`), Theorem 8.2 (`uesol`), and Theorem 8.3
  (`uanal` (i)–(iii)).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12533

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section Definition8_1_and_Theorem8_2

/-- **Definition 8.1 (Outer Component)** (`\label{defstandardsolution}` of `arXiv:2211.12533v1`):
For `ε ∈ (0, ε')`, `u^o_ε := U^o_ε[Φ^o[ε], Φ^i[ε], Z[ε], Ψ^i[ε]] ∈ C^{1,α}(\overline{Ω(ε)})`. -/
def standardOuterSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    (ε : ℝ) (hε0 : 0 < ε) (hε' : ε < implicitRadius hdom hζ hF hra) :
    ClosureC1Holder α (perforatedDomain Ωo Ωi ε) ℝ :=
  (outerAnsatzOp hdom fo ε hε0 (hε'.trans (implicitRadius_lt hdom hζ hF hra))
    (implicitDensities hdom hζ hF hra ε)).toClosureC1Holder

/-- **Definition 8.1 (Inner Component)** (`\label{defstandardsolution}` of `arXiv:2211.12533v1`):
For `ε ∈ (0, ε')`, `u^i_ε := U^i_ε[Φ^o[ε], Φ^i[ε], Z[ε], Ψ^i[ε]] ∈ C^{1,α}(\overline{ε • Ωi})`. -/
def standardInnerSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    (ε : ℝ) (hε0 : 0 < ε) :
    ClosureC1Holder α (ε • Ωi) ℝ :=
  (innerAnsatzOp hdom ζi ε hε0 (implicitDensities hdom hζ hF hra ε)).toClosureC1Holder

/-- **Theorem 8.2** (`\label{uesol}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and `\eqref{realanalhp}`, the pair
`(u^o_ε, u^i_ε) ∈ C^{1,α}(\overline{Ω(ε)}) × C^{1,α}(\overline{ε • Ωi})` solves the nonlinear
non-autonomous transmission problem `\eqref{princeq}` for every `ε ∈ (0, ε')`. -/
theorem isTransmissionSolution_standardSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    {ε : ℝ} (hε0 : 0 < ε) (hε' : ε < implicitRadius hdom hζ hF hra) :
    IsTransmissionSolution hdom F G fo ε hε0 (hε'.trans (implicitRadius_lt hdom hζ hF hra))
      (standardOuterSol hdom hζ hF hra ε hε0 hε')
      (standardInnerSol hdom hζ hF hra ε hε0) := by
  have hε_lt0 : ε < criticalRadius Ωo Ωi := hε'.trans (implicitRadius_lt hdom hζ hF hra)
  have hε_imp : ε ∈ Set.Ioo (-(implicitRadius hdom hζ hF hra))
      (implicitRadius hdom hζ hF hra) := ⟨by linarith, hε'⟩
  have hε_crit : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) :=
    ⟨by linarith, hε_lt0⟩
  have hM0 := integralSystemMap_implicitDensities_eq_zero hdom hζ hF hra hε_imp
  have hInt : IsIntegralSystemSol hdom F G fo ζi ε hε_crit
      (implicitDensities hdom hζ hF hra ε) :=
    (integralSystemMap_eq_zero_iff hdom hζ hF hra hε_crit _).mp hM0
  exact (isTransmissionSolution_ansatz_iff hdom hζ hF ε hε0 hε_lt0 _).mpr hInt

end Definition8_1_and_Theorem8_2

section Theorem8_3

private lemma eq_of_continuous_of_eq_on_open {E : Type*} [TopologicalSpace E]
    {V : Set E} (_hV : IsOpen V) {f g : closure V → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x (hx : x ∈ V), f ⟨x, subset_closure hx⟩ = g ⟨x, subset_closure hx⟩) :
    ∀ z : closure V, f z = g z := by
  intro z
  have hclosed : IsClosed {w : closure V | f w = g w} := isClosed_eq hf hg
  suffices hz : z ∈ closure {w : closure V | f w = g w} by
    rwa [hclosed.closure_eq] at hz
  rw [_root_.mem_closure_iff]
  intro W hW hzW
  rw [isOpen_induced_iff] at hW
  obtain ⟨U, hU_open, rfl⟩ := hW
  obtain ⟨x, hxU, hxV⟩ := _root_.mem_closure_iff.mp z.2 U hU_open hzW
  exact ⟨⟨x, subset_closure hxV⟩, hxU, heq x hxV⟩

/-- **Theorem 8.3(i)** (`\label{uanal}` (i) of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}`, `\eqref{F1}`, and `\eqref{realanalhp}`, there exists a real-analytic map
`U^i_m : (-ε', ε') → C^{1,α}(\overline{Ωi})` such that
`u^i_ε(ε t) = ζ^i + ε U^i_m[ε](t)` for all `ε ∈ (0, ε')` and `t ∈ \overline{Ωi}`. -/
theorem analytic_representation_standardInnerSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G) :
    let ε' := implicitRadius hdom hζ hF hra
    ∃ U_i_m : ℝ → ClosureC1Holder α Ωi ℝ,
      AnalyticOnNhd ℝ U_i_m (Set.Ioo (-ε') ε') ∧
      ∀ (ε : ℝ) (hε0 : 0 < ε), ε < ε' → ∀ t : closure Ωi,
        standardInnerSol hdom hζ hF hra ε hε0 ⟨ε • t.1, (mem_closure_smul_iff hε0).mp t.2⟩ =
          ζi + ε * U_i_m ε t := by
  intro ε'
  let prΨ : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1Holder α Ωi :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let L_inner : DensityQuadruple α Ωo Ωi →L[ℝ] ClosureC1Holder α Ωi ℝ :=
    HarmonicClosureC1Holder.toClosureC1HolderCLM.comp
      ((doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).comp prΨ)
  refine ⟨fun ε ↦ L_inner (implicitDensities hdom hζ hF hra ε),
    fun ε hε ↦ (L_inner.analyticAt _).comp (analyticOnNhd_implicitDensities hdom hζ hF hra ε hε),
    fun ε hε0 _ t ↦ ?_⟩
  dsimp only [standardInnerSol, L_inner, prΨ]
  rw [innerAnsatzOp_def, HarmonicClosureC1Holder.toClosureC1Holder_apply,
    HarmonicClosureC1Holder.add_apply, HarmonicClosureC1Holder.smul_apply,
    HarmonicClosureC1Holder.constCLM_apply, doubleLayerPlus_smul_rescaling hdom hε0,
    HarmonicClosureC1Holder.rescalingCLE_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply, smul_eq_mul]
  have hsub : (⟨ε⁻¹ • (ε • t.1), (mem_closure_inv_smul_iff hε0).mp
      ((mem_closure_smul_iff hε0).mp t.2)⟩ : closure Ωi) = t :=
    Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hε0.ne'])
  rw [hsub]
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
  ring

theorem closure_macroscopic_subset_perforated {n : ℕ}
    {Ωo Ωi Ω_M : Set (EuclideanSpace ℝ (Fin n))} (hΩM_sub : Ω_M ⊆ Ωo \ {0})
    {ε : ℝ} (hε0 : 0 < ε) (hdisj : Disjoint (closure Ω_M) (ε • closure Ωi)) :
    closure Ω_M ⊆ closure (perforatedDomain Ωo Ωi ε) := by
  refine closure_mono fun x hx ↦ ⟨(hΩM_sub hx).1, fun hcl ↦ ?_⟩
  rw [closure_smul_eq_smul_closure Ωi hε0.ne'] at hcl
  exact Set.disjoint_left.mp hdisj (subset_closure hx) hcl

/-- **Theorem 8.3(ii)** (`\label{uanal}` (ii) of `arXiv:2211.12533v1`):
For any bounded open `Ω_M ⊆ Ωo \ {0}` with `0 ∉ \overline{Ω_M}` and `ε_M ∈ (0, ε')` such that
`\overline{Ω_M} ∩ (ε • \overline{Ωi}) = ∅` for all `ε ∈ (-ε_M, ε_M)`, there exists a real-analytic
map `U^o_M : (-ε_M, ε_M) → C^{1,α}(\overline{Ω_M})` such that
`u^o_ε(x) = u^o(x) + ε U^o_M[ε](x)` for all `ε ∈ (0, ε_M)` and `x ∈ \overline{Ω_M}`. -/
theorem analytic_representation_standardOuterSol_macroscopic {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi Ω_M : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    (hΩM_open : IsOpen Ω_M) (hΩM_bdd : Bornology.IsBounded Ω_M)
    (hΩM_sub : Ω_M ⊆ Ωo \ {0}) (h0_notMem : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure Ω_M)
    {ε_M : ℝ} (hεM : ε_M ∈ Set.Ioo 0 (implicitRadius hdom hζ hF hra))
    (hdisj : ∀ ε ∈ Set.Ioo (-ε_M) ε_M, Disjoint (closure Ω_M) (ε • closure Ωi)) :
    ∃ U_o_M : ℝ → ClosureC1Holder α Ω_M ℝ,
      AnalyticOnNhd ℝ U_o_M (Set.Ioo (-ε_M) ε_M) ∧
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < ε_M) (z : closure Ω_M),
        standardOuterSol hdom hζ hF hra ε hε0 (hε1.trans hεM.2)
          ⟨z.1, closure_macroscopic_subset_perforated hΩM_sub hε0
            (hdisj ε ⟨by linarith, hε1⟩) z.2⟩ =
          outerDirichletSol hdom fo
            ⟨z.1, closure_mono (fun x hx ↦ (hΩM_sub hx).1) z.2⟩ + ε * U_o_M ε z := by
  have hsub_Ωo : Ω_M ⊆ Ωo := fun x hx ↦ (hΩM_sub hx).1
  let Ψ := implicitDensities hdom hζ hF hra
  let prΦo : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1Holder α Ωo :=
    ContinuousLinearMap.fst ℝ _ _
  let prR1 : DensityQuadruple α Ωo Ωi →L[ℝ]
      BoundaryC1HolderZero α Ωi × ℝ × BoundaryC1Holder α Ωi :=
    ContinuousLinearMap.snd ℝ _ _
  let prR2 : DensityQuadruple α Ωo Ωi →L[ℝ] ℝ × BoundaryC1Holder α Ωi :=
    (ContinuousLinearMap.snd ℝ _ _).comp prR1
  let prΦi_val : DensityQuadruple α Ωo Ωi →L[ℝ] TauCeti.HolderSpace α (frontier Ωi) ℝ :=
    BoundaryC1Holder.valHolderCLM.comp
      (BoundaryC1HolderZero.toBoundaryC1HolderCLM.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp prR1))
  let prZ : DensityQuadruple α Ωo Ωi →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp prR2
  let T1_CLM : DensityQuadruple α Ωo Ωi →L[ℝ] ClosureC1Holder α Ω_M ℝ :=
    (ClosureC1Holder.restrictCLM hΩM_open hsub_Ωo).comp
      (HarmonicClosureC1Holder.toClosureC1HolderCLM.comp
        ((doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo).comp prΦo))
  let R_out : ℝ → TauCeti.HolderSpace α (frontier Ωi) ℝ →L[ℝ] ClosureC1Holder α Ω_M ℝ :=
    fun ε ↦ HarmonicClosureC1Holder.toClosureC1HolderCLM.comp
      (rescaledDoubleLayerOutHarmonicOp hdom.hn_pos hΩM_open hΩM_bdd hdom.hα_le_one hdom.hΩi ε)
  let Sn_M : ClosureC1Holder α Ω_M ℝ :=
    (laplaceFundamentalSolutionClosureC1Holder hΩM_open hΩM_bdd hdom.hα_le_one
      h0_notMem).toClosureC1Holder
  let U_o_M : ℝ → ClosureC1Holder α Ω_M ℝ := fun ε ↦
    T1_CLM (Ψ ε) + ε ^ (n - 1) • R_out ε (prΦi_val (Ψ ε)) + (ε ^ (n - 2) * prZ (Ψ ε)) • Sn_M
  have hOutSet : ∀ ε ∈ Set.Ioo (-ε_M) ε_M, ε ∈ rescaledDoubleLayerOutSet Ω_M Ωi :=
    fun ε hε ↦ mem_rescaledDoubleLayerOutSet_iff.mpr fun x hx y hy hsub_eq ↦
      Set.disjoint_left.mp (hdisj ε hε) hx
        ⟨y, frontier_subset_closure hy, (sub_eq_zero.mp hsub_eq).symm⟩
  have hU_ana : AnalyticOnNhd ℝ U_o_M (Set.Ioo (-ε_M) ε_M) := fun ε hε ↦ by
    have hε_imp : ε ∈ Set.Ioo (-(implicitRadius hdom hζ hF hra))
        (implicitRadius hdom hζ hF hra) :=
      ⟨by linarith [hε.1, hεM.2], hε.2.trans hεM.2⟩
    have hΨ_at : AnalyticAt ℝ Ψ ε := analyticOnNhd_implicitDensities hdom hζ hF hra ε hε_imp
    have ht1 : AnalyticAt ℝ (fun r ↦ T1_CLM (Ψ r)) ε :=
      ((T1_CLM.analyticAt _).comp (x := ε) hΨ_at).congr (Eventually.of_forall fun _ ↦ rfl)
    have hR_op : AnalyticAt ℝ (rescaledDoubleLayerOutHarmonicOp hdom.hn_pos hΩM_open hΩM_bdd
        hdom.hα_le_one hdom.hΩi) ε :=
      analyticOnNhd_rescaledDoubleLayerOutHarmonicOp hdom.hn_pos hΩM_open hΩM_bdd
        hdom.hα_le_one hdom.hΩi ε (hOutSet ε hε)
    have hR_eval : AnalyticAt ℝ (fun r ↦ R_out r (prΦi_val (Ψ r))) ε :=
      ((HarmonicClosureC1Holder.toClosureC1HolderCLM.analyticAt _).comp (x := ε)
        (analyticAt_clm_apply hR_op
          (((prΦi_val.analyticAt _).comp (x := ε) hΨ_at).congr
            (Eventually.of_forall fun _ ↦ rfl)))).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have ht2 : AnalyticAt ℝ (fun r ↦ r ^ (n - 1) • R_out r (prΦi_val (Ψ r))) ε :=
      analyticAt_smul_fun (analyticAt_pow_fun (analyticAt_id (𝕜 := ℝ)) (n - 1)) hR_eval
    have ht3 : AnalyticAt ℝ (fun r ↦ (r ^ (n - 2) * prZ (Ψ r)) • Sn_M) ε :=
      analyticAt_smul_fun
        (analyticAt_mul_fun (analyticAt_pow_fun (analyticAt_id (𝕜 := ℝ)) (n - 2))
          (((prZ.analyticAt _).comp (x := ε) hΨ_at).congr (Eventually.of_forall fun _ ↦ rfl)))
        analyticAt_const
    exact (analyticAt_add_fun (analyticAt_add_fun ht1 ht2) ht3).congr
      (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨U_o_M, hU_ana, fun ε hε0 hε1 ↦ ?_⟩
  have hε_Ioo : ε ∈ Set.Ioo (-ε_M) ε_M := ⟨by linarith, hε1⟩
  have hcl_perf := closure_macroscopic_subset_perforated hΩM_sub hε0 (hdisj ε hε_Ioo)
  have hcl_o : closure Ω_M ⊆ closure Ωo := closure_mono hsub_Ωo
  refine eq_of_continuous_of_eq_on_open hΩM_open
    ((standardOuterSol hdom hζ hF hra ε hε0 (hε1.trans hεM.2)).valHolder.continuous.comp
      (continuous_subtype_val.subtype_mk fun z ↦ hcl_perf z.2))
    (((outerDirichletSol hdom fo).toClosureC1Holder.valHolder.continuous.comp
      (continuous_subtype_val.subtype_mk fun z ↦ hcl_o z.2)).add
      (continuous_const.mul (U_o_M ε).valHolder.continuous))
    fun x hx ↦ ?_
  have hx_perf : x ∈ perforatedDomain Ωo Ωi ε := by
    refine ⟨hsub_Ωo hx, fun hcl ↦ ?_⟩
    rw [closure_smul_eq_smul_closure Ωi hε0.ne'] at hcl
    exact Set.disjoint_left.mp (hdisj ε hε_Ioo) (subset_closure hx) hcl
  dsimp only [standardOuterSol]
  rw [HarmonicClosureC1Holder.toClosureC1Holder_apply,
    outerAnsatzOp_apply_interior hdom fo ε hε0
      ((hε1.trans hεM.2).trans (implicitRadius_lt hdom hζ hF hra)) (Ψ ε) hx_perf]
  dsimp only [U_o_M, T1_CLM, R_out, Sn_M, prΦo, prΦi_val, prZ, prR1, prR2]
  simp only [ClosureC1Holder.add_apply, ClosureC1Holder.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ClosureC1Holder.restrictCLM_apply, HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply, BoundaryC1Holder.valHolderCLM_apply,
    BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
    doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo (Ψ ε).1
      (z := ⟨x, closure_mono hsub_Ωo (subset_closure hx)⟩) (hsub_Ωo hx),
    rescaledDoubleLayerOutHarmonicOp_eq_smul_doubleLayerPotential hdom.hn_pos hΩM_open hΩM_bdd
      hdom.hα_le_one hdom.hΩi hε0 (hOutSet ε hε_Ioo),
    laplaceFundamentalSolutionClosureC1Holder_apply, smul_eq_mul]
  have hresc : (fun w ↦
      ((BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm (Ψ ε).2.1).toBoundaryC1Holder w) =
      fun w ↦ (BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm (Ψ ε).2.1.toBoundaryC1Holder w := by
    ext w
    rw [BoundaryC1HolderZero.toBoundaryC1Holder_apply,
      BoundaryC1HolderZero.rescalingCLE_symm_apply, BoundaryC1Holder.rescalingCLE_symm_apply,
      BoundaryC1HolderZero.toBoundaryC1Holder_apply]
  rw [hresc, mul_inv_cancel_left₀ (pow_ne_zero (n - 1) hε0.ne')]
  have hpow : ε * (ε ^ (n - 2) * (Ψ ε).2.2.1 * laplaceFundamentalSolution n x) =
      ε ^ (n - 1) * (Ψ ε).2.2.1 * laplaceFundamentalSolution n x := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', show n - 2 + 1 = n - 1 by have := hdom.hn; omega]
  linarith

private lemma zero_notMem_closure_of_subset_compl_inner {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi Ω_m : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (hΩm_sub : Ω_m ⊆ (closure Ωi)ᶜ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ closure Ω_m := fun h0_cl ↦ by
  obtain ⟨y, hy_i, hy_m⟩ := _root_.mem_closure_iff.mp h0_cl Ωi hdom.hΩi.isOpen hdom.h0_mem_Ωi
  exact hΩm_sub hy_m (subset_closure hy_i)

theorem smul_mem_closure_perforated_of_microscopic {n : ℕ}
    {Ωo Ωi Ω_m : Set (EuclideanSpace ℝ (Fin n))} (hΩm_sub : Ω_m ⊆ (closure Ωi)ᶜ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_sub : ε • closure Ω_m ⊆ Ωo) {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ closure Ω_m) :
    ε • t ∈ closure (perforatedDomain Ωo Ωi ε) := by
  have hsub_open : ε • Ω_m ⊆ perforatedDomain Ωo Ωi ε := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hε_sub (Set.smul_mem_smul_set (subset_closure hx)),
      fun hcl ↦ hΩm_sub hx ((mem_closure_smul_iff hε0).mpr hcl)⟩
  exact closure_mono hsub_open ((mem_closure_smul_iff hε0).mp ht)

/-- **Theorem 8.3(iii)** (`\label{uanal}` (iii) of `arXiv:2211.12533v1`):
For any bounded open `Ω_m ⊆ ℝⁿ \ \overline{Ωi}` and `ε_m ∈ (0, ε')` such that
`ε • \overline{Ω_m} ⊆ Ωo` for all `ε ∈ (-ε_m, ε_m)`, there exists a real-analytic map
`U^o_m : (-ε_m, ε_m) → C^{1,α}(\overline{Ω_m})` such that
`u^o_ε(ε t) = u^o(0) + ε U^o_m[ε](t)` for all `ε ∈ (0, ε_m)` and `t ∈ \overline{Ω_m}`. -/
theorem analytic_representation_standardOuterSol_microscopic {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi Ω_m : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (hra : HasRealAnalyticNemytskii hdom F G)
    (hΩm_open : IsOpen Ω_m) (hΩm_bdd : Bornology.IsBounded Ω_m)
    (hΩm_sub : Ω_m ⊆ (closure Ωi)ᶜ)
    {ε_m : ℝ} (hεm : ε_m ∈ Set.Ioo 0 (implicitRadius hdom hζ hF hra))
    (hsmul_sub : ∀ ε ∈ Set.Ioo (-ε_m) ε_m, ε • closure Ω_m ⊆ Ωo) :
    ∃ U_o_m : ℝ → ClosureC1Holder α Ω_m ℝ,
      AnalyticOnNhd ℝ U_o_m (Set.Ioo (-ε_m) ε_m) ∧
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < ε_m) (t : closure Ω_m),
        standardOuterSol hdom hζ hF hra ε hε0 (hε1.trans hεm.2)
          ⟨ε • t.1, smul_mem_closure_perforated_of_microscopic hΩm_sub hε0
            (hsmul_sub ε ⟨by linarith, hε1⟩) t.2⟩ =
          outerDirichletSol hdom fo ⟨0, subset_closure hdom.h0_mem_Ωo⟩ + ε * U_o_m ε t := by
  let E := EuclideanSpace ℝ (Fin n)
  have h0_notMem : (0 : E) ∉ closure Ω_m :=
    zero_notMem_closure_of_subset_compl_inner hdom hΩm_sub
  let id_m : ClosureC1Holder α Ω_m E :=
    dilationPullback α Ω_m Set.univ (ContinuousLinearMap.id ℝ E) 1
  have hid_m_apply : ∀ z : closure Ω_m, id_m z = z.1 := fun z ↦ by
    dsimp only [id_m]
    rw [dilationPullback_apply hΩm_open hΩm_bdd hdom.hα_le_one isOpen_univ
      ((ContinuousLinearMap.id ℝ E).analyticOnNhd Set.univ)
      (fun _ _ ↦ Set.mem_univ _) z, ContinuousLinearMap.id_apply, one_smul]
  let evalIdCLM : ClosureC1Holder α Ω_m (E →L[ℝ] ℝ) →L[ℝ] ClosureC1Holder α Ω_m ℝ :=
    (ClosureC1Holder.compBilinearCLM (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))).flip id_m
  let u0 := (outerDirichletSol hdom fo).toClosureC1Holder.extZero
  let A_dq : ℝ → ClosureC1Holder α Ω_m ℝ :=
    fun r ↦ evalIdCLM (dilationPullback α Ω_m Ωo (fderiv ℝ u0) r)
  have hA_dq_ana : AnalyticOnNhd ℝ A_dq (Set.Ioo (-ε_m) ε_m) := by
    have hP : AnalyticOnNhd ℝ (dilationPullback α Ω_m Ωo (fderiv ℝ u0)) (Set.Ioo (-ε_m) ε_m) :=
      (analyticOnNhd_dilationPullback hΩm_open hΩm_bdd hdom.hα_le_one hdom.hΩo.isOpen
        (analyticOnNhd_fderiv_outerDirichletSol hdom fo)).mono
        fun r hr _ ht ↦ hsmul_sub r hr (Set.smul_mem_smul_set ht)
    exact fun r hr ↦ (evalIdCLM.analyticAt _).comp (hP r hr)
  have hstar : ∀ r ∈ Set.Ioo (-ε_m) ε_m, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      τ • r ∈ Set.Ioo (-ε_m) ε_m := fun r hr τ hτ ↦ by
    simp only [smul_eq_mul, Set.mem_Ioo] at hr ⊢
    constructor <;> nlinarith [hr.1, hr.2, hτ.1, hτ.2]
  have hf1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 1) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mpr
      (continuousOn_const.integrableOn_compact isCompact_Icc)
  let diffQuotOp : ℝ → ClosureC1Holder α Ω_m ℝ :=
    fun ε ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) • A_dq (τ • ε)
  have hdiffQuot_ana : AnalyticOnNhd ℝ diffQuotOp (Set.Ioo (-ε_m) ε_m) :=
    hA_dq_ana.setIntegral_Ioo_smul hstar hf1_int
  let Ψ := implicitDensities hdom hζ hF hra
  let prΦo : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1Holder α Ωo :=
    ContinuousLinearMap.fst ℝ _ _
  let prR1 : DensityQuadruple α Ωo Ωi →L[ℝ]
      BoundaryC1HolderZero α Ωi × ℝ × BoundaryC1Holder α Ωi :=
    ContinuousLinearMap.snd ℝ _ _
  let prR2 : DensityQuadruple α Ωo Ωi →L[ℝ] ℝ × BoundaryC1Holder α Ωi :=
    (ContinuousLinearMap.snd ℝ _ _).comp prR1
  let prΦi : DensityQuadruple α Ωo Ωi →L[ℝ] BoundaryC1Holder α Ωi :=
    BoundaryC1HolderZero.toBoundaryC1HolderCLM.comp ((ContinuousLinearMap.fst ℝ _ _).comp prR1)
  let prZ : DensityQuadruple α Ωo Ωi →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp prR2
  let R_in : ℝ → BoundaryC1Holder α Ωo →L[ℝ] ClosureC1Holder α Ω_m ℝ :=
    fun ε ↦ HarmonicClosureC1Holder.toClosureC1HolderCLM.comp
      (rescaledDoubleLayerInHarmonicOp hdom.hn_pos hΩm_open hΩm_bdd hdom.hα_le_one hdom.hΩo ε)
  let W_minus_m : DensityQuadruple α Ωo Ωi →L[ℝ] ClosureC1Holder α Ω_m ℝ :=
    HarmonicClosureC1Holder.toClosureC1HolderCLM.comp
      ((doubleLayerMinusOnCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hΩm_open hΩm_bdd hΩm_sub).comp
        prΦi)
  let Sn_m : ClosureC1Holder α Ω_m ℝ :=
    (laplaceFundamentalSolutionClosureC1Holder hΩm_open hΩm_bdd hdom.hα_le_one
      h0_notMem).toClosureC1Holder
  let U_o_m : ℝ → ClosureC1Holder α Ω_m ℝ := fun ε ↦
    diffQuotOp ε + R_in ε (prΦo (Ψ ε)) + W_minus_m (Ψ ε) + prZ (Ψ ε) • Sn_m
  have hInSet : ∀ ε ∈ Set.Ioo (-ε_m) ε_m, ∀ t ∈ closure Ω_m, ε • t ∉ frontier Ωo :=
    fun ε hε t ht hfr ↦ by
      have h := hfr; rw [hdom.hΩo.isOpen.frontier_eq] at h
      exact h.2 (hsmul_sub ε hε (Set.smul_mem_smul_set ht))
  have hU_ana : AnalyticOnNhd ℝ U_o_m (Set.Ioo (-ε_m) ε_m) := fun ε hε ↦ by
    have hε_imp : ε ∈ Set.Ioo (-(implicitRadius hdom hζ hF hra))
        (implicitRadius hdom hζ hF hra) :=
      ⟨by linarith [hε.1, hεm.2], hε.2.trans hεm.2⟩
    have hΨ_at : AnalyticAt ℝ Ψ ε := analyticOnNhd_implicitDensities hdom hζ hF hra ε hε_imp
    have hRin_op : AnalyticAt ℝ (rescaledDoubleLayerInHarmonicOp hdom.hn_pos hΩm_open hΩm_bdd
        hdom.hα_le_one hdom.hΩo) ε :=
      analyticOnNhd_rescaledDoubleLayerInHarmonicOp hdom.hn_pos hΩm_open hΩm_bdd
        hdom.hα_le_one hdom.hΩo ε (mem_rescaledDoubleLayerInSet_iff.mpr (hInSet ε hε))
    have ht2 : AnalyticAt ℝ (fun r ↦ R_in r (prΦo (Ψ r))) ε :=
      ((HarmonicClosureC1Holder.toClosureC1HolderCLM.analyticAt _).comp (x := ε)
        (analyticAt_clm_apply hRin_op
          (((prΦo.analyticAt _).comp (x := ε) hΨ_at).congr
            (Eventually.of_forall fun _ ↦ rfl)))).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have ht3 : AnalyticAt ℝ (fun r ↦ W_minus_m (Ψ r)) ε :=
      ((W_minus_m.analyticAt _).comp (x := ε) hΨ_at).congr (Eventually.of_forall fun _ ↦ rfl)
    have ht4 : AnalyticAt ℝ (fun r ↦ prZ (Ψ r) • Sn_m) ε :=
      analyticAt_smul_fun
        (((prZ.analyticAt _).comp (x := ε) hΨ_at).congr (Eventually.of_forall fun _ ↦ rfl))
        analyticAt_const
    exact (analyticAt_add_fun
      (analyticAt_add_fun (analyticAt_add_fun (hdiffQuot_ana ε hε) ht2) ht3) ht4).congr
      (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨U_o_m, hU_ana, fun ε hε0 hε1 ↦ ?_⟩
  have hε_Ioo : ε ∈ Set.Ioo (-ε_m) ε_m := ⟨by linarith, hε1⟩
  have hcl_perf := fun (t : closure Ω_m) ↦
    smul_mem_closure_perforated_of_microscopic hΩm_sub hε0 (hsmul_sub ε hε_Ioo) t.2
  refine eq_of_continuous_of_eq_on_open hΩm_open
    ((standardOuterSol hdom hζ hF hra ε hε0 (hε1.trans hεm.2)).valHolder.continuous.comp
      ((continuous_const_smul ε |>.comp continuous_subtype_val).subtype_mk hcl_perf))
    (continuous_const.add (continuous_const.mul (U_o_m ε).valHolder.continuous))
    fun x hx ↦ ?_
  have hx_perf : ε • x ∈ perforatedDomain Ωo Ωi ε :=
    ⟨hsmul_sub ε hε_Ioo (Set.smul_mem_smul_set (subset_closure hx)),
      fun hcl ↦ hΩm_sub hx ((mem_closure_smul_iff hε0).mpr hcl)⟩
  have h_ftc : outerDirichletSol hdom fo ⟨0, subset_closure hdom.h0_mem_Ωo⟩ +
      ε * diffQuotOp ε ⟨x, subset_closure hx⟩ =
      outerDirichletSol hdom fo ⟨ε • x, subset_closure hx_perf.1⟩ := by
    have hint : IntegrableOn (fun τ : ℝ ↦ (1 : ℝ) • A_dq (τ • ε)) (Set.Ioo 0 1) volume :=
      hA_dq_ana.integrableOn_smul_comp_line hstar hf1_int hε_Ioo
    have hev_int : diffQuotOp ε ⟨x, subset_closure hx⟩ =
        ∫ τ in Set.Ioo (0 : ℝ) 1, fderiv ℝ u0 ((τ * ε) • x) x := by
      rw [← ClosureC1Holder.evalCLM_apply ⟨x, subset_closure hx⟩,
        ← (ClosureC1Holder.evalCLM ⟨x, subset_closure hx⟩).integral_comp_comm hint]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hτε : τ * ε ∈ Set.Ioo (-ε_m) ε_m := hstar ε hε_Ioo τ ⟨hτ.1.le, hτ.2.le⟩
      dsimp only [A_dq, evalIdCLM]
      rw [one_smul, ClosureC1Holder.evalCLM_apply, ContinuousLinearMap.flip_apply,
        ClosureC1Holder.compBilinearCLM_apply, ContinuousLinearMap.id_apply, hid_m_apply,
        smul_eq_mul, dilationPullback_apply hΩm_open hΩm_bdd hdom.hα_le_one hdom.hΩo.isOpen
          (analyticOnNhd_fderiv_outerDirichletSol hdom fo)
          (fun _ hw ↦ hsmul_sub (τ * ε) hτε (Set.smul_mem_smul_set hw))]
    rw [hev_int, ← integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let g_line : ℝ → ℝ := fun τ ↦ u0 ((τ * ε) • x)
    rw [show (∫ τ in (0 : ℝ)..1, ε * fderiv ℝ u0 ((τ * ε) • x) x) = g_line 1 - g_line 0 by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro τ hτ
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hτε : τ * ε ∈ Set.Ioo (-ε_m) ε_m := hstar ε hε_Ioo τ hτ
        have hu_d := (analyticOnNhd_outerDirichletSol hdom fo ((τ * ε) • x)
          (hsmul_sub (τ * ε) hτε (Set.smul_mem_smul_set (subset_closure hx)))
          ).differentiableAt.hasFDerivAt
        let L_smul : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (ε • x)
        have hL_eq : (fun s : ℝ ↦ (s * ε) • x) = L_smul :=
          funext fun s ↦ by simp [L_smul, mul_smul]
        have hsmul_d : HasFDerivAt (fun s : ℝ ↦ (s * ε) • x) L_smul τ := by
          rw [hL_eq]; exact L_smul.hasFDerivAt
        have hcomp := (hu_d.comp τ hsmul_d).hasDerivAt
        exact hcomp.congr_deriv (by simp [L_smul, u0])
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul ?_
        have hcont_fd : ContinuousOn (fun τ : ℝ ↦ fderiv ℝ u0 ((τ * ε) • x)) (Set.Icc 0 1) :=
          (analyticOnNhd_fderiv_outerDirichletSol hdom fo).continuousOn.comp
            ((continuous_id.mul continuous_const).smul continuous_const).continuousOn
            fun τ hτ ↦ hsmul_sub (τ * ε) (hstar ε hε_Ioo τ hτ)
              (Set.smul_mem_smul_set (subset_closure hx))
        exact (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn hcont_fd]
    dsimp only [g_line, u0]
    rw [one_mul, zero_mul, zero_smul, ClosureC1Holder.extZero_of_mem _ (subset_closure hx_perf.1),
      ClosureC1Holder.extZero_of_mem _ (subset_closure hdom.h0_mem_Ωo),
      HarmonicClosureC1Holder.toClosureC1Holder_apply,
      HarmonicClosureC1Holder.toClosureC1Holder_apply]
    ring
  have h_dl_scale : doubleLayerPotential hdom.hn_pos (ε • Ωi)
      (extFrontierFun (ε • Ωi) fun w ↦
        ((BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm (Ψ ε).2.1).toBoundaryC1Holder w)
      (ε • x) =
      doubleLayerPotential hdom.hn_pos Ωi
        (extFrontierFun Ωi fun w ↦ (Ψ ε).2.1.toBoundaryC1Holder w) x := by
    have hext : extFrontierFun (ε • Ωi)
        (fun w ↦
          ((BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm (Ψ ε).2.1).toBoundaryC1Holder w) =
        fun w ↦ extFrontierFun Ωi (fun z ↦ (Ψ ε).2.1.toBoundaryC1Holder z) (ε⁻¹ • w) := by
      ext w
      by_cases hw : w ∈ frontier (ε • Ωi)
      · have hwi : ε⁻¹ • w ∈ frontier Ωi := (mem_frontier_inv_smul_iff hε0).mp hw
        rw [extFrontierFun_of_mem _ hw, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
          BoundaryC1HolderZero.rescalingCLE_symm_apply, extFrontierFun_of_mem _ hwi,
          BoundaryC1HolderZero.toBoundaryC1Holder_apply]
      · have hwi : ε⁻¹ • w ∉ frontier Ωi := fun h ↦ hw ((mem_frontier_inv_smul_iff hε0).mpr h)
        rw [extFrontierFun_of_notMem _ hw, extFrontierFun_of_notMem _ hwi]
    rw [hext]
    exact doubleLayerPotential_smul_domain hdom.hn_ne_two hdom.hC1i hε0 _ x
  have h_fund_scale : ε ^ (n - 1) * (Ψ ε).2.2.1 * laplaceFundamentalSolution n (ε • x) =
      ε * ((Ψ ε).2.2.1 * laplaceFundamentalSolution n x) := by
    rw [laplaceFundamentalSolution_smul, Real.norm_of_nonneg hε0.le]
    have hpow : ε ^ (n - 1) * ε ^ (2 - (n : ℝ)) = ε := by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (by have := hdom.hn; omega : 1 ≤ n)
      rw [← Real.rpow_natCast ε (n - 1), hn1, ← Real.rpow_add hε0,
        show ((n : ℝ) - 1) + (2 - (n : ℝ)) = 1 by ring, Real.rpow_one]
    calc
      ε ^ (n - 1) * (Ψ ε).2.2.1 * (ε ^ (2 - (n : ℝ)) * laplaceFundamentalSolution n x)
        = (ε ^ (n - 1) * ε ^ (2 - (n : ℝ))) *
            ((Ψ ε).2.2.1 * laplaceFundamentalSolution n x) := by ring
      _ = ε * ((Ψ ε).2.2.1 * laplaceFundamentalSolution n x) := by rw [hpow]
  dsimp only [standardOuterSol]
  rw [HarmonicClosureC1Holder.toClosureC1Holder_apply,
    outerAnsatzOp_apply_interior hdom fo ε hε0
      ((hε1.trans hεm.2).trans (implicitRadius_lt hdom hζ hF hra)) (Ψ ε) hx_perf,
    h_dl_scale, h_fund_scale]
  dsimp only [U_o_m, R_in, W_minus_m, Sn_m, prΦo, prΦi, prZ, prR1, prR2]
  simp only [ClosureC1Holder.add_apply, ClosureC1Holder.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply,
    BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
    rescaledDoubleLayerInHarmonicOp_eq_doubleLayerPotential_comp_smul hdom.hn_pos hΩm_open
      hΩm_bdd hdom.hα_le_one hdom.hΩo (hInSet ε hε_Ioo),
    doubleLayerMinusOnCLM_apply_of_compl_closure hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hΩm_open
      hΩm_bdd hΩm_sub (Ψ ε).2.1.toBoundaryC1Holder (z := ⟨x, subset_closure hx⟩) (hΩm_sub hx),
    laplaceFundamentalSolutionClosureC1Holder_apply, smul_eq_mul]
  linarith [h_ftc]

end Theorem8_3

section NonlinearWitness

/-- Unconditional 3D genuinely nonlinear non-vacuity witness on concentric balls
`Ωo = B(0, 2), Ωi = B(0, 1) ⊆ ℝ³` (`α = 1/2`), `f^o = 0`, `ζ^i = 0`,
`F(ε, t, ζ) = ζ + ζ²`, and `G(ε, t, ζ) = 1 + ζ²`: all standing hypotheses
(`IsTransmissionDomainPair`, `HasZeroOrderMatch`, `HasC2BoundaryData`, and
`HasRealAnalyticNemytskii`) hold simultaneously, and Theorem 8.2 furnishes `ε' > 0` and a
non-trivial solution pair `(u^o_ε, u^i_ε) ≠ 0` solving `IsTransmissionSolution` for every
`ε ∈ (0, ε')`. -/
theorem exists_nonlinear_transmission_problem_witness :
    let Ωo := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2
    let Ωi := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let hdom := isTransmissionDomainPair_concentricBalls_fin3
    let fo : BoundaryC1Holder (2⁻¹ : ℝ≥0) Ωo := 0
    let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ζ ↦ ζ + ζ ^ 2
    let G : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ζ ↦ 1 + ζ ^ 2
    HasZeroOrderMatch hdom fo F 0 ∧
    HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F ∧
    HasRealAnalyticNemytskii hdom F G ∧
    ∃ (ε' : ℝ) (hε'_mem : ε' ∈ Set.Ioo 0 (criticalRadius Ωo Ωi)),
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hε' : ε < ε'),
        ∃ (uo : ClosureC1Holder (2⁻¹ : ℝ≥0) (perforatedDomain Ωo Ωi ε) ℝ)
          (ui : ClosureC1Holder (2⁻¹ : ℝ≥0) (ε • Ωi) ℝ),
          (uo, ui) ≠ 0 ∧
          IsTransmissionSolution hdom F G fo ε hε0 (hε'.trans hε'_mem.2) uo ui := by
  intro Ωo Ωi hdom fo F G
  have hu0 : outerDirichletSol hdom fo = 0 := outerDirichletSol_zero hdom
  have hζ : HasZeroOrderMatch hdom fo F 0 := by
    rw [hasZeroOrderMatch_iff, hu0, HarmonicClosureC1Holder.zero_apply]
    refine ⟨fun _ _ ↦ by norm_num [F], 1, zero_lt_one, fun _ _ ↦ ?_⟩
    exact (((hasDerivAt_id (0 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F := by
    rw [hasC2BoundaryData_iff]
    exact fun _ _ ↦ (contDiff_snd.add (contDiff_snd.pow 2)).contDiffOn
  have hra_F : HasC1HolderNemytskii (2⁻¹ : ℝ≥0) (criticalRadius Ωo Ωi) Ωi F := by
    refine ⟨fun p ↦ p.2 + BoundaryC1Holder.mulCLM p.2 p.2,
      fun p _ ↦ analyticAt_add_fun analyticAt_snd
        (((BoundaryC1Holder.mulCLM.analyticAt_bilinear (p.2, p.2)).comp (x := p)
          (analyticAt_snd.prod analyticAt_snd)).congr (Eventually.of_forall fun _ ↦ rfl)),
      fun _ _ v t ↦ ?_⟩
    rw [BoundaryC1Holder.add_apply, BoundaryC1Holder.mulCLM_apply]
    dsimp only [F]
    ring
  have hra_G : HasHolderNemytskii (2⁻¹ : ℝ≥0) (criticalRadius Ωo Ωi) Ωi G := by
    refine ⟨fun p ↦ TauCeti.HolderSpace.constL (α := (2⁻¹ : ℝ≥0)) (X := frontier Ωi) 1 +
        BoundaryC1Holder.valHolderCLM (BoundaryC1Holder.mulCLM p.2 p.2),
      fun p _ ↦ analyticAt_add_fun analyticAt_const
        (((BoundaryC1Holder.valHolderCLM.analyticAt _).comp (x := p)
          ((BoundaryC1Holder.mulCLM.analyticAt_bilinear (p.2, p.2)).comp (x := p)
            (analyticAt_snd.prod analyticAt_snd))).congr (Eventually.of_forall fun _ ↦ rfl)),
      fun _ _ v t ↦ ?_⟩
    rw [TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.constL_apply,
      TauCeti.HolderSpace.const_apply, BoundaryC1Holder.valHolderCLM_apply,
      BoundaryC1Holder.valHolder_apply, BoundaryC1Holder.mulCLM_apply]
    dsimp only [G]
    ring
  have hra : HasRealAnalyticNemytskii hdom F G := ⟨hra_F, hra_G⟩
  refine ⟨hζ, hF, hra, implicitRadius hdom hζ hF hra,
    ⟨implicitRadius_pos hdom hζ hF hra, implicitRadius_lt hdom hζ hF hra⟩,
    fun ε hε0 hε' ↦ ?_⟩
  let uo := standardOuterSol hdom hζ hF hra ε hε0 hε'
  let ui := standardInnerSol hdom hζ hF hra ε hε0
  have hsol := isTransmissionSolution_standardSol hdom hζ hF hra hε0 hε'
  refine ⟨uo, ui, fun hzero ↦ ?_, hsol⟩
  rcases Prod.mk_eq_zero.mp hzero with ⟨huo0, hui0⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_fr : e₀ ∈ frontier Ωi := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have hεe₀_fr : ε • e₀ ∈ frontier (ε • Ωi) := (mem_frontier_smul_iff hε0).mp he₀_fr
  have hnd := ((isTransmissionSolution_iff hdom F G fo ε hε0
    (hε'.trans (implicitRadius_lt hdom hζ hF hra)) uo ui).mp hsol).2.2.2.2 (ε • e₀) hεe₀_fr
  rw [huo0, hui0, ClosureC1Holder.gradHolder_zero, ClosureC1Holder.gradHolder_zero,
    TauCeti.HolderSpace.zero_apply, TauCeti.HolderSpace.zero_apply,
    _root_.zero_apply, sub_self, ClosureC1Holder.zero_apply] at hnd
  dsimp only [G] at hnd
  norm_num at hnd

end NonlinearWitness

end Papers.arxiv_2211_12533

end
