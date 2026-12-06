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

public import Papers.arxiv_2211_12533.PreliminaryIsomorphisms
public import PaperLib.Analysis.Holder.C1HolderPullback

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 5: Formulation of the Problem in Terms of Integral Equations

This module formalizes Section 5 (`\label{formulation}`) of Riccardo Molinarolo,
*Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
(`arXiv:2211.12533v1`), establishing the layer-potential ansatz bijection, second-order integral
Taylor expansions of `F` and `u^o`, and equivalence of the transmission problem `\eqref{princeq}`
with the boundary integral system `\eqref{equivsol3}`–`\eqref{equivsol2}`.

## Main declarations

* `Papers.arxiv_2211_12533.outerAnsatzOp`, `Papers.arxiv_2211_12533.innerAnsatzOp`:
  layer-potential ansatz `(U^o_ε, U^i_ε)` (`rappsol`).
* `Papers.arxiv_2211_12533.bijective_ansatzPair`: Proposition 5.1 (`rappresentsol`).
* `Papers.arxiv_2211_12533.taylorRemF`, `Papers.arxiv_2211_12533.taylor_expansion_F`:
  Lemma 5.2 (`Taylem`, `Taylem.eq1`).
* `Papers.arxiv_2211_12533.taylorRemOuterSolOp`,
  `Papers.arxiv_2211_12533.taylor_expansion_outerDirichletSol`,
  `Papers.arxiv_2211_12533.analyticOnNhd_taylorRemOuterSolOp`:
  Lemma 5.3 (`tayuo`, `tayuo.eq1`, `tayuo.eq2`).
* `Papers.arxiv_2211_12533.IsIntegralSystemSol`,
  `Papers.arxiv_2211_12533.isTransmissionSolution_ansatz_iff`:
  Proposition 5.4 (`equivsol`, `equivsol3`, `equivsol1`,
  `equivsol2`), plus `integralSystemSol_zeta_eq_integral` (`main.tex:546–550`).

## Source correspondence

* `main.tex` (`arXiv:2211.12533v1`, lines 387–551):
  Proposition 5.1 (`rappresentsol`), Lemma 5.2 (`Taylem`), Lemma 5.3
  (`tayuo`), and Proposition 5.4 (`equivsol`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12533

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section Proposition5_1

/-- Product Banach space `C^{1,α}(∂Ωo) × C^{1,α}_0(∂Ωi) × ℝ × C^{1,α}(∂Ωi)` of unknown boundary
densities `(φ^o, φ^i, ζ, ψ^i)`. -/
abbrev DensityQuadruple {n : ℕ} (α : ℝ≥0)
    (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  BoundaryC1Holder α Ωo × BoundaryC1HolderZero α Ωi × ℝ × BoundaryC1Holder α Ωi

/-- Outer layer-potential ansatz `U^o_ε[φ^o, φ^i, ζ, ψ^i]` (`\eqref{rappsol}`) in
`C^{1,α}_{harm}(\overline{Ω(ε)})`. -/
@[expose] def outerAnsatzOp {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (fo : BoundaryC1Holder α Ωo)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi)
    (q : DensityQuadruple α Ωo Ωi) :
    HarmonicClosureC1Holder α (perforatedDomain Ωo Ωi ε) :=
  HarmonicClosureC1Holder.restrictCLM (isBoundedCkHolderDomain_perforated hdom hε0 hε1).isOpen
      sdiff_subset (outerDirichletSol hdom fo) +
    ε • perforatedHarmonicRepCLM (hdom.smul_inner hε0) (closure_smul_subset_Ωo hε0 hε1)
      (ε ^ (n - 2))
      (q.1, (BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm q.2.1, q.2.2.1)

/-- Inner layer-potential ansatz `U^i_ε[φ^o, φ^i, ζ, ψ^i]` (`\eqref{rappsol}`) in
`C^{1,α}_{harm}(\overline{ε • Ωi})`. -/
@[expose] def innerAnsatzOp {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (ζi : ℝ)
    (ε : ℝ) (hε0 : 0 < ε) (q : DensityQuadruple α Ωo Ωi) :
    HarmonicClosureC1Holder α (ε • Ωi) :=
  ε • doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ (isBoundedCkHolderDomain_smul_inner hdom hε0)
      ((BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm q.2.2.2) +
    HarmonicClosureC1Holder.constCLM ζi

theorem innerAnsatzOp_def {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (ζi : ℝ)
    (ε : ℝ) (hε0 : 0 < ε) (q : DensityQuadruple α Ωo Ωi) :
    innerAnsatzOp hdom ζi ε hε0 q =
      ε • doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ (isBoundedCkHolderDomain_smul_inner hdom hε0)
          ((BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm q.2.2.2) +
        HarmonicClosureC1Holder.constCLM ζi :=
  rfl

theorem outerAnsatzOp_apply_interior {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi)
    (q : DensityQuadruple α Ωo Ωi) {z : closure (perforatedDomain Ωo Ωi ε)}
    (hz : z.1 ∈ perforatedDomain Ωo Ωi ε) :
    outerAnsatzOp hdom fo ε hε0 hε1 q z =
      outerDirichletSol hdom fo ⟨z.1, subset_closure hz.1⟩ +
        ε * doubleLayerPotential hdom.hn_pos Ωo (extFrontierFun Ωo fun w ↦ q.1 w) z.1 +
        ε * doubleLayerPotential hdom.hn_pos (ε • Ωi)
          (extFrontierFun (ε • Ωi) fun w ↦
            ((BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm q.2.1).toBoundaryC1Holder w)
          z.1 +
        ε ^ (n - 1) * q.2.2.1 * laplaceFundamentalSolution n z.1 := by
  dsimp only [outerAnsatzOp]
  rw [HarmonicClosureC1Holder.add_apply, harmonicRestrictCLM_apply_eucl,
    HarmonicClosureC1Holder.smul_apply,
    perforatedHarmonicRepCLM_apply_interior (hdom.smul_inner hε0)
      (closure_smul_subset_Ωo hε0 hε1) (ε ^ (n - 2)) _ _ _ hz, smul_eq_mul]
  have hpow : ε * (ε ^ (n - 2) * q.2.2.1 * laplaceFundamentalSolution n z.1) =
      ε ^ (n - 1) * q.2.2.1 * laplaceFundamentalSolution n z.1 := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', show n - 2 + 1 = n - 1 by have := hdom.hn; omega]
  linarith

theorem innerAnsatzOp_apply_interior {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (ζi : ℝ) (ε : ℝ) (hε0 : 0 < ε) (q : DensityQuadruple α Ωo Ωi)
    {z : closure (ε • Ωi)} (hz : z.1 ∈ ε • Ωi) :
    innerAnsatzOp hdom ζi ε hε0 q z =
      ε * doubleLayerPotential hdom.hn_pos (ε • Ωi)
        (extFrontierFun (ε • Ωi) fun w ↦
          (BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm q.2.2.2 w) z.1 + ζi := by
  dsimp only [innerAnsatzOp]
  rw [HarmonicClosureC1Holder.add_apply, HarmonicClosureC1Holder.smul_apply,
    HarmonicClosureC1Holder.constCLM_apply,
    doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁
      (isBoundedCkHolderDomain_smul_inner hdom hε0) _ hz, smul_eq_mul]

theorem doubleLayerBoundaryCLM_smul_rescaling {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (ψ : BoundaryC1Holder α Ωi) (t : frontier Ωi) :
    doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ (isBoundedCkHolderDomain_smul_inner hdom hε0)
        ((BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm ψ)
        ⟨ε • t.1, (mem_frontier_smul_iff hε0).mp t.2⟩ =
      doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψ t := by
  rw [doubleLayerBoundaryCLM_apply, doubleLayerBoundaryCLM_apply]
  have hext : extFrontierFun (ε • Ωi)
      (fun w ↦ (BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm ψ w) =
      fun w ↦ extFrontierFun Ωi (fun z ↦ ψ z) (ε⁻¹ • w) := by
    ext w
    by_cases hw : w ∈ frontier (ε • Ωi)
    · have hwi : ε⁻¹ • w ∈ frontier Ωi := (mem_frontier_inv_smul_iff hε0).mp hw
      rw [extFrontierFun_of_mem _ hw, BoundaryC1Holder.rescalingCLE_symm_apply,
        extFrontierFun_of_mem _ hwi]
    · have hwi : ε⁻¹ • w ∉ frontier Ωi := fun h ↦ hw ((mem_frontier_inv_smul_iff hε0).mpr h)
      rw [extFrontierFun_of_notMem _ hw, extFrontierFun_of_notMem _ hwi]
  rw [hext]
  exact doubleLayerBoundaryOp_smul_domain hdom.hn_ne_two hdom.hC1i hε0 _ t.1

theorem doubleLayerPlus_smul_rescaling {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (ψ : BoundaryC1Holder α Ωi) :
    doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ (isBoundedCkHolderDomain_smul_inner hdom hε0)
        ((BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm ψ) =
      (HarmonicClosureC1Holder.rescalingCLE hdom.hΩi.isOpen hε0).symm
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψ) := by
  let hΩε := isBoundedCkHolderDomain_smul_inner hdom hε0
  apply boundaryTraceCLM_injective hΩε
  ext w
  let t : frontier Ωi := ⟨ε⁻¹ • w.1, (mem_frontier_inv_smul_iff hε0).mp w.2⟩
  have hw_eq : w = ⟨ε • t.1, (mem_frontier_smul_iff hε0).mp t.2⟩ :=
    Subtype.ext (by simp [t, smul_smul, hε0.ne'])
  rw [hw_eq, HarmonicClosureC1Holder.boundaryTraceCLM_apply,
    HarmonicClosureC1Holder.boundaryTraceCLM_apply,
    doubleLayerPlusCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hΩε _
      ((mem_frontier_smul_iff hε0).mp t.2),
    HarmonicClosureC1Holder.rescalingCLE_symm_apply,
    BoundaryC1Holder.rescalingCLE_symm_apply,
    doubleLayerBoundaryCLM_smul_rescaling hdom hε0 ψ t]
  have hsub : (⟨ε⁻¹ • (ε • t.1), (mem_frontier_inv_smul_iff hε0).mp
      ((mem_frontier_smul_iff hε0).mp t.2)⟩ : frontier Ωi) = t :=
    Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hε0.ne'])
  have hsub_cl : (⟨ε⁻¹ • (ε • t.1), (mem_closure_inv_smul_iff hε0).mp
      (frontier_subset_closure ((mem_frontier_smul_iff hε0).mp t.2))⟩ : closure Ωi) =
      ⟨t.1, frontier_subset_closure t.2⟩ :=
    Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hε0.ne'])
  rw [hsub, hsub_cl,
    doubleLayerPlusCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψ t.2]

theorem smul_gradHolder_doubleLayerPlus_rescaling {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (ψ : BoundaryC1Holder α Ωi) (z : closure Ωi) :
    ε • (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁
        (isBoundedCkHolderDomain_smul_inner hdom hε0)
        ((BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm ψ)).gradHolder
        ⟨ε • z.1, (mem_closure_smul_iff hε0).mp z.2⟩ =
      (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψ).gradHolder z := by
  let uε := doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁
    (isBoundedCkHolderDomain_smul_inner hdom hε0)
    ((BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm ψ)
  have hcl_eq : ClosureC1Holder.rescalingCLE hdom.hΩi.isOpen hε0 uε.toClosureC1Holder =
      (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi ψ).toClosureC1Holder := by
    apply ClosureC1Holder.ext; intro w
    rw [ClosureC1Holder.rescalingCLE_apply, HarmonicClosureC1Holder.toClosureC1Holder_apply,
      HarmonicClosureC1Holder.toClosureC1Holder_apply]
    dsimp only [uε]
    rw [doubleLayerPlus_smul_rescaling hdom hε0 ψ,
      HarmonicClosureC1Holder.rescalingCLE_symm_apply]
    congr 1; apply Subtype.ext; simp [smul_smul, inv_mul_cancel₀ hε0.ne']
  have hgrad := congrArg (fun v : ClosureC1Holder α Ωi ℝ ↦ v.gradHolder z) hcl_eq
  rw [ClosureC1Holder.gradHolder_rescalingCLE_apply] at hgrad
  simpa only [HarmonicClosureC1Holder.gradHolder_eq] using hgrad

/-- **Proposition 5.1** (`\label{rappresentsol}` of `arXiv:2211.12533v1`):
For every `ε ∈ (0, ε₀)`, the ansatz map `(U^o_ε, U^i_ε)` is a bijection from
`C^{1,α}(∂Ωo) × C^{1,α}_0(∂Ωi) × ℝ × C^{1,α}(∂Ωi)` onto
`C^{1,α}_{harm}(\overline{Ω(ε)}) × C^{1,α}_{harm}(\overline{ε • Ωi})`. -/
theorem bijective_ansatzPair {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) (ζi : ℝ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi) :
    Function.Bijective
      (fun q : DensityQuadruple α Ωo Ωi ↦
        (outerAnsatzOp hdom fo ε hε0 hε1 q, innerAnsatzOp hdom ζi ε hε0 q)) := by
  have hρ : ε ^ (n - 2) ≠ 0 := pow_ne_zero (n - 2) hε0.ne'
  let eOut₁ : (BoundaryC1Holder α Ωo × BoundaryC1HolderZero α Ωi × ℝ) ≃L[ℝ]
      (BoundaryC1Holder α Ωo × BoundaryC1HolderZero α (ε • Ωi) × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr
      ((BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm.prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ))
  let eOut₂ := perforatedHarmonicRepCLE (hdom.smul_inner hε0)
    (closure_smul_subset_Ωo hε0 hε1) hρ
  let eOut := eOut₁.trans eOut₂
  let uoRestr := HarmonicClosureC1Holder.restrictCLM
    (isBoundedCkHolderDomain_perforated hdom hε0 hε1).isOpen sdiff_subset
    (outerDirichletSol hdom fo)
  let eIn : BoundaryC1Holder α Ωi ≃L[ℝ] HarmonicClosureC1Holder α (ε • Ωi) :=
    ((doubleLayerHalfAddCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hdom.hΩi_ext_conn).trans
      (dirichletCLE hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi)).trans
      (HarmonicClosureC1Holder.rescalingCLE hdom.hΩi.isOpen hε0).symm
  have heIn_apply : ∀ ψ : BoundaryC1Holder α Ωi,
      eIn ψ = doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁
        (isBoundedCkHolderDomain_smul_inner hdom hε0)
        ((BoundaryC1Holder.rescalingCLE hdom.hΩi hε0).symm ψ) := fun ψ ↦ by
    rw [doubleLayerPlus_smul_rescaling hdom hε0 ψ]
    dsimp only [eIn]
    simp only [ContinuousLinearEquiv.trans_apply]
    congr 1
    apply boundaryTraceCLM_injective hdom.hΩi
    rw [boundaryTraceCLM_dirichletCLE, boundaryTrace_doubleLayerPlusCLM,
      doubleLayerHalfAddCLE_apply]
  have hout_eq : ∀ q : DensityQuadruple α Ωo Ωi,
      outerAnsatzOp hdom fo ε hε0 hε1 q = uoRestr + ε • eOut (q.1, q.2.1, q.2.2.1) := fun q ↦ by
    dsimp only [outerAnsatzOp, eOut, eOut₁, eOut₂, uoRestr]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.refl_apply, perforatedHarmonicRepCLE_apply]
  have hin_eq : ∀ q : DensityQuadruple α Ωo Ωi,
      innerAnsatzOp hdom ζi ε hε0 q =
        ε • eIn q.2.2.2 + HarmonicClosureC1Holder.constCLM ζi := fun q ↦ by
    dsimp only [innerAnsatzOp]
    rw [heIn_apply]
  constructor
  · rintro ⟨φo₁, φi₁, ζ₁, ψi₁⟩ ⟨φo₂, φi₂, ζ₂, ψi₂⟩ hpair
    have h1 := Prod.mk.inj hpair
    have h1o := h1.1
    have h1i := h1.2
    rw [hout_eq, hout_eq] at h1o
    rw [hin_eq, hin_eq] at h1i
    have hout_inj : (φo₁, φi₁, ζ₁) = (φo₂, φi₂, ζ₂) :=
      eOut.injective (smul_right_injective _ hε0.ne' (add_left_cancel h1o))
    have hin_inj : ψi₁ = ψi₂ :=
      eIn.injective (smul_right_injective _ hε0.ne' (add_right_cancel h1i))
    rcases Prod.mk.inj hout_inj with ⟨rfl, hmid⟩
    rcases Prod.mk.inj hmid with ⟨rfl, rfl⟩
    subst hin_inj
    rfl
  · rintro ⟨vo, vi⟩
    let pOut := eOut.symm (ε⁻¹ • (vo - uoRestr))
    let ψi := eIn.symm (ε⁻¹ • (vi - HarmonicClosureC1Holder.constCLM ζi))
    refine ⟨(pOut.1, pOut.2.1, pOut.2.2, ψi), Prod.ext ?_ ?_⟩
    · dsimp only
      rw [hout_eq]
      dsimp only
      rw [Prod.mk.eta, eOut.apply_symm_apply, smul_inv_smul₀ hε0.ne', add_sub_cancel]
    · dsimp only
      rw [hin_eq]
      dsimp only [ψi]
      rw [eIn.apply_symm_apply, smul_inv_smul₀ hε0.ne', sub_add_cancel]

end Proposition5_1

section TaylorExpansions

/-- Second-order integral Taylor remainder `\tilde{F}(ε, t, a, b)` (`\eqref{Taylem.eq1}`). -/
def taylorRemF {n : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (a b : ℝ) : ℝ :=
  ∫ τ in Set.Ioo (0 : ℝ) 1,
    (1 - τ) * (partialEps2 F (τ * ε) t (a + τ * ε * b) +
      2 * b * partialEpsZeta F (τ * ε) t (a + τ * ε * b) +
      b ^ 2 * partialZeta2 F (τ * ε) t (a + τ * ε * b))

theorem taylorRemF_eq_intervalIntegral {n : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    taylorRemF F ε t a b =
      ∫ τ in (0 : ℝ)..1,
        (1 - τ) * (partialEps2 F (τ * ε) t (a + τ * ε * b) +
          2 * b * partialEpsZeta F (τ * ε) t (a + τ * ε * b) +
          b ^ 2 * partialZeta2 F (τ * ε) t (a + τ * ε * b)) := by
  rw [taylorRemF, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- **Lemma 5.2** (`\label{Taylem}` of `arXiv:2211.12533v1`):
Under `\eqref{F1}` (`HasC2BoundaryData`), for all `a, b ∈ ℝ`, `ε ∈ (-ε₀, ε₀)`, and `t ∈ ∂Ωi`,
`F(ε, t, a + ε b) = F(0, t, a) + ε ∂_ε F(0, t, a) + ε b ∂_ζ F(0, t, a) + ε² \tilde{F}(ε, t, a, b)`.
-/
theorem taylor_expansion_F {n : ℕ} {ε₀ : ℝ} {Ωi : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hF : HasC2BoundaryData ε₀ Ωi F)
    (a b : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (-ε₀) ε₀)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ frontier Ωi) :
    F ε t (a + ε * b) =
      F 0 t a + ε * partialEps F 0 t a + ε * b * partialZeta F 0 t a +
        ε ^ 2 * taylorRemF F ε t a b := by
  have hε₀_pos : 0 < ε₀ := by linarith [hε.1, hε.2]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀_pos⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ F p.1 t p.2
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo (-ε₀) ε₀ ×ˢ Set.univ) := hasC2BoundaryData_iff.mp hF t ht
  have hopen : IsOpen (Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  let γ : ℝ → ℝ × ℝ := fun r ↦ (r, a + r * b)
  have hγ_cd : ContDiff ℝ 2 γ :=
    contDiff_id.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const))
  let h : ℝ → ℝ := fun r ↦ F r t (a + r * b)
  have hh_cd : ContDiffOn ℝ 2 h (Set.Ioo (-ε₀) ε₀) :=
    hg_cd.comp hγ_cd.contDiffOn fun r hr ↦ ⟨hr, Set.mem_univ _⟩
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (1, b) r := fun r ↦ by
    have hd := (hasDerivAt_id r).prodMk (((hasDerivAt_id r).mul_const b).const_add a)
    rw [one_mul] at hd
    exact hd
  have hf10 : ∀ r ∈ Set.Ioo (-ε₀) ε₀, ∀ z : ℝ,
      partialEps F r t z = fderiv ℝ g (r, z) (1, 0) := fun r hr z ↦ by
    have hmem : (r, z) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ z⟩
    have hdiff := ((hg_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have hlin := (hasDerivAt_id r).prodMk (hasDerivAt_const r z)
    rw [partialEps_def]
    exact (hdiff.comp_hasDerivAt r hlin).deriv
  have hf01 : ∀ r ∈ Set.Ioo (-ε₀) ε₀, ∀ z : ℝ,
      partialZeta F r t z = fderiv ℝ g (r, z) (0, 1) := fun r hr z ↦ by
    have hmem : (r, z) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ z⟩
    have hdiff := ((hg_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have hlin := (hasDerivAt_const z r).prodMk (hasDerivAt_id z)
    rw [partialZeta_def]
    exact (hdiff.comp_hasDerivAt z hlin).deriv
  have hderiv1 : ∀ r ∈ Set.Ioo (-ε₀) ε₀,
      deriv h r = fderiv ℝ g (γ r) (1, b) := fun r hr ↦ by
    have hmem : γ r ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ _⟩
    have hdiff := ((hg_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    exact (hdiff.comp_hasDerivAt r (hγ_deriv r)).deriv
  have hderiv1_zero : deriv h 0 = partialEps F 0 t a + b * partialZeta F 0 t a := by
    rw [hderiv1 0 h0_mem]
    have hsplit : ((1 : ℝ), b) = (1, 0) + b • (0, 1) := by ext <;> simp
    have hγ0 : γ 0 = (0, a) := by simp [γ]
    rw [hγ0, hsplit, map_add, map_smul, smul_eq_mul, ← hf10 0 h0_mem a, ← hf01 0 h0_mem a]
  have hderiv2 : ∀ r ∈ Set.Ioo (-ε₀) ε₀,
      iteratedDeriv 2 h r =
        partialEps2 F r t (a + r * b) + 2 * b * partialEpsZeta F r t (a + r * b) +
          b ^ 2 * partialZeta2 F r t (a + r * b) := fun r hr ↦ by
    let z : ℝ := a + r * b
    have hmem : (r, z) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ (Set.univ : Set ℝ) := ⟨hr, Set.mem_univ z⟩
    have hg_at : ContDiffAt ℝ 2 g (r, z) := hg_cd.contDiffAt (hopen.mem_nhds hmem)
    have hG_diff : DifferentiableAt ℝ (fderiv ℝ g) (r, z) :=
      (hg_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsymm : fderiv ℝ (fderiv ℝ g) (r, z) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ g) (r, z) (1, 0) (0, 1) :=
      (hg_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have hev_pe : (fun s ↦ partialEps F s t z) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ g (s, z) (1, 0) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hf10 s hs z
    have hpe2 : partialEps2 F r t z = fderiv ℝ (fderiv ℝ g) (r, z) (1, 0) (1, 0) := by
      rw [partialEps2_def, hev_pe.deriv_eq]
      have hd1 := hG_diff.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))
      have hd2 := ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt r hd1)
      exact hd2.deriv
    have hev_pz : (fun s ↦ partialZeta F s t z) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ g (s, z) (0, 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hf01 s hs z
    have hpez : partialEpsZeta F r t z = fderiv ℝ (fderiv ℝ g) (r, z) (1, 0) (0, 1) := by
      rw [partialEpsZeta_def, hev_pz.deriv_eq]
      have hd1 := hG_diff.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))
      have hd2 := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt r hd1)
      exact hd2.deriv
    have hpz_all : (fun w ↦ partialZeta F r t w) = fun w ↦ fderiv ℝ g (r, w) (0, 1) :=
      funext fun w ↦ hf01 r hr w
    have hpz2 : partialZeta2 F r t z = fderiv ℝ (fderiv ℝ g) (r, z) (0, 1) (0, 1) := by
      rw [partialZeta2_def, hpz_all]
      have hd1 := hG_diff.hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z r).prodMk (hasDerivAt_id z))
      have hd2 := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt z hd1)
      exact hd2.deriv
    have hev_dh : deriv h =ᶠ[𝓝 r] fun s ↦ fderiv ℝ g (γ s) (1, b) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hderiv1 s hs
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev_dh.deriv_eq]
    have hd_γG := hG_diff.hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)
    have hd_all := ((ContinuousLinearMap.apply ℝ ℝ (1, b)).hasFDerivAt.comp_hasDerivAt
      r hd_γG).deriv
    change deriv (⇑(ContinuousLinearMap.apply ℝ ℝ (1, b)) ∘ fderiv ℝ g ∘ γ) r = _
    rw [hd_all]
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hsplit : ((1 : ℝ), b) = (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hsplit]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, hsymm, ← hpe2, ← hpez, ← hpz2]
    ring
  have htay := hh_cd.eq_taylor_two_add_integral_Ioo hε
  dsimp only [h] at htay
  rw [zero_mul, add_zero, hderiv1_zero, smul_eq_mul, smul_eq_mul] at htay
  have hint_eq : (∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • iteratedDeriv 2 h (τ * ε)) =
      taylorRemF F ε t a b := by
    rw [taylorRemF]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hτε : τ * ε ∈ Set.Ioo (-ε₀) ε₀ := by
      constructor <;> nlinarith [hτ.1, hτ.2, hε.1, hε.2]
    rw [smul_eq_mul, hderiv2 (τ * ε) hτε]
  rw [htay, hint_eq]
  ring

/-- Identity coordinate map `z ↦ z.1` as an element of `ClosureC1Holder α Ωi E`. -/
private def idClosureC1Holder {n : ℕ} (α : ℝ≥0) (Ωi : Set (EuclideanSpace ℝ (Fin n))) :
    ClosureC1Holder α Ωi (EuclideanSpace ℝ (Fin n)) :=
  dilationPullback α Ωi Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x) 1

private lemma idClosureC1Holder_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (z : closure Ωi) :
    idClosureC1Holder α Ωi z = z.1 := by
  dsimp only [idClosureC1Holder]
  rw [dilationPullback_apply hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one isOpen_univ
    analyticOnNhd_id (fun _ _ ↦ Set.mem_univ _) z, one_smul]

/-- Continuous linear map evaluating a `ClosureC1Holder`-valued bilinear form field `W` against
`z.1` in both arguments and restricting to `BoundaryC1Holder α Ωi`. -/
private def evalQuadBoundaryCLM {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    ClosureC1Holder α Ωi
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      BoundaryC1Holder α Ωi :=
  let E := EuclideanSpace ℝ (Fin n)
  let step1 : ClosureC1Holder α Ωi (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ClosureC1Holder α Ωi (E →L[ℝ] ℝ) :=
    (ClosureC1Holder.compBilinearCLM (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ))).flip
      (idClosureC1Holder α Ωi)
  let step2 : ClosureC1Holder α Ωi (E →L[ℝ] ℝ) →L[ℝ] ClosureC1Holder α Ωi ℝ :=
    (ClosureC1Holder.compBilinearCLM (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))).flip
      (idClosureC1Holder α Ωi)
  (BoundaryC1Holder.ofClosureC1HolderCLM hdom.hΩi).comp (step2.comp step1)

private lemma evalQuadBoundaryCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (W : ClosureC1Holder α Ωi
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (t : frontier Ωi) :
    evalQuadBoundaryCLM hdom W t = W ⟨t.1, frontier_subset_closure t.2⟩ t.1 t.1 := by
  dsimp only [evalQuadBoundaryCLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    BoundaryC1Holder.ofClosureC1HolderCLM_apply, ClosureC1Holder.compBilinearCLM_apply,
    ContinuousLinearMap.id_apply, idClosureC1Holder_apply hdom]

/-- Boundary-valued second-order integral Taylor remainder `ε ↦ \tilde{u}^o(ε, ·) ∈ C^{1,α}(∂Ωi)`
(`\eqref{tayuo.eq2}`) of Lemma 5.3. -/
def taylorRemOuterSolOp {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (fo : BoundaryC1Holder α Ωo) (ε : ℝ) :
    BoundaryC1Holder α Ωi :=
  let H₂ : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ fderiv ℝ (fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero) x
  ∫ τ in Set.Ioo (0 : ℝ) 1,
    (1 - τ) • evalQuadBoundaryCLM hdom (dilationPullback α Ωi Ωo H₂ (τ * ε))

/-- **Lemma 5.3 (Real Analyticity)** (`\label{tayuo}` of `arXiv:2211.12533v1`):
The map `ε ↦ \tilde{u}^o(ε, ·)` is real analytic from `(-ε₀, ε₀)` into `C^{1,α}(∂Ωi)`. -/
theorem analyticOnNhd_taylorRemOuterSolOp {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) :
    AnalyticOnNhd ℝ (taylorRemOuterSolOp hdom fo)
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) := by
  let H₂ := fun x ↦ fderiv ℝ (fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero) x
  have hP : AnalyticOnNhd ℝ (dilationPullback α Ωi Ωo H₂)
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :=
    (analyticOnNhd_dilationPullback hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one
      hdom.hΩo.isOpen (analyticOnNhd_fderiv2_outerDirichletSol hdom fo)).mono
      fun _ hr _ ht ↦ smul_mem_open_of_mem_Ioo hr ht
  have hA : AnalyticOnNhd ℝ (fun r ↦ evalQuadBoundaryCLM hdom (dilationPullback α Ωi Ωo H₂ r))
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :=
    fun r hr ↦ ((evalQuadBoundaryCLM hdom).analyticAt _).comp (hP r hr)
  have hstar : ∀ ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi),
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        τ • ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) :=
    fun ε hε τ hτ ↦ by
      simp only [smul_eq_mul, Set.mem_Ioo] at hε ⊢
      constructor <;> nlinarith [hε.1, hε.2, hτ.1, hτ.2]
  exact hA.setIntegral_Ioo_one_sub_smul hstar

theorem taylorRemOuterSolOp_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (t : frontier Ωi) :
    taylorRemOuterSolOp hdom fo ε t =
      ∫ τ in Set.Ioo (0 : ℝ) 1,
        (1 - τ) * fderiv ℝ (fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero)
          ((τ * ε) • t.1) t.1 t.1 := by
  let H₂ := fun x ↦ fderiv ℝ (fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero) x
  have hP : AnalyticOnNhd ℝ (dilationPullback α Ωi Ωo H₂)
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :=
    (analyticOnNhd_dilationPullback hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one
      hdom.hΩo.isOpen (analyticOnNhd_fderiv2_outerDirichletSol hdom fo)).mono
      fun _ hr _ ht ↦ smul_mem_open_of_mem_Ioo hr ht
  have hA : AnalyticOnNhd ℝ (fun r ↦ evalQuadBoundaryCLM hdom (dilationPullback α Ωi Ωo H₂ r))
      (Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :=
    fun r hr ↦ ((evalQuadBoundaryCLM hdom).analyticAt _).comp (hP r hr)
  have hstar : ∀ w ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi),
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        τ • w ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) :=
    fun w hw τ hτ ↦ by
      simp only [smul_eq_mul, Set.mem_Ioo] at hw ⊢
      constructor <;> nlinarith [hw.1, hw.2, hτ.1, hτ.2]
  have hf_int : IntegrableOn (fun τ : ℝ ↦ 1 - τ) (Set.Ioo 0 1) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mpr
      ((continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc)
  have hint : IntegrableOn
      (fun τ : ℝ ↦ (1 - τ) • evalQuadBoundaryCLM hdom (dilationPullback α Ωi Ωo H₂ (τ * ε)))
      (Set.Ioo 0 1) volume :=
    hA.integrableOn_smul_comp_line hstar hf_int hε
  rw [← BoundaryC1Holder.evalCLM_apply t, taylorRemOuterSolOp,
    ← (BoundaryC1Holder.evalCLM t).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  have hτε : τ * ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) :=
    hstar ε hε τ ⟨hτ.1.le, hτ.2.le⟩
  rw [map_smul, BoundaryC1Holder.evalCLM_apply, evalQuadBoundaryCLM_apply, smul_eq_mul,
    dilationPullback_apply hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one hdom.hΩo.isOpen
      (analyticOnNhd_fderiv2_outerDirichletSol hdom fo)
      (fun _ hw ↦ smul_mem_open_of_mem_Ioo hτε hw)]

/-- Coordinate-sum representation `\eqref{tayuo.eq2}` of `taylorRemOuterSolOp`. -/
theorem taylorRemOuterSolOp_eq_coord_sum {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (t : frontier Ωi) :
    taylorRemOuterSolOp hdom fo ε t =
      ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) *
        ∑ i : Fin n, ∑ j : Fin n, t.1 i * t.1 j *
          fderiv ℝ (fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero)
            ((τ * ε) • t.1) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  rw [taylorRemOuterSolOp_apply hdom fo hε t]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  congr 1
  let B := fderiv ℝ (fderiv ℝ (outerDirichletSol hdom fo).toClosureC1Holder.extZero) ((τ * ε) • t.1)
  have ht_sum : t.1 = ∑ i : Fin n, t.1 i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  change B t.1 t.1 = ∑ i : Fin n, ∑ j : Fin n,
    t.1 i * t.1 j * B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  conv_lhs => rw [ht_sum]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Lemma 5.3 (Taylor Expansion)** (`\label{tayuo}`, `\eqref{tayuo.eq1}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}` (`HasZeroOrderMatch`), for every `ε ∈ (-ε₀, ε₀)` and `t ∈ ∂Ωi`,
`u^o(ε t) - F(0, t, ζi) = ε (t · ∇ u^o(0)) + ε² \tilde{u}^o(ε, t)`. -/
theorem taylor_expansion_outerDirichletSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (t : frontier Ωi) :
    outerDirichletSol hdom fo
        ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩ -
      F 0 t.1 ζi =
      ε * (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 +
        ε ^ 2 * taylorRemOuterSolOp hdom fo ε t := by
  let u0 := (outerDirichletSol hdom fo).toClosureC1Holder.extZero
  let ε₀ := criticalRadius Ωo Ωi
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ :=
    ⟨neg_lt_zero.mpr (criticalRadius_pos hdom), criticalRadius_pos hdom⟩
  let g : ℝ → ℝ := fun r ↦ u0 (r • t.1)
  have hsmul_cd : ContDiff ℝ 2 (fun r : ℝ ↦ r • t.1) := contDiff_id.smul contDiff_const
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo (-ε₀) ε₀) :=
    ((analyticOnNhd_outerDirichletSol hdom fo).contDiffOn_of_completeSpace.of_le le_top).comp
      hsmul_cd.contDiffOn fun r hr ↦ smul_mem_open_of_mem_Ioo hr (frontier_subset_closure t.2)
  let L_smul : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight t.1
  have hL_eq : (fun s : ℝ ↦ s • t.1) = L_smul := funext fun s ↦ by simp [L_smul]
  have hsmul_fd : ∀ r : ℝ, HasFDerivAt (fun s : ℝ ↦ s • t.1) L_smul r :=
    fun r ↦ hL_eq ▸ L_smul.hasFDerivAt
  have hg_d1 : ∀ r ∈ Set.Ioo (-ε₀) ε₀, deriv g r = fderiv ℝ u0 (r • t.1) t.1 := fun r hr ↦ by
    have hd := (((analyticOnNhd_outerDirichletSol hdom fo _
      (smul_mem_open_of_mem_Ioo hr (frontier_subset_closure t.2))).differentiableAt
      ).hasFDerivAt.comp r (hsmul_fd r)).hasDerivAt.deriv
    change deriv (u0 ∘ fun s ↦ s • t.1) r = fderiv ℝ u0 (r • t.1) t.1
    rw [hd]
    simp [L_smul, u0]
  have hg_d2 : ∀ r ∈ Set.Ioo (-ε₀) ε₀,
      iteratedDeriv 2 g r = fderiv ℝ (fderiv ℝ u0) (r • t.1) t.1 t.1 := fun r hr ↦ by
    have hev : deriv g =ᶠ[𝓝 r] fun s ↦ fderiv ℝ u0 (s • t.1) t.1 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hg_d1 s hs
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hd1 := ((analyticOnNhd_fderiv_outerDirichletSol hdom fo _
      (smul_mem_open_of_mem_Ioo hr (frontier_subset_closure t.2))).differentiableAt
      ).hasFDerivAt.comp r (hsmul_fd r)
    have hd2 := ((ContinuousLinearMap.apply ℝ ℝ t.1).hasFDerivAt.comp r hd1).hasDerivAt.deriv
    change deriv (⇑(ContinuousLinearMap.apply ℝ ℝ t.1) ∘ fderiv ℝ u0 ∘ fun s ↦ s • t.1) r = _
    rw [hd2]
    simp [L_smul, u0]
  have htay := hg_cd.eq_taylor_two_add_integral_Ioo hε
  dsimp only [g] at htay
  rw [zero_smul, hg_d1 0 h0_mem, zero_smul,
    fderiv_outerDirichletSol_eq_gradHolder hdom fo hdom.h0_mem_Ωo, smul_eq_mul, smul_eq_mul] at htay
  have hint_eq : (∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • iteratedDeriv 2 g (τ * ε)) =
      taylorRemOuterSolOp hdom fo ε t := by
    rw [taylorRemOuterSolOp_apply hdom fo hε t]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hτε : τ * ε ∈ Set.Ioo (-ε₀) ε₀ := by
      constructor <;> nlinarith [hτ.1, hτ.2, hε.1, hε.2]
    rw [smul_eq_mul, hg_d2 (τ * ε) hτε]
  have hu_ε : u0 (ε • t.1) = outerDirichletSol hdom fo
      ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩ := by
    dsimp only [u0]
    rw [ClosureC1Holder.extZero_of_mem, HarmonicClosureC1Holder.toClosureC1Holder_apply]
  have hu_0 : u0 0 = F 0 t.1 ζi := by
    dsimp only [u0]
    rw [ClosureC1Holder.extZero_of_mem _ (subset_closure hdom.h0_mem_Ωo),
      HarmonicClosureC1Holder.toClosureC1Holder_apply,
      ((hasZeroOrderMatch_iff hdom fo F ζi).mp hζ).1 t.1 t.2]
  rw [hu_ε, hu_0, hint_eq] at htay
  linarith

end TaylorExpansions

section Proposition5_4

/-- System of integral equations `\eqref{equivsol3}`, `\eqref{equivsol1}`, and `\eqref{equivsol2}`
of Proposition 5.4 for `ε ∈ (-ε₀, ε₀)` and `(φ^o, φ^i, ζ, ψ^i)`. -/
def IsIntegralSystemSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fo : BoundaryC1Holder α Ωo) (ζi : ℝ)
    (ε : ℝ) (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (q : DensityQuadruple α Ωo Ωi) : Prop :=
  (∀ x : frontier Ωo,
    ((2 : ℝ)⁻¹ * q.1 x + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1 x) -
      ε ^ (n - 1) * (∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x.1 - ε • y)
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y) *
          extFrontierFun Ωi (fun w ↦ q.2.1 w) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi)) +
      ε ^ (n - 2) * q.2.2.1 * laplaceFundamentalSolution n x.1 = 0) ∧
  (∀ t : frontier Ωi,
    (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 +
      ε * taylorRemOuterSolOp hdom fo ε t +
      (-(2 : ℝ)⁻¹ * q.2.1 t +
        doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder t) +
      q.2.2.1 * laplaceFundamentalSolution n t.1 +
      doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
        ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩ =
      partialEps F 0 t.1 ζi +
        partialZeta F 0 t.1 ζi *
          ((2 : ℝ)⁻¹ * q.2.2.2 t +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) +
        ε * taylorRemF F ε t.1 ζi
          ((2 : ℝ)⁻¹ * q.2.2.2 t +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t)) ∧
  (∀ t : frontier Ωi,
    let ν := TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1
    (outerDirichletSol hdom fo).gradHolder
        ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩ ν +
      ε * (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).gradHolder
        ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩ ν +
      doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        q.2.1.toBoundaryC1Holder t +
      q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν -
      HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2) t =
      G ε t.1 (ε * ((2 : ℝ)⁻¹ * q.2.2.2 t +
        doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) + ζi))

theorem isIntegralSystemSol_iff {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fo : BoundaryC1Holder α Ωo) (ζi : ℝ)
    (ε : ℝ) (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi))
    (q : DensityQuadruple α Ωo Ωi) :
    IsIntegralSystemSol hdom F G fo ζi ε hε q ↔
      (∀ x : frontier Ωo,
        ((2 : ℝ)⁻¹ * q.1 x + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1 x) -
          ε ^ (n - 1) * (∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x.1 - ε • y)
              (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y) *
              extFrontierFun Ωi (fun w ↦ q.2.1 w) y
            ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi)) +
          ε ^ (n - 2) * q.2.2.1 * laplaceFundamentalSolution n x.1 = 0) ∧
      (∀ t : frontier Ωi,
        (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 +
          ε * taylorRemOuterSolOp hdom fo ε t +
          (-(2 : ℝ)⁻¹ * q.2.1 t +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder t) +
          q.2.2.1 * laplaceFundamentalSolution n t.1 +
          doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
            ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩ =
          partialEps F 0 t.1 ζi +
            partialZeta F 0 t.1 ζi *
              ((2 : ℝ)⁻¹ * q.2.2.2 t +
                doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) +
            ε * taylorRemF F ε t.1 ζi
              ((2 : ℝ)⁻¹ * q.2.2.2 t +
                doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t)) ∧
      (∀ t : frontier Ωi,
        let ν := TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1
        (outerDirichletSol hdom fo).gradHolder
            ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩
            ν +
          ε * (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).gradHolder
            ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩
            ν +
          doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
            q.2.1.toBoundaryC1Holder t +
          q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν -
          HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
            (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2) t =
          G ε t.1 (ε * ((2 : ℝ)⁻¹ * q.2.2.2 t +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) + ζi)) := by
  rw [IsIntegralSystemSol]

private lemma doubleLayerPotential_dilated_eq_smul_integral {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (φi : BoundaryC1HolderZero α Ωi)
    (x : EuclideanSpace ℝ (Fin n)) :
    doubleLayerPotential hdom.hn_pos (ε • Ωi)
        (extFrontierFun (ε • Ωi) fun w ↦
          ((BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm φi).toBoundaryC1Holder w) x =
      -ε ^ (n - 1) * ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - ε • y)
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y) * extFrontierFun Ωi (fun w ↦ φi w) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi) := by
  rw [doubleLayerPotential_def, euclideanSurfaceMeasure_smul_integral hε0 Ωi, smul_eq_mul]
  have hae : (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - ε • y)
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) (ε • y)) *
        extFrontierFun (ε • Ωi)
          (fun w ↦ ((BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm φi).toBoundaryC1Holder w)
          (ε • y)) =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ωi]
      fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - ε • y)
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y) * extFrontierFun Ωi (fun w ↦ φi w) y := by
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hyε : ε • y ∈ frontier (ε • Ωi) := (mem_frontier_smul_iff hε0).mp hy
    rw [c1OutwardNormal_smul hdom.hn_pos hdom.hC1i hε0 hy,
      extFrontierFun_of_mem _ hyε, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
      BoundaryC1HolderZero.rescalingCLE_symm_apply, extFrontierFun_of_mem _ hy]
    have hsub : (⟨ε⁻¹ • (ε • y), (mem_frontier_inv_smul_iff hε0).mp hyε⟩ : frontier Ωi) =
        ⟨y, hy⟩ := Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hε0.ne'])
    rw [hsub]
  rw [integral_congr_ae hae]
  ring

private lemma rescalingCLE_symm_toBoundaryC1Holder {n : ℕ} {α : ℝ≥0}
    {Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    {ε : ℝ} (hε0 : 0 < ε) (φi : BoundaryC1HolderZero α Ωi) :
    ((BoundaryC1HolderZero.rescalingCLE hΩi hε0).symm φi).toBoundaryC1Holder =
      (BoundaryC1Holder.rescalingCLE hΩi hε0).symm φi.toBoundaryC1Holder := by
  ext w
  rw [BoundaryC1HolderZero.toBoundaryC1Holder_apply,
    BoundaryC1HolderZero.rescalingCLE_symm_apply,
    BoundaryC1Holder.rescalingCLE_symm_apply,
    BoundaryC1HolderZero.toBoundaryC1Holder_apply]

/-- **Proposition 5.4** (`\label{equivsol}` of `arXiv:2211.12533v1`):
Under `\eqref{zetaicond}` and `\eqref{F1}`, for `ε ∈ (0, ε₀)` and `(φ^o, φ^i, ζ, ψ^i)`,
the ansatz pair `(U^o_ε[φ^o, φ^i, ζ, ψ^i], U^i_ε[φ^o, φ^i, ζ, ψ^i])` solves `\eqref{princeq}`
if and only if `(φ^o, φ^i, ζ, ψ^i)` solves `\eqref{equivsol3}`, `\eqref{equivsol1}`, and
`\eqref{equivsol2}`. -/
theorem isTransmissionSolution_ansatz_iff {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    (hζ : HasZeroOrderMatch hdom fo F ζi)
    (hF : HasC2BoundaryData (criticalRadius Ωo Ωi) Ωi F)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi)
    (q : DensityQuadruple α Ωo Ωi) :
    IsTransmissionSolution hdom F G fo ε hε0 hε1
        (outerAnsatzOp hdom fo ε hε0 hε1 q).toClosureC1Holder
        (innerAnsatzOp hdom ζi ε hε0 q).toClosureC1Holder ↔
      IsIntegralSystemSol hdom F G fo ζi ε ⟨by linarith, hε1⟩ q := by
  let hε_mem : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) := ⟨by linarith, hε1⟩
  let hΩp := isBoundedCkHolderDomain_perforated hdom hε0 hε1
  let hΩε := isBoundedCkHolderDomain_smul_inner hdom hε0
  let hcl_ε := closure_smul_subset_Ωo hε0 hε1
  let Uo := outerAnsatzOp hdom fo ε hε0 hε1 q
  let Ui := innerAnsatzOp hdom ζi ε hε0 q
  have hharm_o : HarmonicOnNhd Uo.toClosureC1Holder.extZero (perforatedDomain Ωo Ωi ε) := by
    have h := Uo.harmonicOnNhd_extZero
    rwa [hΩp.isOpen.interior_eq] at h
  have hharm_i : HarmonicOnNhd Ui.toClosureC1Holder.extZero (ε • Ωi) := by
    have h := Ui.harmonicOnNhd_extZero
    rwa [hΩε.isOpen.interior_eq] at h
  have heq1 : (∀ x (hx : x ∈ frontier Ωo),
      Uo.toClosureC1Holder
        ⟨x, frontier_subset_closure (frontier_outer_subset_perforated hdom hε0 hε1 hx)⟩ =
        fo ⟨x, hx⟩) ↔
      (∀ x : frontier Ωo,
        ((2 : ℝ)⁻¹ * q.1 x + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1 x) -
          ε ^ (n - 1) * (∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x.1 - ε • y)
              (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y) *
              extFrontierFun Ωi (fun w ↦ q.2.1 w) y
            ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi)) +
          ε ^ (n - 2) * q.2.2.1 * laplaceFundamentalSolution n x.1 = 0) := by
    constructor
    · intro h x
      have hx := h x.1 x.2
      dsimp only [Uo, outerAnsatzOp] at hx
      rw [HarmonicClosureC1Holder.toClosureC1Holder_apply, HarmonicClosureC1Holder.add_apply,
        harmonicRestrictCLM_apply_eucl, outerDirichletSol_frontier hdom fo x,
        HarmonicClosureC1Holder.smul_apply, smul_eq_mul,
        perforatedHarmonicRepCLM_apply_outer (hdom.smul_inner hε0) hcl_ε (ε ^ (n - 2)) _ _ _ x.2,
        doubleLayerPotential_dilated_eq_smul_integral hdom hε0 q.2.1 x.1] at hx
      have hzero : ε * (((2 : ℝ)⁻¹ * q.1 x +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1 x) -
          ε ^ (n - 1) * (∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x.1 - ε • y)
              (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y) *
              extFrontierFun Ωi (fun w ↦ q.2.1 w) y
            ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi)) +
          ε ^ (n - 2) * q.2.2.1 * laplaceFundamentalSolution n x.1) = 0 := by linarith
      exact (mul_eq_zero.mp hzero).resolve_left hε0.ne'
    · intro h x hx
      have h0 := h ⟨x, hx⟩
      dsimp only [Uo, outerAnsatzOp]
      rw [HarmonicClosureC1Holder.toClosureC1Holder_apply, HarmonicClosureC1Holder.add_apply,
        harmonicRestrictCLM_apply_eucl, outerDirichletSol_frontier hdom fo ⟨x, hx⟩,
        HarmonicClosureC1Holder.smul_apply, smul_eq_mul,
        perforatedHarmonicRepCLM_apply_outer (hdom.smul_inner hε0) hcl_ε (ε ^ (n - 2)) _ _ _ hx,
        doubleLayerPotential_dilated_eq_smul_integral hdom hε0 q.2.1 x]
      have hmul : ε * ((2 : ℝ)⁻¹ * q.1 ⟨x, hx⟩ +
          doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1 ⟨x, hx⟩ +
          -ε ^ (n - 1) * (∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - ε • y)
              (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y) *
              extFrontierFun Ωi (fun w ↦ q.2.1 w) y
            ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi)) +
          ε ^ (n - 2) * q.2.2.1 * laplaceFundamentalSolution n x) = 0 := by
        convert mul_zero ε using 2
        linarith
      linarith
  have hUi_frontier : ∀ t : frontier Ωi,
      Ui.toClosureC1Holder ⟨ε • t.1,
        frontier_subset_closure ((mem_frontier_smul_iff hε0).mp t.2)⟩ =
        ζi + ε * ((2 : ℝ)⁻¹ * q.2.2.2 t +
          doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) := fun t ↦ by
    dsimp only [Ui, innerAnsatzOp]
    rw [HarmonicClosureC1Holder.toClosureC1Holder_apply, HarmonicClosureC1Holder.add_apply,
      HarmonicClosureC1Holder.smul_apply, HarmonicClosureC1Holder.constCLM_apply, smul_eq_mul,
      doubleLayerPlus_smul_rescaling hdom hε0 q.2.2.2,
      HarmonicClosureC1Holder.rescalingCLE_symm_apply]
    have hsub : (⟨ε⁻¹ • (ε • t.1), (mem_closure_inv_smul_iff hε0).mp
        (frontier_subset_closure ((mem_frontier_smul_iff hε0).mp t.2))⟩ : closure Ωi) =
        ⟨t.1, frontier_subset_closure t.2⟩ :=
      Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hε0.ne'])
    rw [hsub, doubleLayerPlusCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t.2]
    ring
  have hSn_scale : ∀ t : frontier Ωi,
      ε ^ (n - 2) * q.2.2.1 * laplaceFundamentalSolution n (ε • t.1) =
        q.2.2.1 * laplaceFundamentalSolution n t.1 := fun t ↦ by
    rw [laplaceFundamentalSolution_smul, Real.norm_of_nonneg hε0.le]
    have hrp : ε ^ (n - 2) * ε ^ (2 - (n : ℝ)) = 1 := by
      have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        simpa using Nat.cast_sub (by have := hdom.hn; omega : 2 ≤ n)
      rw [← Real.rpow_natCast ε (n - 2), hn2, ← Real.rpow_add hε0,
        show (n : ℝ) - 2 + (2 - (n : ℝ)) = 0 by ring, Real.rpow_zero]
    calc
      ε ^ (n - 2) * q.2.2.1 * (ε ^ (2 - (n : ℝ)) * laplaceFundamentalSolution n t.1)
        = (ε ^ (n - 2) * ε ^ (2 - (n : ℝ))) * (q.2.2.1 * laplaceFundamentalSolution n t.1) := by
            ring
      _ = q.2.2.1 * laplaceFundamentalSolution n t.1 := by rw [hrp, one_mul]
  have hUo_inner_val : ∀ t : frontier Ωi,
      Uo.toClosureC1Holder ⟨ε • t.1, frontier_subset_closure
        (frontier_inner_subset_perforated hdom hε0 hε1 ((mem_frontier_smul_iff hε0).mp t.2))⟩ =
        outerDirichletSol hdom fo
          ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩ +
        ε * (-(2 : ℝ)⁻¹ * q.2.1 t +
          doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder t +
          doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩ +
          q.2.2.1 * laplaceFundamentalSolution n t.1) := fun t ↦ by
    have htε : ε • t.1 ∈ frontier (ε • Ωi) := (mem_frontier_smul_iff hε0).mp t.2
    have ht_Ωo : ε • t.1 ∈ Ωo := smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2)
    have hdlp : doubleLayerPotential hdom.hn_pos Ωo (extFrontierFun Ωo fun w ↦ q.1 w) (ε • t.1) =
        doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
          ⟨ε • t.1, subset_closure ht_Ωo⟩ :=
      (doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
        (z := ⟨ε • t.1, subset_closure ht_Ωo⟩) ht_Ωo).symm
    have hsub : (⟨ε⁻¹ • (ε • t.1), (mem_frontier_inv_smul_iff hε0).mp htε⟩ : frontier Ωi) = t :=
      Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hε0.ne'])
    dsimp only [Uo, outerAnsatzOp]
    rw [HarmonicClosureC1Holder.toClosureC1Holder_apply, HarmonicClosureC1Holder.add_apply,
      harmonicRestrictCLM_apply_eucl, HarmonicClosureC1Holder.smul_apply, smul_eq_mul,
      perforatedHarmonicRepCLM_apply_inner (hdom.smul_inner hε0) hcl_ε (ε ^ (n - 2)) _ _ _ htε,
      BoundaryC1HolderZero.rescalingCLE_symm_apply,
      rescalingCLE_symm_toBoundaryC1Holder hdom.hΩi hε0 q.2.1,
      doubleLayerBoundaryCLM_smul_rescaling hdom hε0 q.2.1.toBoundaryC1Holder t]
    dsimp only
    rw [hdlp, hSn_scale t, hsub]
  have heq2 : (∀ x (hx : x ∈ frontier (ε • Ωi)),
      Uo.toClosureC1Holder
        ⟨x, frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 hx)⟩ =
        F ε (ε⁻¹ • x) (Ui.toClosureC1Holder ⟨x, frontier_subset_closure hx⟩)) ↔
      (∀ t : frontier Ωi,
        (outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 +
          ε * taylorRemOuterSolOp hdom fo ε t +
          (-(2 : ℝ)⁻¹ * q.2.1 t +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder t) +
          q.2.2.1 * laplaceFundamentalSolution n t.1 +
          doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩ =
          partialEps F 0 t.1 ζi +
            partialZeta F 0 t.1 ζi *
              ((2 : ℝ)⁻¹ * q.2.2.2 t +
                doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) +
            ε * taylorRemF F ε t.1 ζi
              ((2 : ℝ)⁻¹ * q.2.2.2 t +
                doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t)) := by
    have hpt : ∀ t : frontier Ωi,
        (Uo.toClosureC1Holder ⟨ε • t.1, frontier_subset_closure
          (frontier_inner_subset_perforated hdom hε0 hε1 ((mem_frontier_smul_iff hε0).mp t.2))⟩ =
          F ε t.1 (Ui.toClosureC1Holder
            ⟨ε • t.1, frontier_subset_closure ((mem_frontier_smul_iff hε0).mp t.2)⟩)) ↔
        ((outerDirichletSol hdom fo).gradHolder ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 +
          ε * taylorRemOuterSolOp hdom fo ε t +
          (-(2 : ℝ)⁻¹ * q.2.1 t +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder t) +
          q.2.2.1 * laplaceFundamentalSolution n t.1 +
          doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩ =
          partialEps F 0 t.1 ζi +
            partialZeta F 0 t.1 ζi *
              ((2 : ℝ)⁻¹ * q.2.2.2 t +
                doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) +
            ε * taylorRemF F ε t.1 ζi
              ((2 : ℝ)⁻¹ * q.2.2.2 t +
                doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t)) := fun t ↦ by
      let b := (2 : ℝ)⁻¹ * q.2.2.2 t +
        doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t
      have htayF := taylor_expansion_F hF ζi b hε_mem t.2
      have htayU := taylor_expansion_outerDirichletSol hdom fo hζ hε_mem t
      rw [hUo_inner_val t, hUi_frontier t]
      change _ = F ε t.1 (ζi + ε * b) ↔ _
      rw [htayF]
      constructor
      · intro heq
        have hmul : ε * (((outerDirichletSol hdom fo).gradHolder
              ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 +
            ε * taylorRemOuterSolOp hdom fo ε t +
            (-(2 : ℝ)⁻¹ * q.2.1 t +
              doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
                q.2.1.toBoundaryC1Holder t) +
            q.2.2.1 * laplaceFundamentalSolution n t.1 +
            doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
              ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε_mem
                (frontier_subset_closure t.2))⟩) -
          (partialEps F 0 t.1 ζi + partialZeta F 0 t.1 ζi * b +
            ε * taylorRemF F ε t.1 ζi b)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hε0.ne')
      · intro heq
        have hmul : ε * ((outerDirichletSol hdom fo).gradHolder
              ⟨0, subset_closure hdom.h0_mem_Ωo⟩ t.1 +
            ε * taylorRemOuterSolOp hdom fo ε t +
            (-(2 : ℝ)⁻¹ * q.2.1 t +
              doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
                q.2.1.toBoundaryC1Holder t) +
            q.2.2.1 * laplaceFundamentalSolution n t.1 +
            doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
              ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε_mem
                (frontier_subset_closure t.2))⟩) =
          ε * (partialEps F 0 t.1 ζi + partialZeta F 0 t.1 ζi * b +
            ε * taylorRemF F ε t.1 ζi b) := congrArg (ε * ·) heq
        linarith
    constructor
    · intro h t
      have htε := (mem_frontier_smul_iff hε0).mp t.2
      have hx := h (ε • t.1) htε
      rw [inv_smul_smul₀ hε0.ne'] at hx
      exact (hpt t).mp hx
    · intro h x hx
      obtain ⟨y, rfl⟩ : ∃ y : EuclideanSpace ℝ (Fin n), ε • y = x :=
        ⟨ε⁻¹ • x, smul_inv_smul₀ hε0.ne' x⟩
      have hy : y ∈ frontier Ωi := (mem_frontier_smul_iff hε0).mpr hx
      rw [inv_smul_smul₀ hε0.ne']
      exact (hpt ⟨y, hy⟩).mpr (h ⟨y, hy⟩)
  have hUo_Ui_grad : ∀ t : frontier Ωi,
      let htε := (mem_frontier_smul_iff hε0).mp t.2
      let ν := TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1
      Uo.toClosureC1Holder.gradHolder
          ⟨ε • t.1, frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 htε)⟩
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) (ε • t.1)) -
        Ui.toClosureC1Holder.gradHolder ⟨ε • t.1, frontier_subset_closure htε⟩
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) (ε • t.1)) =
        (outerDirichletSol hdom fo).gradHolder
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩
            ν +
          ε * (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).gradHolder
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩
            ν +
          doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
            q.2.1.toBoundaryC1Holder t +
          q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν -
          HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
            (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2) t := fun t ↦ by
    intro htε ν
    have hnorm : TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) (ε • t.1) = ν :=
      c1OutwardNormal_smul hdom.hn_pos hdom.hC1i hε0 t.2
    rw [hnorm]
    have hUi_g : Ui.toClosureC1Holder.gradHolder ⟨ε • t.1, frontier_subset_closure htε⟩ ν =
        HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2) t := by
      dsimp only [Ui, innerAnsatzOp]
      rw [HarmonicClosureC1Holder.toClosureC1Holder_add,
        HarmonicClosureC1Holder.toClosureC1Holder_smul,
        ClosureC1Holder.gradHolder_add, ClosureC1Holder.gradHolder_smul,
        TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply,
        _root_.add_apply]
      have hc0 : (HarmonicClosureC1Holder.constCLM (α := α) (U := ε • Ωi) ζi
          ).toClosureC1Holder.gradHolder ⟨ε • t.1, frontier_subset_closure htε⟩ ν = 0 := by
        have hceq : (HarmonicClosureC1Holder.constCLM (α := α) (U := ε • Ωi) ζi).toClosureC1Holder =
            ClosureC1Holder.constCLM ζi := by
          apply ClosureC1Holder.ext; intro w; simp
        rw [hceq, ClosureC1Holder.gradHolder_constCLM, TauCeti.HolderSpace.zero_apply, zero_apply]
      rw [hc0, add_zero, ← HarmonicClosureC1Holder.gradHolder_eq,
        smul_gradHolder_doubleLayerPlus_rescaling hdom hε0 q.2.2.2
          ⟨t.1, frontier_subset_closure t.2⟩,
        HarmonicClosureC1Holder.normalDerivCLM_apply]
    have hUo_g : Uo.toClosureC1Holder.gradHolder
        ⟨ε • t.1, frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 htε)⟩ ν =
        (outerDirichletSol hdom fo).gradHolder
          ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩
          ν +
        ε * (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).gradHolder
          ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩
          ν +
        doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
          q.2.1.toBoundaryC1Holder t +
        q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν := by
      let hz_cl := frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 htε)
      dsimp only [Uo, outerAnsatzOp]
      rw [perforatedHarmonicRepCLM_apply_tuple]
      simp only [HarmonicClosureC1Holder.toClosureC1Holder_add,
        HarmonicClosureC1Holder.toClosureC1Holder_smul,
        ClosureC1Holder.gradHolder_add, ClosureC1Holder.gradHolder_smul,
        TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply,
        _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      have hr1 : (HarmonicClosureC1Holder.restrictCLM hΩp.isOpen sdiff_subset
          (outerDirichletSol hdom fo)).toClosureC1Holder.gradHolder ⟨ε • t.1, hz_cl⟩ ν =
          (outerDirichletSol hdom fo).gradHolder
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩
            ν := by
        rw [← HarmonicClosureC1Holder.gradHolder_eq,
          gradHolder_harmonicRestrictCLM_apply hΩp.isOpen sdiff_subset]
      have hr2 : (HarmonicClosureC1Holder.restrictCLM hΩp.isOpen sdiff_subset
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1)
          ).toClosureC1Holder.gradHolder ⟨ε • t.1, hz_cl⟩ ν =
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).gradHolder
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩
            ν := by
        rw [← HarmonicClosureC1Holder.gradHolder_eq,
          gradHolder_harmonicRestrictCLM_apply hΩp.isOpen sdiff_subset]
      have hr3 : ε * (doubleLayerMinusOnCLM hdom.hn hdom.hα₀ hdom.hα₁ hΩε hΩp.isOpen hΩp.isBounded
            (fun _ hx ↦ hx.2)
            ((BoundaryC1HolderZero.rescalingCLE hdom.hΩi hε0).symm q.2.1).toBoundaryC1Holder
            ).toClosureC1Holder.gradHolder ⟨ε • t.1, hz_cl⟩ ν =
          doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
            q.2.1.toBoundaryC1Holder t := by
        rw [← HarmonicClosureC1Holder.gradHolder_eq, ← hnorm,
          gradHolder_doubleLayerMinusOnCLM_normal hdom.hn hdom.hα₀ hdom.hα₁ hΩε hΩp.isOpen
            hΩp.isBounded (fun _ hx ↦ hx.2) _ ⟨ε • t.1, htε⟩ hz_cl,
          HarmonicClosureC1Holder.normalDerivCLM_apply, hnorm,
          rescalingCLE_symm_toBoundaryC1Holder hdom.hΩi hε0 q.2.1,
          ← smul_eq_mul, ← _root_.smul_apply, Subtype.coe_mk,
          smul_gradHolder_doubleLayerPlus_rescaling hdom hε0 q.2.1.toBoundaryC1Holder
            ⟨t.1, frontier_subset_closure t.2⟩,
          doubleLayerMinusNormalDerivCLM_apply, HarmonicClosureC1Holder.normalDerivCLM_apply]
      have hr4 : ε * ((q.2.2.1 * ε ^ (n - 2)) *
          (laplaceFundamentalSolutionClosureC1Holder hΩp.isOpen hΩp.isBounded hdom.hα_le_one
            (notMem_closure_sdiff_of_mem (hdom.smul_inner hε0) hcl_ε)
            ).toClosureC1Holder.gradHolder ⟨ε • t.1, hz_cl⟩ ν) =
          q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν := by
        rw [← HarmonicClosureC1Holder.gradHolder_eq,
          gradHolder_laplaceFundamentalSolutionClosureC1Holder_apply hΩp.isOpen hΩp.isBounded
            hdom.hα_le_one (notMem_closure_sdiff_of_mem (hdom.smul_inner hε0) hcl_ε)
            ⟨ε • t.1, hz_cl⟩,
          fderiv_laplaceFundamentalSolution_smul hdom.hn_ne_two hε0 t.1,
          _root_.smul_apply, smul_eq_mul]
        have hrp : ε * ε ^ (n - 2) * ε ^ (1 - (n : ℝ)) = 1 := by
          have hpow : ε * ε ^ (n - 2) = ε ^ (n - 1) := by
            rw [← pow_succ', show n - 2 + 1 = n - 1 by have := hdom.hn; omega]
          have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            simpa using Nat.cast_sub (by have := hdom.hn; omega : 1 ≤ n)
          rw [hpow, ← Real.rpow_natCast ε (n - 1), hn1, ← Real.rpow_add hε0,
            show (n : ℝ) - 1 + (1 - (n : ℝ)) = 0 by ring, Real.rpow_zero]
        calc
          ε * (q.2.2.1 * ε ^ (n - 2) *
              (ε ^ (1 - (n : ℝ)) * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν))
            = (ε * ε ^ (n - 2) * ε ^ (1 - (n : ℝ))) *
                (q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν) := by ring
          _ = q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν := by rw [hrp, one_mul]
      rw [hr1, hr2]
      linarith [hr3, hr4]
    rw [hUo_g, hUi_g]
  have heq3 : (∀ x (hx : x ∈ frontier (ε • Ωi)),
      Uo.toClosureC1Holder.gradHolder
          ⟨x, frontier_subset_closure (frontier_inner_subset_perforated hdom hε0 hε1 hx)⟩
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) x) -
        Ui.toClosureC1Holder.gradHolder ⟨x, frontier_subset_closure hx⟩
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (ε • Ωi) x) =
        G ε (ε⁻¹ • x) (Ui.toClosureC1Holder ⟨x, frontier_subset_closure hx⟩)) ↔
      (∀ t : frontier Ωi,
        let ν := TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1
        (outerDirichletSol hdom fo).gradHolder
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩
            ν +
          ε * (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).gradHolder
            ⟨ε • t.1,
            subset_closure (smul_mem_open_of_mem_Ioo hε_mem (frontier_subset_closure t.2))⟩
            ν +
          doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
            q.2.1.toBoundaryC1Holder t +
          q.2.2.1 * fderiv ℝ (laplaceFundamentalSolution n) t.1 ν -
          HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
            (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2) t =
          G ε t.1 (ε * ((2 : ℝ)⁻¹ * q.2.2.2 t +
            doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) + ζi)) := by
    constructor
    · intro h t
      have htε := (mem_frontier_smul_iff hε0).mp t.2
      have hx := h (ε • t.1) htε
      have hg := hUo_Ui_grad t
      dsimp only at hg ⊢
      rw [inv_smul_smul₀ hε0.ne', hg, hUi_frontier t, add_comm ζi] at hx
      exact hx
    · intro h x hx
      obtain ⟨y, rfl⟩ : ∃ y : EuclideanSpace ℝ (Fin n), ε • y = x :=
        ⟨ε⁻¹ • x, smul_inv_smul₀ hε0.ne' x⟩
      have hy : y ∈ frontier Ωi := (mem_frontier_smul_iff hε0).mpr hx
      let t : frontier Ωi := ⟨y, hy⟩
      rw [inv_smul_smul₀ hε0.ne']
      have hp := h t
      dsimp only at hp
      have hg := hUo_Ui_grad t
      dsimp only at hg
      rw [← hg, ← add_comm ζi, ← hUi_frontier t] at hp
      exact hp
  exact (isTransmissionSolution_iff ..).trans
    (Iff.trans
      ⟨fun ⟨_, _, h1, h2, h3⟩ ↦ ⟨heq1.mp h1, heq2.mp h2, heq3.mp h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨hharm_o, hharm_i, heq1.mpr h1, heq2.mpr h2, heq3.mpr h3⟩⟩
      (isIntegralSystemSol_iff ..).symm)

private lemma harmonicOnNhd_dilationPullback_outerDirichletSol {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (fo : BoundaryC1Holder α Ωo) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi)) :
    HarmonicOnNhd (dilationPullback α Ωi Ωo
      (outerDirichletSol hdom fo).toClosureC1Holder.extZero ε).extZero (interior Ωi) :=
  fun x hx ↦ by
    have hx' : x ∈ Ωi := hdom.hΩi.isOpen.interior_eq ▸ hx
    have hev : (dilationPullback α Ωi Ωo
        (outerDirichletSol hdom fo).toClosureC1Holder.extZero ε).extZero =ᶠ[𝓝 x]
        fun y ↦ (outerDirichletSol hdom fo).toClosureC1Holder.extZero (ε • y) := by
      filter_upwards [hdom.hΩi.isOpen.mem_nhds hx'] with y hy
      rw [ClosureC1Holder.extZero_of_mem _ (subset_closure hy),
        dilationPullback_apply hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one
          hdom.hΩo.isOpen (analyticOnNhd_outerDirichletSol hdom fo)
          (fun _ hw ↦ smul_mem_open_of_mem_Ioo hε hw)]
    have hharm := harmonicOnNhd_outerDirichletSol hdom fo (ε • x)
      (smul_mem_open_of_mem_Ioo hε (subset_closure hx'))
    refine (harmonicAt_congr_nhds hev.symm).mp ⟨hharm.1.comp x (contDiffAt_id.const_smul ε), ?_⟩
    filter_upwards [(continuous_const_smul ε).continuousAt.preimage_mem_nhds hharm.2] with y hy
    have hy' : Laplacian.laplacian
        (outerDirichletSol hdom fo).toClosureC1Holder.extZero (ε • y) = 0 := hy
    rw [TauCeti.laplacian_comp_smul_right]
    dsimp only
    rw [hy', smul_zero, Pi.zero_apply]

/-- Boundary-integral identity `ζ = ∫_{∂Ωi} G(ε, t, ε(1/2 I + W_{∂Ωi})[ψ^i](t) + ζi) dσ_t`
(`main.tex:546–550`) for `ε ∈ (0, ε₀)`, obtained by integrating `\eqref{equivsol2}` over `∂Ωi`. -/
theorem integralSystemSol_zeta_eq_integral {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {fo : BoundaryC1Holder α Ωo} {ζi : ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < criticalRadius Ωo Ωi)
    {q : DensityQuadruple α Ωo Ωi}
    (hsol : IsIntegralSystemSol hdom F G fo ζi ε ⟨by linarith, hε1⟩ q)
    (hG : ∃ gH : TauCeti.HolderSpace α (frontier Ωi) ℝ, ∀ t : frontier Ωi,
      gH t = G ε t.1 (ε * ((2 : ℝ)⁻¹ * q.2.2.2 t +
        doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) + ζi)) :
    q.2.2.1 =
      ∫ y, extFrontierFun Ωi (fun t ↦ G ε t.1 (ε * ((2 : ℝ)⁻¹ * q.2.2.2 t +
          doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) + ζi)) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi) := by
  have hε : ε ∈ Set.Ioo (-(criticalRadius Ωo Ωi)) (criticalRadius Ωo Ωi) := ⟨by linarith, hε1⟩
  obtain ⟨gH, hgH⟩ := hG
  let hbInt := holderBoundaryIntegralCLM (α := α) hdom.hfin_i
  let uo_dil := rescaledDoubleLayerInHarmonicOp (α₂ := α) hdom.hn_pos hdom.hΩi.isOpen
    hdom.hΩi.isBounded hdom.hα_le_one hdom.hΩo ε q.1
  let u0_dil : HarmonicClosureC1Holder α Ωi :=
    HarmonicClosureC1Holder.mkOfHarmonic
      (dilationPullback α Ωi Ωo (outerDirichletSol hdom fo).toClosureC1Holder.extZero ε)
      (harmonicOnNhd_dilationPullback_outerDirichletSol hdom fo hε)
  have h1 : hbInt (HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi u0_dil) = 0 := by
    rw [holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i _
      (g := extFrontierFun Ωi fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi u0_dil w)
      fun z ↦ extFrontierFun_of_mem _ z.2]
    exact integral_normalDeriv_eq_zero_of_harmonic hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi u0_dil
  have h2 : hbInt (HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi uo_dil) = 0 := by
    rw [holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i _
      (g := extFrontierFun Ωi fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi uo_dil w)
      fun z ↦ extFrontierFun_of_mem _ z.2]
    exact integral_normalDeriv_eq_zero_of_harmonic hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi uo_dil
  have h3 : hbInt (doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      q.2.1.toBoundaryC1Holder) = 0 := by
    rw [doubleLayerMinusNormalDerivCLM_eq_normalDeriv_plus, ContinuousLinearMap.comp_apply,
      holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i _
        (g := extFrontierFun Ωi fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.1.toBoundaryC1Holder) w)
        fun z ↦ extFrontierFun_of_mem _ z.2]
    exact integral_normalDeriv_eq_zero_of_harmonic hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi _
  have h4 : hbInt (HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
      (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2)) = 0 := by
    rw [holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i _
      (g := extFrontierFun Ωi fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2) w)
      fun z ↦ extFrontierFun_of_mem _ z.2]
    exact integral_normalDeriv_eq_zero_of_harmonic hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi _
  let snND := laplaceFundamentalSolutionNormalDerivHolder hdom.hΩi hdom.h0_notMem_frontier_Ωi
  have h5 : hbInt snND = 1 := by
    rw [holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i snND
      (g := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) y
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y))
      fun z ↦ (laplaceFundamentalSolutionNormalDerivHolder_apply hdom.hΩi
        hdom.h0_notMem_frontier_Ωi z).symm]
    exact integral_normalDeriv_laplaceFundamentalSolution_eq_one hdom.hn hdom.hα₀ hdom.hα₁
      hdom.hΩi hdom.h0_mem_Ωi
  have heq_holder : ε • gH =
      HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi u0_dil +
      ε • HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi uo_dil +
      ε • doubleLayerMinusNormalDerivCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        q.2.1.toBoundaryC1Holder +
      (ε * q.2.2.1) • snND -
      ε • HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2) := by
    ext t
    have hnd_u0 : HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi u0_dil t =
        ε * (outerDirichletSol hdom fo).gradHolder
          ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1) := by
      rw [HarmonicClosureC1Holder.normalDerivCLM_apply, HarmonicClosureC1Holder.gradHolder_eq]
      dsimp only [u0_dil]
      rw [HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic,
        gradHolder_dilationPullback_apply hdom.hΩi.isOpen hdom.hΩi.isBounded hdom.hα_le_one
          hdom.hΩo.isOpen (analyticOnNhd_outerDirichletSol hdom fo)
          (fun _ hw ↦ smul_mem_open_of_mem_Ioo hε hw),
        _root_.smul_apply, smul_eq_mul,
        fderiv_outerDirichletSol_eq_gradHolder hdom fo
          (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))]
    have hnd_uo : HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi uo_dil t =
        ε * (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).gradHolder
          ⟨ε • t.1, subset_closure (smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2))⟩
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi t.1) := by
      rw [HarmonicClosureC1Holder.normalDerivCLM_apply]
      dsimp only [uo_dil]
      rw [gradHolder_rescaledDoubleLayerInHarmonicOp_eq hdom.hn_pos hdom.hΩi.isOpen
          hdom.hΩi.isBounded hdom.hα_le_one hdom.hΩo
          (mem_rescaledDoubleLayerInSet_iff.mp (rescaledIn_mem_of_mem_Ioo hdom hε)) q.1,
        _root_.smul_apply, smul_eq_mul]
      congr 1
      have hmem_o := smul_mem_open_of_mem_Ioo hε (frontier_subset_closure t.2)
      rw [HarmonicClosureC1Holder.gradHolder_eq]
      exact (ClosureC1Holder.hasFDerivAt_interior hdom.hΩo.isOpen
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1).toClosureC1Holder hmem_o
        fun x hx ↦ ((HarmonicClosureC1Holder.toClosureC1Holder_apply _
          ⟨x, subset_closure hx⟩).trans
          (doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo q.1
            hx)).symm).fderiv.symm ▸ rfl
    have hs3 := hsol.2.2 t
    dsimp only at hs3
    simp only [TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.sub_apply,
      TauCeti.HolderSpace.smul_apply, hgH t, hnd_u0, hnd_uo, smul_eq_mul]
    dsimp only [snND]
    rw [laplaceFundamentalSolutionNormalDerivHolder_apply, ← hs3]
    ring
  have hb_apply := congrArg hbInt heq_holder
  simp only [map_smul, map_sub, map_add, h1, h2, h3, h4, h5, smul_eq_mul] at hb_apply
  have hval : q.2.2.1 = hbInt gH := mul_left_cancel₀ hε0.ne' (by linarith)
  rw [hval, holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i gH
    (g := extFrontierFun Ωi fun t ↦ G ε t.1 (ε * ((2 : ℝ)⁻¹ * q.2.2.2 t +
      doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi q.2.2.2 t) + ζi))
    fun t ↦ by rw [extFrontierFun_of_mem _ t.2, hgH t]]

end Proposition5_4

end Papers.arxiv_2211_12533

end
