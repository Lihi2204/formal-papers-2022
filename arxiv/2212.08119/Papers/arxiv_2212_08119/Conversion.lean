module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.KernelComposition

/-!
# PDE-to-PIE Right-Hand Side Conversion and Solution Equivalence

This module converts the PDE spatial right-hand side on the generator domain $X$ into the PIE
generator $\mathcal{A}$, and proves the forward, backward, equivalence, and classical-trajectory
correspondences between PDE and PIE solutions under admissible boundary conditions.

## Main declarations

- **Generator conversion**: `pdeRHS_piState_eq_piAOp`, `pdeRHS_eq_piAOp_diffOp`.
- **Weak/a.e. solution correspondence**: `pdeSolution_to_pieSolution`,
  `regularPDESolution_to_satisfiesPIE`, `pieSolution_to_pdeSolution`,
  `pieSolution_to_regularPDESolution`, `pdeSolution_iff_pieSolution`.
- **Classical trajectory correspondence**: `classicalPIESolution_to_classicalPDESolution`,
  `classicalPDESolution_hasTDerivWithinAt`, `classicalPDESolution_to_classicalPIESolution`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section V (`\label{thm:equivalence}`, Theorem 1): equivalence between solutions of the PDE
    $\{n, \mathbf{G}_b, \mathbf{G}_p\}$ and solutions $\hat{\mathbf{x}}_f = \mathcal{D}\mathbf{x}$
    of the PIE $\{\mathcal{T}, \mathcal{A}\}$.
  - Section VI (`\label{thm:LPI_stability}`, Theorem 6): time-differentiation of $\mathcal{T}
    (\mathcal{D}\mathbf{x}(t)) = \mathbf{x}(t)$ along classical trajectories.

## Formalization notes

- Under literal Definition 4 (`IsPDESolution`), the forward PDE-to-PIE map requires
  almost-everywhere generator-domain regularity `HasPDEDomainDeriv Gb dx` (since
  $\mathrm{range}(\mathcal{T}_{\text{state}}) = X$); conversely, since $\mathcal{D}$ annihilates
  constants, reconstructing $\mathbf{x}(t) \in X$ from $\mathcal{D}\mathbf{x}$ requires
  $\mathbf{x}(t) \in X$ for all $t \ge 0$. Both conditions are explicitly characterized in
  `pdeSolution_iff_pieSolution` (see `Papers/arxiv_2212_08119/README.md`,
  `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-! ### Conversion of the PDE right-hand side to the PIE generator $\mathcal{A}$ -/

/-- Action of the PDE spatial operator on a reconstructed state
$\mathbf{x} = \mathcal{T}_{\text{state}}\hat{\mathbf{x}}$. -/
theorem pdeRHS_piState_eq_piAOp (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    pdeRHS Gp (piState a b hab Gb xf) = piAOp a b Gb Gp xf := by
  rw [pdeRHS_def, allDerivs_piState, threePIOp_comp_rdOp_eq_piAOp a b hab Gb Gp xf]

/-- Action of the PDE spatial operator on any $\mathbf{x} \in X$ under admissible boundary
conditions: $\mathcal{P}_{\{A_i\}}(\mathbf{x}_D) = \mathcal{A}(\mathcal{D}\mathbf{x})$. -/
theorem pdeRHS_eq_piAOp_diffOp (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {x : SobolevState a b n₀ n₁ n₂} (hx : inPDEDomain Gb x) :
    pdeRHS Gp x = piAOp a b Gb Gp (SobolevState.diffOp x) := by
  conv_lhs => rw [← piState_diffOp_of_mem_pdeDomain a b hab hadm hx]
  rw [pdeRHS_piState_eq_piAOp]

/-! ### Equivalence of PDE and PIE solutions -/

private lemma ae_Ici_pos : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), (0 : ℝ) < t := by
  rw [ae_iff]
  have hsub : {t : ℝ | ¬(0 : ℝ) < t} ∩ Set.Ici (0 : ℝ) ⊆ ({0} : Set ℝ) := by
    intro t ⟨hnot, hge⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hnot
    simp only [Set.mem_Ici] at hge
    simp [le_antisymm hnot hge]
  rw [Measure.restrict_apply' measurableSet_Ici]
  exact measure_mono_null hsub (measure_singleton 0)

/-- Forward PDE-to-PIE solution map: if $(\mathbf{x}, \dot{\mathbf{x}})$ solves the PDE
$\{n, \mathbf{G}_b, \mathbf{G}_p\}$ with initial condition $\mathbf{x}^0$, $\{n, \mathbf{G}_b\}$
is admissible, and $\dot{\mathbf{x}}(t)$ admits an $X$-representative $\mathbf{x}_t(t)$ almost
everywhere on $\mathbb{R}_+$, then $\mathcal{D}\mathbf{x}$ solves the PIE
$\{\mathcal{T}, \mathcal{A}\}$ with derivative $\mathcal{D}\mathbf{x}_t$ and initial condition
$\mathcal{D}\mathbf{x}^0$. -/
theorem pdeSolution_to_pieSolution (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {x0 : SobolevState a b n₀ n₁ n₂}
    {x : ℝ → SobolevState a b n₀ n₁ n₂}
    {dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)}
    (hsol : IsPDESolution Gb Gp x0 x dx)
    (dxt : ℝ → SobolevState a b n₀ n₁ n₂)
    (hdxt : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      inPDEDomain Gb (dxt t) ∧ SobolevState.toL2 (dxt t) = dx t) :
    IsPIESolution (piTOp a b Gb) (piAOp a b Gb Gp)
      (SobolevState.diffOp x0)
      (fun t ↦ SobolevState.diffOp (x t))
      (fun t ↦ SobolevState.diffOp (dxt t)) where
  ic := by simp [hsol.ic]
  ae_diff := by
    filter_upwards [hsol.ae_diff, hdxt, ae_Ici_pos] with t hdiff ⟨hdx_dom, hdx_l2⟩ ht
    rw [HasTDerivAt_iff, piTOp_diffOp a b hab hadm hdx_dom, hdx_l2]
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact piTOp_diffOp a b hab hadm (hsol.in_domain τ hτ.le)
  ae_eq := by
    filter_upwards [hsol.ae_eq, hdxt, ae_restrict_mem measurableSet_Ici] with
      t heq ⟨hdx_dom, hdx_l2⟩ ht
    rw [piTOp_diffOp a b hab hadm hdx_dom, hdx_l2, heq,
      pdeRHS_eq_piAOp_diffOp a b hab hadm Gp (hsol.in_domain t ht)]

/-- Existence-form forward PDE-to-PIE implication for regular PDE solutions. -/
theorem regularPDESolution_to_satisfiesPIE (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {x0 : SobolevState a b n₀ n₁ n₂} {x : ℝ → SobolevState a b n₀ n₁ n₂}
    (hsol : SatisfiesRegularPDE Gb Gp x0 x) :
    SatisfiesPIE (piTOp a b Gb) (piAOp a b Gb Gp)
      (SobolevState.diffOp x0) (fun t ↦ SobolevState.diffOp (x t)) := by
  classical
  rw [satisfiesRegularPDE_iff] at hsol
  rcases hsol with ⟨dx, hsol, hdom⟩
  rw [hasPDEDomainDeriv_iff] at hdom
  let dxt : ℝ → SobolevState a b n₀ n₁ n₂ := fun t ↦
    if h : ∃ d : SobolevState a b n₀ n₁ n₂, inPDEDomain Gb d ∧ SobolevState.toL2 d = dx t then
      Classical.choose h
    else 0
  have hdxt : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      inPDEDomain Gb (dxt t) ∧ SobolevState.toL2 (dxt t) = dx t := by
    filter_upwards [hdom] with t ht
    simp only [dxt, ht, ↓reduceDIte]
    exact Classical.choose_spec ht
  exact (satisfiesPIE_iff _ _ _ _).mpr
    ⟨fun t ↦ SobolevState.diffOp (dxt t),
      pdeSolution_to_pieSolution a b hab hadm Gp hsol dxt hdxt⟩

/-- Backward PIE-to-PDE solution map: if $\hat{\mathbf{x}}_f$ solves the PIE
$\{\mathcal{T}, \mathcal{A}\}$ with initial condition $\hat{\mathbf{x}}_f^0$ and
$\{n, \mathbf{G}_b\}$ is admissible, then $\mathbf{x}(t) = \mathcal{T}_{\text{state}}
\hat{\mathbf{x}}_f(t)$ solves the PDE $\{n, \mathbf{G}_b, \mathbf{G}_p\}$ with $L_2$ time
derivative $\mathcal{T}\dot{\hat{\mathbf{x}}}_f(t) \in \iota_{L_2}(X)$ and initial condition
$\mathbf{x}^0 = \mathcal{T}_{\text{state}}\hat{\mathbf{x}}_f^0 \in X$. -/
theorem pieSolution_to_pdeSolution (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {xf0 : IntervalL2 a b (nxDim n₀ n₁ n₂)}
    {xf dxf : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)}
    (hsol : IsPIESolution (piTOp a b Gb) (piAOp a b Gb Gp) xf0 xf dxf) :
    IsPDESolution Gb Gp
      (piState a b hab Gb xf0)
      (fun t ↦ piState a b hab Gb (xf t))
      (fun t ↦ SobolevState.toL2 (piState a b hab Gb (dxf t))) where
  in_domain := fun t _ ↦ piState_mem_pdeDomain a b hab hadm (xf t)
  ic := by simp [hsol.ic]
  ae_diff := by
    filter_upwards [hsol.ae_diff] with t hdiff
    have heq_fn : (fun τ ↦ SobolevState.toL2 (piState a b hab Gb (xf τ))) =
        fun τ ↦ piTOp a b Gb (xf τ) :=
      funext fun τ ↦ toL2_piState a b hab Gb (xf τ)
    rw [heq_fn, toL2_piState]
    exact (HasTDerivAt_iff ..).mp hdiff
  ae_eq := by
    filter_upwards [hsol.ae_eq] with t heq
    rw [toL2_piState, heq, pdeRHS_piState_eq_piAOp]

/-- Regular PDE existence form of the backward PIE-to-PDE solution map. -/
theorem pieSolution_to_regularPDESolution (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {xf0 : IntervalL2 a b (nxDim n₀ n₁ n₂)} {xf : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)}
    (hsol : SatisfiesPIE (piTOp a b Gb) (piAOp a b Gb Gp) xf0 xf) :
    SatisfiesRegularPDE Gb Gp (piState a b hab Gb xf0) (fun t ↦ piState a b hab Gb (xf t)) := by
  rcases (satisfiesPIE_iff _ _ _ _).mp hsol with ⟨dxf, hdxf⟩
  rw [satisfiesRegularPDE_iff]
  refine ⟨fun t ↦ SobolevState.toL2 (piState a b hab Gb (dxf t)),
    pieSolution_to_pdeSolution a b hab hadm Gp hdxf, (hasPDEDomainDeriv_iff _ _).mpr ?_⟩
  exact ae_of_all _ fun t ↦ ⟨piState a b hab Gb (dxf t),
    piState_mem_pdeDomain a b hab hadm (dxf t), rfl⟩

/-- Equivalence between PDE and PIE solutions: given admissible $\{n, \mathbf{G}_b\}$ and
$\mathbf{x}^0 \in X$, a trajectory $\mathbf{x} : \mathbb{R} \to W^n[a, b]$ is a regular PDE
solution with initial condition $\mathbf{x}^0$ if and only if $\mathbf{x}(t) \in X$ for all
$t \ge 0$ and $\mathcal{D}\mathbf{x}$ satisfies the PIE $\{\mathcal{T}, \mathcal{A}\}$ with
initial condition $\mathcal{D}\mathbf{x}^0$. -/
theorem pdeSolution_iff_pieSolution (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {x0 : SobolevState a b n₀ n₁ n₂} (hx0 : inPDEDomain Gb x0)
    {x : ℝ → SobolevState a b n₀ n₁ n₂} :
    SatisfiesRegularPDE Gb Gp x0 x ↔
      (∀ t : ℝ, 0 ≤ t → inPDEDomain Gb (x t)) ∧
      SatisfiesPIE (piTOp a b Gb) (piAOp a b Gb Gp)
        (SobolevState.diffOp x0) (fun t ↦ SobolevState.diffOp (x t)) := by
  constructor
  · intro hreg
    rw [satisfiesRegularPDE_iff] at hreg
    rcases hreg with ⟨dx, hsol, hdom⟩
    refine ⟨hsol.in_domain, regularPDESolution_to_satisfiesPIE a b hab hadm Gp ?_⟩
    rw [satisfiesRegularPDE_iff]
    exact ⟨dx, hsol, hdom⟩
  · rintro ⟨hx_dom, hpie⟩
    rcases (satisfiesPIE_iff _ _ _ _).mp hpie with ⟨dxf, hsol⟩
    have hpde := pieSolution_to_pdeSolution a b hab hadm Gp hsol
    rw [satisfiesRegularPDE_iff]
    refine ⟨fun t ↦ SobolevState.toL2 (piState a b hab Gb (dxf t)), ?_,
      (hasPDEDomainDeriv_iff _ _).mpr ?_⟩
    · refine
        { in_domain := hx_dom
          ic := by
            have h0 := hpde.ic
            rw [piState_diffOp_of_mem_pdeDomain a b hab hadm (hx_dom 0 le_rfl),
              piState_diffOp_of_mem_pdeDomain a b hab hadm hx0] at h0
            exact h0
          ae_diff := by
            filter_upwards [hpde.ae_diff, ae_Ici_pos] with t hdiff ht
            refine hdiff.congr_of_eventuallyEq ?_
            filter_upwards [eventually_gt_nhds ht] with τ hτ
            exact congrArg SobolevState.toL2
              (piState_diffOp_of_mem_pdeDomain a b hab hadm (hx_dom τ hτ.le)).symm
          ae_eq := by
            filter_upwards [hpde.ae_eq, ae_restrict_mem measurableSet_Ici] with t heq ht
            rw [piState_diffOp_of_mem_pdeDomain a b hab hadm (hx_dom t ht)] at heq
            exact heq }
    · exact ae_of_all _ fun t ↦ ⟨piState a b hab Gb (dxf t),
        piState_mem_pdeDomain a b hab hadm (dxf t), rfl⟩

/-! ### Classical trajectory correspondence -/

/-- Classical PIE-to-PDE solution map: if $(\hat{\mathbf{x}}_f, \dot{\hat{\mathbf{x}}}_f)$ is a
classical PIE solution, then $\mathcal{T}_{\text{state}}\hat{\mathbf{x}}_f$ is a classical PDE
solution with $L_2$ time derivative $\mathcal{T}\dot{\hat{\mathbf{x}}}_f$ lying everywhere in
$\iota_{L_2}(X)$. -/
theorem classicalPIESolution_to_classicalPDESolution (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {xf0 : IntervalL2 a b (nxDim n₀ n₁ n₂)}
    {xf dxf : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)}
    (hsol : IsClassicalPIESolution (piTOp a b Gb) (piAOp a b Gb Gp) xf0 xf dxf) :
    IsClassicalPDESolution Gb Gp
      (piState a b hab Gb xf0)
      (fun t ↦ piState a b hab Gb (xf t))
      (fun t ↦ SobolevState.toL2 (piState a b hab Gb (dxf t))) where
  in_domain := fun t _ ↦ piState_mem_pdeDomain a b hab hadm (xf t)
  ic := by simp [hsol.ic]
  everywhere_diff := fun t ht ↦ by
    have heq_fn : (fun τ ↦ SobolevState.toL2 (piState a b hab Gb (xf τ))) =
        fun τ ↦ piTOp a b Gb (xf τ) :=
      funext fun τ ↦ toL2_piState a b hab Gb (xf τ)
    rw [heq_fn, toL2_piState]
    exact (hasTDerivWithinAt_iff ..).mp (hsol.everywhere_diff t ht)
  everywhere_eq := fun t ht ↦ by
    rw [toL2_piState, hsol.everywhere_eq t ht, pdeRHS_piState_eq_piAOp]

/-- Classical PDE-to-PIE differentiability within $[0, \infty)$: for every classical PDE solution
$(\mathbf{x}, \dot{\mathbf{x}})$, the map $t \mapsto \mathcal{T}(\mathcal{D}\mathbf{x}(t))$ is
differentiable within $[0, \infty)$ with derivative $\dot{\mathbf{x}}(t)$ at all $t \ge 0$. -/
theorem classicalPDESolution_hasTDerivWithinAt (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {x0 : SobolevState a b n₀ n₁ n₂}
    {x : ℝ → SobolevState a b n₀ n₁ n₂}
    {dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)}
    (hsol : IsClassicalPDESolution Gb Gp x0 x dx)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ piTOp a b Gb (SobolevState.diffOp (x τ)))
      (dx t) (Set.Ici 0) t := by
  refine (hsol.everywhere_diff t ht).congr ?_ ?_
  · intro τ hτ
    exact piTOp_diffOp a b hab hadm (hsol.in_domain τ hτ)
  · exact piTOp_diffOp a b hab hadm (hsol.in_domain t ht)

/-- Classical PDE-to-PIE solution map when the $L_2$ time derivative $\dot{\mathbf{x}}(t)$ admits
an $X$-representative $\mathbf{x}_t(t)$ at every $t \ge 0$. -/
theorem classicalPDESolution_to_classicalPIESolution (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {x0 : SobolevState a b n₀ n₁ n₂}
    {x : ℝ → SobolevState a b n₀ n₁ n₂}
    {dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)}
    (hsol : IsClassicalPDESolution Gb Gp x0 x dx)
    (dxt : ℝ → SobolevState a b n₀ n₁ n₂)
    (hdxt : ∀ t : ℝ, 0 ≤ t → inPDEDomain Gb (dxt t) ∧ SobolevState.toL2 (dxt t) = dx t) :
    IsClassicalPIESolution (piTOp a b Gb) (piAOp a b Gb Gp)
      (SobolevState.diffOp x0)
      (fun t ↦ SobolevState.diffOp (x t))
      (fun t ↦ SobolevState.diffOp (dxt t)) where
  ic := by simp [hsol.ic]
  everywhere_diff := fun t ht ↦ by
    rw [hasTDerivWithinAt_iff, piTOp_diffOp a b hab hadm (hdxt t ht).1, (hdxt t ht).2]
    exact classicalPDESolution_hasTDerivWithinAt a b hab hadm Gp hsol ht
  everywhere_eq := fun t ht ↦ by
    rw [piTOp_diffOp a b hab hadm (hdxt t ht).1, (hdxt t ht).2,
      hsol.everywhere_eq t ht, pdeRHS_eq_piAOp_diffOp a b hab hadm Gp (hsol.in_domain t ht)]

end Papers.arxiv_2212_08119
