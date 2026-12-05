module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusen Meng, Hongyinping Feng, "Boundary
   stabilization and observation of a multi-dimensional unstable heat equation",
   arXiv:2203.12847, https://arxiv.org/abs/2203.12847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12847.SpectralTruncation

import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Full State Feedback Design via Dynamic Actuator Compensation

This module formalizes Section 3 of Yusen Meng and Hongyinping Feng, *"Boundary Stabilization and
Observation of a Multi-dimensional Unstable Heat Equation"*
(`unstable_heat.tex`, `arXiv:2203.12847`):

1. **Actuator input operator $B_v$ and Sylvester operator $S$**:
   Defines $B_v \in \mathcal{L}(\mathbb{R}^N, U)$ by $B_v c = \sum_{j=0}^{N-1} c_j B^* \phi_j$
   and $S = -R_{-\alpha-\mu} \in \mathcal{L}(U, H)$ for $-\alpha - \mu \notin \sigma(A)$, proves
   that $S$ solves the Sylvester equation
   $(\tilde{A} + \mu) S + \alpha S = B$ in $V'$, and establishes
   $S B_v c = -\sum_{i=0}^{N-1} c_i P_{\phi_i}(-\alpha-\mu)$.
2. **Closed-loop operator $\mathcal{A}$ and upper-triangular shear decoupling $\mathbb{S}$
   (–)**:
   Defines the state-feedback vector $K \in \mathcal{L}(H, \mathbb{R}^N)$,
   the closed-loop operator $\mathcal{A}$ on $D(\mathcal{A}) = \{(w, v) \in V \times U :
   w + S v \in D(A)\}$, and the shear transformation $\mathbb{S}(f, g) = (f + S g, g)$, proving
   $\mathbb{S} \mathcal{A} \mathbb{S}^{-1} = \mathcal{A}_{\mathbb{S}}$
   where $\mathcal{A}_{\mathbb{S}}(f, g) = ((A + \mu - S B_v K) f, -B_v K f - \alpha g)$.
3. **Exponential stability of the closed-loop system**:
   Combines Lemma 2.2 (`closedLoopHeatSemigroup_exp_stable`), lower block-triangular semigroup
   stability (`lowerBlockSemigroup_exists_hasGrowthBound`), and similarity transport to construct
   the exponentially stable closed-loop $C_0$-semigroup on $H \times U$ and unique exponentially
   decaying mild and classical solutions.

## Main declarations

- `MixedLaplacianControlSystem.actuatorInputOp`, `MixedLaplacianControlSystem.sylvesterOp`.
- `MixedLaplacianControlSystem.sylvesterOp_solves_sylvester`,
  `MixedLaplacianControlSystem.sylvesterOp_comp_actuatorInputOp` (Lemma 3.1, ).
- `MixedLaplacianControlSystem.feedbackVectorOp`,
  `MixedLaplacianControlSystem.stateFeedbackShearEquiv`,
  `MixedLaplacianControlSystem.closedLoopPlantAction`,
  `MixedLaplacianControlSystem.decoupledClosedLoopAction`,
  `MixedLaplacianControlSystem.stateFeedback_similarity`.
- `MixedLaplacianControlSystem.stateFeedback_exp_stable`,
  `MixedLaplacianControlSystem.stateFeedback_existsUnique_mildSolution_and_exp_decay`
  (Theorem 3.2, ).

## Source correspondence

Corresponds to Section 3 (, lines 516–785) of
`unstable_heat.tex` (`arXiv:2203.12847`).

## Formalization Notes

In `unstable_heat.tex` (`arXiv:2203.12847`, Section 3):
- Eq.  (lines 743–748) writes $D(\mathcal{A}) = D(A) \times L^2(\Gamma_1)$ and
  $(A + \mu) w + B v$, whereas $B v = -\tilde{A}\Upsilon v \in V' \setminus H$ when $v \neq 0$;
  the genuine domain is $D(\mathcal{A}) = \mathbb{S}^{-1}(D(A) \times U) = \{(w, v) \in V \times U :
  w + S v \in D(A)\}$ with
  $(\tilde{A} + \mu) w + B v = A(w + S v) + \mu(w + S v) + \alpha S v \in H$.
- Eq.  (lines 768–773) writes $+B_v K$ in the $(2,1)$ entry of
  $\mathcal{A}_{\mathbb{S}} = \mathbb{S}\mathcal{A}\mathbb{S}^{-1}$, whereas the exact
  conjugation has $-B_v K$. Both are proved in `stateFeedback_similarity` (and counterexamples
  are recorded in `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2203_12847

namespace MixedLaplacianControlSystem

section ActuatorAndSylvester

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (sys : MixedLaplacianControlSystem H U)

/-- Convert the non-resonance condition `α + μ + λ_k ≠ 0` into
`θ ≠ λ_k` for `θ = -α - μ`. -/
lemma neg_add_eigval_ne_of_add_add_ne_zero {α μ : ℝ}
    (hθ : ∀ k : ℕ, α + μ + sys.eigval k ≠ 0) (k : ℕ) :
    -α - μ ≠ sys.eigval k := by
  intro heq
  apply hθ k
  linarith

/-- The finite-dimensional actuator input operator $B_v \in \mathcal{L}(\mathbb{R}^N, U)$
defined by $B_v c = \sum_{j=0}^{N-1} c_j B^* \phi_j$. -/
def actuatorInputOp (N : ℕ) : (Fin N → ℝ) →L[ℝ] U :=
  ∑ j : Fin N,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).smulRight
      (sys.boundaryTracePhi j)

@[simp]
lemma actuatorInputOp_apply (N : ℕ) (c : Fin N → ℝ) :
    sys.actuatorInputOp N c = ∑ j : Fin N, c j • sys.boundaryTracePhi j := by
  simp [actuatorInputOp]

/-- The Sylvester operator $S = -R_{-\alpha-\mu} \in \mathcal{L}(U, H)$
solving $(\tilde{A} + \mu) S + \alpha S = B$ under $-\alpha - \mu \notin \sigma(A)$. -/
def sylvesterOp {α μ : ℝ} (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) : U →L[ℝ] H :=
  -(sys.resolventBoundaryOp hθ)

@[simp]
lemma sylvesterOp_apply {α μ : ℝ} (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (g : U) :
    sys.sylvesterOp hθ g = -sys.resolventBoundaryOp hθ g := rfl

/-- Regularity decomposition of $S g$: for every $g \in U$,
$S g + \Upsilon g \in D(A) = \mathbb{H}^1$ and $S g \in V = \mathbb{H}^{1/2}$. -/
theorem sylvesterOp_add_neumannMap_mem_dom {α μ : ℝ}
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (g : U) :
    ∃ hdom : sys.φ.MemHilbertScale sys.posEigval 1
        (sys.sylvesterOp hθ g + (sys.neumannMap g).val),
      sys.opA ⟨sys.sylvesterOp hθ g + (sys.neumannMap g).val, hdom⟩ +
          (α + μ) • (sys.sylvesterOp hθ g + (sys.neumannMap g).val) =
        (α + μ) • (sys.neumannMap g).val := by
  obtain ⟨hmem, heq⟩ := sys.resolventBoundaryOp_sub_neumannMap_mem_dom hθ g
  have hneg_eq : sys.sylvesterOp hθ g + (sys.neumannMap g).val =
      -(sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val) := by
    rw [sylvesterOp_apply]; abel
  have hdom : sys.φ.MemHilbertScale sys.posEigval 1
      (sys.sylvesterOp hθ g + (sys.neumannMap g).val) := by
    rw [hneg_eq]
    exact (sys.φ.hilbertScaleSubmodule sys.posEigval 1).neg_mem hmem
  refine ⟨hdom, ?_⟩
  have hsub_eq : (⟨sys.sylvesterOp hθ g + (sys.neumannMap g).val, hdom⟩ : sys.DomainSpace) =
      -⟨sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val, hmem⟩ := by
    ext
    exact hneg_eq
  rw [hsub_eq, map_neg, hneg_eq, smul_neg]
  have hlin : (-α - μ) • (sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val) =
      -((α + μ) • (sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val)) := by
    rw [← neg_smul]; congr 1; ring
  have hlin2 : (-α - μ) • (sys.neumannMap g).val = -((α + μ) • (sys.neumannMap g).val) := by
    rw [← neg_smul]; congr 1; ring
  rw [hlin, hlin2] at heq
  calc -(sys.opA ⟨sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val, hmem⟩) +
          -((α + μ) • (sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val))
      = -(sys.opA ⟨sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val, hmem⟩ -
          -((α + μ) • (sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val))) := by abel
    _ = -(-((α + μ) • (sys.neumannMap g).val)) := by rw [heq]
    _ = (α + μ) • (sys.neumannMap g).val := neg_neg _

/-- **Lemma 3.1, Part 1 (, Sylvester equation )**:
Under $-\alpha - \mu \notin \sigma(A)$, for every $g \in U$, $S g \in V$ and
$(\tilde{A} + \mu) S g + \alpha S g = B g$ in $V' = \mathbb{H}^{-1/2}$. -/
theorem sylvesterOp_solves_sylvester {α μ : ℝ}
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (g : U) :
    ∃ hmemV : sys.φ.MemHilbertScale sys.posEigval (1 / 2) (sys.sylvesterOp hθ g),
      sys.tildeA ⟨sys.sylvesterOp hθ g, hmemV⟩ +
          sys.stateToDual ((μ + α) • sys.sylvesterOp hθ g) =
        sys.boundaryInputB g := by
  obtain ⟨hdom, heqA⟩ := sys.sylvesterOp_add_neumannMap_mem_dom hθ g
  have hV_sum : sys.φ.MemHilbertScale sys.posEigval (1 / 2)
      (sys.sylvesterOp hθ g + (sys.neumannMap g).val) :=
    (sys.domToEnergy ⟨sys.sylvesterOp hθ g + (sys.neumannMap g).val, hdom⟩).mem
  have hmemV : sys.φ.MemHilbertScale sys.posEigval (1 / 2) (sys.sylvesterOp hθ g) := by
    have hsub : sys.sylvesterOp hθ g =
        (sys.sylvesterOp hθ g + (sys.neumannMap g).val) - (sys.neumannMap g).val := by abel
    rw [hsub]
    exact (sys.φ.hilbertScaleSubmodule sys.posEigval (1 / 2)).sub_mem hV_sum
      (sys.neumannMap g).mem
  refine ⟨hmemV, ?_⟩
  have hdom_el : sys.domToEnergy ⟨sys.sylvesterOp hθ g + (sys.neumannMap g).val, hdom⟩ =
      (⟨sys.sylvesterOp hθ g, hmemV⟩ : sys.EnergySpace) +
        (⟨(sys.neumannMap g).val, (sys.neumannMap g).mem⟩ : sys.EnergySpace) := by
    ext
    rfl
  have htilde := sys.tildeA_domToEnergy ⟨sys.sylvesterOp hθ g + (sys.neumannMap g).val, hdom⟩
  rw [hdom_el, map_add] at htilde
  have hopA : sys.opA ⟨sys.sylvesterOp hθ g + (sys.neumannMap g).val, hdom⟩ =
      -((μ + α) • sys.sylvesterOp hθ g) := by
    have h1 : sys.opA ⟨sys.sylvesterOp hθ g + (sys.neumannMap g).val, hdom⟩ +
        (α + μ) • sys.sylvesterOp hθ g + (α + μ) • (sys.neumannMap g).val =
        (α + μ) • (sys.neumannMap g).val := by
      simpa [smul_add, add_assoc] using heqA
    have h2 : sys.opA ⟨sys.sylvesterOp hθ g + (sys.neumannMap g).val, hdom⟩ =
        -((α + μ) • sys.sylvesterOp hθ g) :=
      eq_neg_of_add_eq_zero_left (add_right_cancel (h1.trans (zero_add _).symm))
    rwa [add_comm α μ] at h2
  rw [hopA, map_neg] at htilde
  rw [boundaryInputB_apply]
  have hneu_eq :
      (⟨(sys.neumannMap g).val, (sys.neumannMap g).mem⟩ : sys.EnergySpace) =
        sys.neumannMap g := rfl
  rw [hneu_eq] at htilde
  calc sys.tildeA ⟨sys.sylvesterOp hθ g, hmemV⟩ +
          sys.stateToDual ((μ + α) • (sys.sylvesterOp hθ) g)
      = (sys.tildeA ⟨sys.sylvesterOp hθ g, hmemV⟩ + sys.tildeA (sys.neumannMap g)) +
          sys.stateToDual ((μ + α) • (sys.sylvesterOp hθ) g) -
          sys.tildeA (sys.neumannMap g) := by abel
    _ = -sys.stateToDual ((μ + α) • (sys.sylvesterOp hθ) g) +
          sys.stateToDual ((μ + α) • (sys.sylvesterOp hθ) g) -
          sys.tildeA (sys.neumannMap g) := by rw [htilde]
    _ = -sys.tildeA (sys.neumannMap g) := by abel

/-- **Lemma 3.1, Part 2 (, Eq. )**:
For any $c = (c_0, \dots, c_{N-1})^\top \in \mathbb{R}^N$,
$$S B_v c = -\sum_{i=0}^{N-1} c_i P_{\phi_i}(-\alpha - \mu).$$ -/
theorem sylvesterOp_comp_actuatorInputOp {α μ : ℝ}
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (N : ℕ) (c : Fin N → ℝ) :
    sys.sylvesterOp hθ (sys.actuatorInputOp N c) =
      -∑ i : Fin N, c i • sys.P_phi hθ i.1 := by
  simp only [sylvesterOp_apply, actuatorInputOp_apply, map_sum, map_smul, sys.P_phi_def, smul_neg,
    Finset.sum_neg_distrib]

end ActuatorAndSylvester

/-! ### 2. Closed-Loop Operator $\mathcal{A}$ and Shear Decoupling $\mathbb{S}$ -/

section ClosedLoopDecoupling

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (sys : MixedLaplacianControlSystem H U)

/-- The vector state-feedback operator $K \in \mathcal{L}(H, \mathbb{R}^N)$ defined by
$K g = (K_0 g, \dots, K_{N-1} g)^\top$. -/
def feedbackVectorOp {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) : H →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin N ↦ sys.feedbackFunctional L_N i

@[simp]
lemma feedbackVectorOp_apply {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) (g : H) (i : Fin N) :
    sys.feedbackVectorOp L_N g i = sys.feedbackFunctional L_N i g := rfl

/-- Identity linking `-S (B_v (K f))` to `stateFeedbackPerturbation (-α - μ) L_N f`. -/
lemma neg_sylvesterOp_actuatorInputOp_feedbackVectorOp {α μ : ℝ}
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) (f : H) :
    -sys.sylvesterOp hθ (sys.actuatorInputOp N (sys.feedbackVectorOp L_N f)) =
      sys.stateFeedbackPerturbation hθ L_N f := by
  rw [sys.sylvesterOp_comp_actuatorInputOp hθ N, neg_neg]
  simp [stateFeedbackPerturbation_apply]

/-- The invertible upper-triangular shear transformation
$\mathbb{S}(f, g) = (f + S g, g)$ on $H \times U$. -/
def stateFeedbackShearEquiv {α μ : ℝ}
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) : (H × U) ≃L[ℝ] (H × U) :=
  upperShearEquiv (sys.sylvesterOp hθ)

@[simp]
lemma stateFeedbackShearEquiv_apply {α μ : ℝ}
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (p : H × U) :
    sys.stateFeedbackShearEquiv hθ p = (p.1 + sys.sylvesterOp hθ p.2, p.2) := rfl

@[simp]
lemma stateFeedbackShearEquiv_symm_apply {α μ : ℝ}
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (p : H × U) :
    (sys.stateFeedbackShearEquiv hθ).symm p = (p.1 - sys.sylvesterOp hθ p.2, p.2) := rfl

/-- Action of the closed-loop operator $\mathcal{A}$ on states $(w, v)$ in the
coupled domain $D(\mathcal{A}) = \{(w, v) \in V \times U : w + S v \in D(A)\}$, where
$(\tilde{A} + \mu) w + B v = A(w + S v) + \mu(w + S v) + \alpha S v \in H$. -/
def closedLoopPlantAction {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) (α μ : ℝ)
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (w : H) (v : U)
    (hwS : sys.φ.MemHilbertScale sys.posEigval 1 (w + sys.sylvesterOp hθ v)) : H × U :=
  (sys.opA ⟨w + sys.sylvesterOp hθ v, hwS⟩ +
      μ • (w + sys.sylvesterOp hθ v) + α • sys.sylvesterOp hθ v,
    -sys.actuatorInputOp N (sys.feedbackVectorOp L_N w) -
      sys.actuatorInputOp N (sys.feedbackVectorOp L_N (sys.sylvesterOp hθ v)) - α • v)

/-- Action of the decoupled lower block-triangular operator $\mathcal{A}_{\mathbb{S}}$ on
$D(\mathcal{A}_{\mathbb{S}}) = D(A) \times U$:
$$\mathcal{A}_{\mathbb{S}}(f, g) =
  \begin{pmatrix} (A + \mu - S B_v K) f \\ -B_v K f - \alpha g \end{pmatrix}.$$ -/
def decoupledClosedLoopAction {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) (α μ : ℝ)
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (f : H) (g : U)
    (hf : sys.φ.MemHilbertScale sys.posEigval 1 f) : H × U :=
  (sys.opA ⟨f, hf⟩ + μ • f -
      sys.sylvesterOp hθ (sys.actuatorInputOp N (sys.feedbackVectorOp L_N f)),
    -sys.actuatorInputOp N (sys.feedbackVectorOp L_N f) - α • g)

lemma decoupledClosedLoopAction_def {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) (α μ : ℝ)
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (f : H) (g : U)
    (hf : sys.φ.MemHilbertScale sys.posEigval 1 f) :
    sys.decoupledClosedLoopAction L_N α μ hθ f g hf =
      (sys.opA ⟨f, hf⟩ + μ • f -
          sys.sylvesterOp hθ (sys.actuatorInputOp N (sys.feedbackVectorOp L_N f)),
        -sys.actuatorInputOp N (sys.feedbackVectorOp L_N f) - α • g) := rfl

/-- **Closed-loop similarity identity**:
Under $\mathbb{S}(w, v) = (w + S v, v)$, $(w, v) \in D(\mathcal{A})$ iff
$\mathbb{S}(w, v) \in D(A) \times U$, and
$$\mathbb{S} \mathcal{A}(w, v) = \mathcal{A}_{\mathbb{S}} \mathbb{S}(w, v).$$ -/
theorem stateFeedback_similarity {N : ℕ} (L_N : Matrix (Fin N) (Fin N) ℝ) (α μ : ℝ)
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (w : H) (v : U)
    (hwS : sys.φ.MemHilbertScale sys.posEigval 1 (w + sys.sylvesterOp hθ v)) :
    sys.stateFeedbackShearEquiv hθ (sys.closedLoopPlantAction L_N α μ hθ w v hwS) =
      sys.decoupledClosedLoopAction L_N α μ hθ (w + sys.sylvesterOp hθ v) v hwS := by
  ext
  · simp only [stateFeedbackShearEquiv_apply, closedLoopPlantAction, decoupledClosedLoopAction,
      map_add, map_sub, map_neg, map_smul]
    abel
  · simp only [stateFeedbackShearEquiv_apply, closedLoopPlantAction, decoupledClosedLoopAction,
      map_add]
    abel

end ClosedLoopDecoupling

/-! ### 3. Theorem 3.2: Exponential Stabilization by Full State Feedback -/

section Theorem32

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (sys : MixedLaplacianControlSystem H U)

/-- **Theorem 3.2 (, exponential stability of closed-loop state feedback)**:
In addition to Assumption 1.1 (`hass : UnstableModesAssumption sys μ N`), suppose $\alpha > 0$
satisfies $\alpha + \mu + \lambda_k \neq 0$ for all $k \in \mathbb{N}$. Then:
1. There exists $L_N \in \mathbb{R}^{N \times N}$ such that $\Lambda_N + F_N L_N$ is Hurwitz-stable.
2. The closed-loop operator $\mathcal{A}$ generates an exponentially stable $C_0$-semigroup
   $T_{\mathrm{fb}}$ on $H \times U$ (`HasGrowthBound (-ω) M` with $\omega > 0$) whose generator
   agrees with `closedLoopPlantAction` on $D(\mathcal{A}) = \mathbb{S}^{-1}(D(A) \times U)$. -/
theorem stateFeedback_exp_stable {α μ : ℝ} {N : ℕ}
    (hass : UnstableModesAssumption sys μ N) (hα : 0 < α)
    (hθ : ∀ k : ℕ, α + μ + sys.eigval k ≠ 0) :
    ∃ (L_N : Matrix (Fin N) (Fin N) ℝ) (T_fb : StronglyContinuousSemigroup (H × U))
      (ω M : ℝ),
      (sys.unstableLambdaMatrix μ N +
        sys.unstableInputMatrix
          (sys.neg_add_eigval_ne_of_add_add_ne_zero hθ) N * L_N).IsHurwitzStable ∧
      0 < ω ∧ 1 ≤ M ∧ T_fb.HasGrowthBound (-ω) M ∧
      (∀ (w : H) (v : U)
        (hwS : sys.φ.MemHilbertScale sys.posEigval 1
          (w + sys.sylvesterOp (sys.neg_add_eigval_ne_of_add_add_ne_zero hθ) v)),
        ∃ hdom : (w, v) ∈ T_fb.generator.domain,
          T_fb.generator ⟨(w, v), hdom⟩ =
            sys.closedLoopPlantAction L_N α μ
              (sys.neg_add_eigval_ne_of_add_add_ne_zero hθ) w v hwS) := by
  let hθ' : ∀ k : ℕ, -α - μ ≠ sys.eigval k := sys.neg_add_eigval_ne_of_add_add_ne_zero hθ
  obtain ⟨L_N, hhurw⟩ := sys.exists_hurwitz_feedback_matrix μ N hθ'
  obtain ⟨T_A, ω_A, M_A, hω_A, hM_A, hb_A, hgen_A⟩ :=
    sys.closedLoopHeatSemigroup_exp_stable hass hθ' L_N hhurw
  let C_low : H →L[ℝ] U := -((sys.actuatorInputOp N).comp (sys.feedbackVectorOp L_N))
  let T_dec : StronglyContinuousSemigroup (H × U) := lowerBlockSemigroup T_A C_low α
  obtain ⟨ω_d, M_d, hω_d, hM_d, hb_d⟩ :=
    lowerBlockSemigroup_exists_hasGrowthBound T_A C_low hb_A hω_A hα
  let S_eq : (H × U) ≃L[ℝ] (H × U) := sys.stateFeedbackShearEquiv hθ'
  let T_fb : StronglyContinuousSemigroup (H × U) := T_dec.similar S_eq.symm
  refine ⟨L_N, T_fb, ω_d,
    max 1 (‖(S_eq.symm : (H × U) →L[ℝ] (H × U))‖ * ‖(S_eq : (H × U) →L[ℝ] (H × U))‖ * M_d),
    hhurw, hω_d, le_max_left _ _, hb_d.similar S_eq.symm, fun w v hwS ↦ ?_⟩
  let u : sys.DomainSpace := ⟨w + sys.sylvesterOp hθ' v, hwS⟩
  obtain ⟨hu_dom, hu_gen⟩ := hgen_A u
  have hu_dom' : u.val ∈ T_A.domain := by rw [← T_A.generator_domain]; exact hu_dom
  obtain ⟨hdec_dom, hdec_gen⟩ := lowerBlockSemigroup_mem_domain_and_generator T_A C_low α hu_dom' v
  have hdec_dom' : (u.val, v) ∈ T_dec.domain := by
    rw [← T_dec.generator_domain]; exact hdec_dom
  have hS_pair : S_eq.symm.symm (w, v) = (u.val, v) := by
    simp [S_eq, u]
  have hfb_dom : (w, v) ∈ T_fb.domain :=
    (T_dec.mem_similar_domain_iff S_eq.symm (w, v)).mpr (hS_pair ▸ hdec_dom')
  have hfb_gen_dom : (w, v) ∈ T_fb.generator.domain := by
    rw [T_fb.generator_domain]; exact hfb_dom
  refine ⟨hfb_gen_dom, ?_⟩
  rw [T_dec.similar_generator_apply S_eq.symm hfb_dom]
  have hsub_eq : (⟨S_eq.symm.symm (w, v),
      by rw [T_dec.generator_domain]
         exact (T_dec.mem_similar_domain_iff S_eq.symm (w, v)).mp hfb_dom⟩ :
      T_dec.generator.domain) = ⟨(u.val, v), hdec_dom⟩ :=
    Subtype.ext hS_pair
  rw [hsub_eq, hdec_gen]
  have hu_sub : (⟨u.val, by rw [T_A.generator_domain]; exact hu_dom'⟩ : T_A.generator.domain) =
      ⟨u.val, hu_dom⟩ := rfl
  rw [hu_sub, hu_gen]
  have hdec_eq : (sys.opA u + μ • u.val + sys.stateFeedbackPerturbation hθ' L_N u.val,
      C_low u.val + (-α) • v) =
      sys.decoupledClosedLoopAction L_N α μ hθ' u.val v hwS := by
    ext
    · simp only [decoupledClosedLoopAction,
        ← sys.neg_sylvesterOp_actuatorInputOp_feedbackVectorOp hθ' L_N]
      abel
    · simp only [C_low, decoupledClosedLoopAction, neg_apply,
        ContinuousLinearMap.comp_apply, neg_smul]
      abel
  have hsim := sys.stateFeedback_similarity L_N α μ hθ' w v hwS
  rw [hdec_eq, ← hsim]
  exact S_eq.symm_apply_apply _

/-- **Theorem 3.2, Cauchy problem well-posedness and exponential decay**:
For any initial value $(w_0, v_0) \in H \times U$, the closed-loop semigroup $T_{\mathrm{fb}}$
produces a unique mild solution $z(t) = (w(t), v(t)) \in C([0, \infty); H \times U)$ such that
$\lim_{t \to \infty} e^{\omega' t} \|(w(t), v(t))\|_{H \times U} = 0$
for every $\omega' < \omega$. -/
theorem stateFeedback_existsUnique_mildSolution_and_exp_decay {α μ : ℝ} {N : ℕ}
    (hass : UnstableModesAssumption sys μ N) (hα : 0 < α)
    (hθ : ∀ k : ℕ, α + μ + sys.eigval k ≠ 0) :
    ∃ (L_N : Matrix (Fin N) (Fin N) ℝ) (T_fb : StronglyContinuousSemigroup (H × U))
      (ω : ℝ),
      0 < ω ∧
      (∀ (w : H) (v : U)
        (hwS : sys.φ.MemHilbertScale sys.posEigval 1
          (w + sys.sylvesterOp (sys.neg_add_eigval_ne_of_add_add_ne_zero hθ) v)),
        ∃ hdom : (w, v) ∈ T_fb.generator.domain,
          T_fb.generator ⟨(w, v), hdom⟩ =
            sys.closedLoopPlantAction L_N α μ
              (sys.neg_add_eigval_ne_of_add_add_ne_zero hθ) w v hwS) ∧
      (∀ z₀ : H × U,
        ∃ z : ℝ → H × U,
          IsMildSolution T_fb.generator z₀ z ∧
          (∀ z' : ℝ → H × U,
            IsMildSolution T_fb.generator z₀ z' → Set.EqOn z' z (Set.Ici 0)) ∧
          (∀ ω' : ℝ, ω' < ω → Tendsto (fun t : ℝ ↦ Real.exp (ω' * t) * ‖z t‖) atTop (𝓝 0))) := by
  obtain ⟨L_N, T_fb, ω, _, _, hω, _, hb_fb, hgen⟩ :=
    sys.stateFeedback_exp_stable hass hα hθ
  exact ⟨L_N, T_fb, ω, hω, hgen,
    fun z₀ ↦ existsUnique_isMildSolution_and_exp_decay hb_fb z₀⟩

end Theorem32

end MixedLaplacianControlSystem

end Papers.arxiv_2203_12847
