module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien Mai, The Viet Bui, Quoc Phong Nguyen,
   Tho V. Le, "Estimation of Recursive Route Choice Models with Incomplete Trip Observations",
   arXiv:2204.12992 (v1), https://arxiv.org/abs/2204.12992. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Decision.DiscreteChoice.Logit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2204_12992.Defs

/-!
# Recursive Route Choice Models, Bellman Systems, and Incomplete Trip Observations

This module formalizes Section 2 (`\label{sec:RL models}`) and the model and baseline
specifications of Section 5.1 (`\label{sec:experiments}`) of Tien Mai, The Viet Bui,
Quoc Phong Nguyen, and Tho V. Le, *"Estimation of Recursive Route Choice Models with Incomplete
Trip Observations"* (`arXiv:2204.12992v1`) under standard Lean axioms, building on the shared
definitions in `Papers.arxiv_2204_12992.Defs`:

1. **Random Utility Maximization (RUM) microfoundation (Equation (1))**: expected maximum utility
   operator (`rumBellmanRHS`) and exact derivation of the Recursive Logit (RL, Equation (2)) and
   Nested Recursive Logit (NRL, Equation (3)) Bellman operators and link choice probabilities under
   i.i.d. zero-mean Gumbel noise (`centeredGumbelMeasure`) and scaled standard Gumbel perturbations
   $\epsilon(a \mid k) = \mu_k \epsilon'(a \mid k)$.
2. **RL linear system and NRL nonlinear system**: equivalence of `SatisfiesRLBellmanWithBoundary`
   and `SatisfiesRLBellman` with $\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$
   (`rlExpValue_eq_mulVec_add_iff_satisfiesRLBellman`), the 2-link boundary-normalization witness
   (`twoLinkNetwork`, `not_rlExpValue_eq_mulVec_add_of_satisfiesRLBellmanEq2`), equivalence of
   `SatisfiesNRLBellman` with $Z_k = \sum_{a \in A(k)} M_{ka} Z_a^{\phi_{ka}} + b_k$, and reduction
   to RL under constant scales.
3. **Link and path choice probabilities, substochasticity, IIA, and Equation (4)**: softmax and
   row-substochasticity (`isRowSubstochastic_rlTransitionMatrix`,
   `isRowSubstochastic_nrlTransitionMatrix`), Independence from Irrelevant Alternatives
   (`rlLinkProb_div_rlLinkProb_eq`), telescoping RL path probabilities
   (`pathChoiceProb_rlLinkProb_dest_eq_div`), and the Neumann-series bridge from first-hitting paths
   `firstHitPaths` to `reachingProb` (`enumeratedReachingProb_firstHitPaths_eq_pow_mulVec`,
   `hasSum_enumeratedReachingProb_firstHitPaths`).
4. **DAG Bellman existence, uniqueness, and closed-form log-sum-exp**: topological uniqueness of
   `SatisfiesNRLBellmanWithBoundary` and `SatisfiesRLBellmanWithBoundary`, closed-form RL value
   function `rlDAGValue` over `completePathsToDest`, normalization of complete-path RL
   probabilities (`sum_pathChoiceProb_completePathsToDest`), and constructive existence of NRL
   Bellman solutions on finite acyclic route networks.
5. **Borlänge model specifications and NFXP baselines (Section 5.1)**: properties of
   `leftTurnDummy`, `uTurnDummy`, `borlangeLinkUtility`, `borlangeLinkUtilityLinearMap`, and
   `borlangeNRLScale`.

## Main declarations

- `rumBellmanRHS`, `rumBellmanRHS_eq_rlBellmanRHS`,
  `choiceProb_eq_rlLinkProb_of_centeredGumbelMeasure`,
  `rumBellmanRHS_scaled_stdGumbel_eq_nrlBellmanRHS`, `choiceProb_scaled_stdGumbel_eq_nrlLinkProb`
- `rlExpValue_eq_mulVec_add_iff_satisfiesRLBellmanWithBoundary`,
  `rlExpValue_eq_mulVec_add_iff_satisfiesRLBellman`,
  `twoLinkNetwork`, `twoLinkUtility_hasNegativeUtilities`,
  `not_rlExpValue_eq_mulVec_add_of_satisfiesRLBellmanEq2`
- `nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellmanWithBoundary`,
  `nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellman`
- `isRowSubstochastic_rlTransitionMatrix`, `isRowSubstochastic_nrlTransitionMatrix`,
  `rlLinkProb_div_rlLinkProb_eq`, `pathChoiceProb_rlLinkProb_eq_exp`,
  `pathChoiceProb_rlLinkProb_dest_eq_div`, `enumeratedReachingProb_firstHitPaths_eq_pow_mulVec`,
  `hasSum_enumeratedReachingProb_firstHitPaths`
- `rlDAGValue`, `satisfiesRLBellman_rlDAGValue`,
  `eq_of_satisfiesNRLBellmanWithBoundary_of_isAcyclic`, `eq_rlDAGValue_of_satisfiesRLBellman`,
  `sum_pathChoiceProb_completePathsToDest`, `exists_satisfiesNRLBellmanWithBoundary_of_isAcyclic`
- `borlangeLinkUtilityLinearMap`, `borlangeLinkUtility_neg_of_neg`, `borlangeNRLScale_pos`

## Source correspondence

- Section 2, Equation (1) (lines 374–388): `rumBellmanRHS`, `rumBellmanRHS_eq_rlBellmanRHS`,
  `choiceProb_eq_rlLinkProb_of_centeredGumbelMeasure`,
  `strictChoiceProb_eq_rlLinkProb_of_centeredGumbelMeasure`, `integral_centeredGumbel_eq_zero`.
- Section 2, Equation (2) (`\label{eq:bellman-RL}`, lines 389–396):
  `rlExpValue_eq_mulVec_add_iff_satisfiesRLBellmanWithBoundary`,
  `rlExpValue_eq_mulVec_add_iff_satisfiesRLBellman`, `twoLinkNetwork`,
  `not_rlExpValue_eq_mulVec_add_of_satisfiesRLBellmanEq2`.
- Section 2, Equation (3) (`\label{eq:bellman-NRL}`, lines 398–408):
  `rumBellmanRHS_scaled_stdGumbel_eq_nrlBellmanRHS`, `choiceProb_scaled_stdGumbel_eq_nrlLinkProb`,
  `nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellmanWithBoundary`,
  `nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellman`.
- Section 2, link/path probabilities and Equation (4) (`\label{eq:missinglinks-directP}`,
  lines 410–426): `rlLinkProb_eq_softmax_of_mem`, `nrlLinkProb_eq_softmax_of_mem`,
  `isRowSubstochastic_rlTransitionMatrix`, `isRowSubstochastic_nrlTransitionMatrix`,
  `rlLinkProb_div_rlLinkProb_eq`, `pathChoiceProb_rlLinkProb_eq_exp`,
  `pathChoiceProb_rlLinkProb_dest_eq_div`, `enumeratedReachingProb_firstHitPaths_eq_pow_mulVec`,
  `hasSum_enumeratedReachingProb_firstHitPaths`.
- Section 5.1 (lines 780–796): `leftTurnDummy_nonneg`, `uTurnDummy_nonneg`,
  `borlangeLinkUtility_neg_of_neg`, `borlangeLinkUtilityLinearMap`, `borlangeNRLScale_pos`.
-/

open scoped Matrix

namespace Papers.arxiv_2204_12992

public section

variable {L : Type*}

/-! ### 1. Equation (1): Random Utility Maximization and Gumbel / NRL Microfoundation -/

/-- The Random Utility Maximization (RUM) Bellman right-hand side
$\mathbb{E}_\epsilon[\max_{a \in A(k)} (v(a \mid k) + V(a) + \epsilon(a \mid k))]$ over a nonempty
outgoing link set $A(k)$, expressed using `ProbabilityTheory.surplusFun`. -/
noncomputable def rumBellmanRHS (net : RouteNetwork L) (v : L → L → ℝ) (V : L → ℝ) (k : L)
    [Nonempty ↥(net.outgoing k)] {Ω : Type*} [MeasurableSpace Ω]
    (ε : ↥(net.outgoing k) → Ω → ℝ) (P : MeasureTheory.Measure Ω) : ℝ :=
  ProbabilityTheory.surplusFun ε P (fun a ↦ v k a.1 + V a.1)

/-- Definitional expansion of `rumBellmanRHS`. -/
theorem rumBellmanRHS_def (net : RouteNetwork L) (v : L → L → ℝ) (V : L → ℝ) (k : L)
    [Nonempty ↥(net.outgoing k)] {Ω : Type*} [MeasurableSpace Ω]
    (ε : ↥(net.outgoing k) → Ω → ℝ) (P : MeasureTheory.Measure Ω) :
    rumBellmanRHS net v V k ε P =
      ProbabilityTheory.surplusFun ε P (fun a ↦ v k a.1 + V a.1) := by rfl

/-- Zero-mean property of `centeredGumbelMeasure β` random terms (`β > 0`): if `HasLaw X
(centeredGumbelMeasure β) P`, then $\mathbb{E}[X] = 0$. -/
theorem integral_centeredGumbel_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ} {β : ℝ} (hβ : 0 < β)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.centeredGumbelMeasure β) P) :
    ∫ ω, X ω ∂P = 0 := by
  have hint : ∫ ω, X ω ∂P = ∫ x : ℝ, id x ∂(P.map X) :=
    (MeasureTheory.integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hint, hX.map_eq]
  exact ProbabilityTheory.integral_id_centeredGumbelMeasure hβ

/-- **Equation (1) to Equation (2) (RL Gumbel derivation)**: when $\epsilon(a \mid k)$ for
$a \in A(k)$ are i.i.d. zero-mean Gumbel with scale $\mu > 0$ (`centeredGumbelMeasure (1 / μ)`),
`rumBellmanRHS` equals `rlBellmanRHS`. -/
theorem rumBellmanRHS_eq_rlBellmanRHS (net : RouteNetwork L) (v : L → L → ℝ) {μ : ℝ}
    (hμ : 0 < μ) (V : L → ℝ) (k : L) [Nonempty ↥(net.outgoing k)] {Ω : Type*}
    [MeasurableSpace Ω] {ε : ↥(net.outgoing k) → Ω → ℝ} {P : MeasureTheory.Measure Ω}
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ a, ProbabilityTheory.HasLaw (ε a)
      (ProbabilityTheory.centeredGumbelMeasure (1 / μ)) P) :
    rumBellmanRHS net v V k ε P = rlBellmanRHS net v μ V k := by
  have hβ : 0 < 1 / μ := one_div_pos.mpr hμ
  rw [rumBellmanRHS_def, ProbabilityTheory.surplusFun_eq_inv_mul_logSumExp hβ hindep hlaw]
  rw [one_div, inv_inv, rlBellmanRHS_def]
  congr 1
  rw [Finset.logSumExp_def, Finset.logSumExp_def]
  congr 1
  simpa [inv_mul_eq_div] using
    Finset.sum_coe_sort (net.outgoing k) (fun a ↦ Real.exp ((v k a + V a) / μ))

/-- Product-measure specialization of `rumBellmanRHS_eq_rlBellmanRHS` on the canonical Gumbel
coordinate space. -/
theorem rumBellmanRHS_pi_centeredGumbelMeasure_eq_rlBellmanRHS (net : RouteNetwork L)
    (v : L → L → ℝ) {μ : ℝ} (hμ : 0 < μ) (V : L → ℝ) (k : L) [Nonempty ↥(net.outgoing k)] :
    rumBellmanRHS net v V k (fun a (ε : ↥(net.outgoing k) → ℝ) ↦ ε a)
        (MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.centeredGumbelMeasure (1 / μ)) =
      rlBellmanRHS net v μ V k := by
  have hβ : 0 < 1 / μ := one_div_pos.mpr hμ
  rw [rumBellmanRHS_def, ProbabilityTheory.surplusFun_pi_centeredGumbelMeasure hβ,
    one_div, inv_inv, rlBellmanRHS_def, Finset.logSumExp_def, Finset.logSumExp_def]
  congr 2
  simpa [inv_mul_eq_div] using
    Finset.sum_coe_sort (net.outgoing k) (fun a ↦ Real.exp ((v k a + V a) / μ))

private theorem subtype_softmax_eq_outgoing_softmax {k : L} (net : RouteNetwork L)
    (f : L → ℝ) {a : L} (ha : a ∈ net.outgoing k) :
    (Finset.univ : Finset ↥(net.outgoing k)).softmax (fun j ↦ f j.1) ⟨a, ha⟩ =
      (net.outgoing k).softmax f a := by
  simp only [Finset.softmax_apply]
  congr 1
  exact Finset.sum_coe_sort (net.outgoing k) (fun j ↦ Real.exp (f j))

/-- Under i.i.d. zero-mean Gumbel noise with scale $\mu > 0$ and the RL Bellman equation at link
`k`, the weak RUM choice probability `ProbabilityTheory.choiceProb` equals `rlLinkProb`. -/
theorem choiceProb_eq_rlLinkProb_of_centeredGumbelMeasure [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) {μ : ℝ} (hμ : 0 < μ) (V : L → ℝ) {k a : L}
    [Nonempty ↥(net.outgoing k)] (ha : a ∈ net.outgoing k)
    (hVk : V k = rlBellmanRHS net v μ V k) {Ω : Type*} [MeasurableSpace Ω]
    {ε : ↥(net.outgoing k) → Ω → ℝ} {P : MeasureTheory.Measure Ω}
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j)
      (ProbabilityTheory.centeredGumbelMeasure (1 / μ)) P) :
    ProbabilityTheory.choiceProb ε P (fun j ↦ v k j.1 + V j.1) ⟨a, ha⟩ =
      rlLinkProb net v μ V k a := by
  have hβ : 0 < 1 / μ := one_div_pos.mpr hμ
  rw [ProbabilityTheory.choiceProb_eq_softmax_of_centeredGumbelMeasure hβ hindep hlaw]
  have hsoft :
      (Finset.univ : Finset ↥(net.outgoing k)).softmax
          (fun j ↦ (1 / μ) * (v k j.1 + V j.1)) ⟨a, ha⟩ =
        (net.outgoing k).softmax (fun a' ↦ (v k a' + V a') / μ) a := by
    simpa [one_div, div_eq_inv_mul] using
      subtype_softmax_eq_outgoing_softmax net (fun a' ↦ (v k a' + V a') / μ) ha
  rw [hsoft]
  have hne : (net.outgoing k).Nonempty := ⟨a, ha⟩
  have hVdiv : V k / μ = (net.outgoing k).logSumExp (fun a' ↦ (v k a' + V a') / μ) := by
    rw [hVk, rlBellmanRHS_def, mul_div_cancel_left₀ _ hμ.ne']
  rw [rlLinkProb_def, ite_eq_left ha, Finset.softmax_apply,
    ← Finset.exp_logSumExp hne, ← hVdiv, ← Real.exp_sub, ← sub_div]

/-- Under i.i.d. zero-mean Gumbel noise with scale $\mu > 0$ and the RL Bellman equation at link
`k`, the strict RUM choice probability `ProbabilityTheory.strictChoiceProb` equals `rlLinkProb`. -/
theorem strictChoiceProb_eq_rlLinkProb_of_centeredGumbelMeasure [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) {μ : ℝ} (hμ : 0 < μ) (V : L → ℝ) {k a : L}
    [Nonempty ↥(net.outgoing k)] (ha : a ∈ net.outgoing k)
    (hVk : V k = rlBellmanRHS net v μ V k) {Ω : Type*} [MeasurableSpace Ω]
    {ε : ↥(net.outgoing k) → Ω → ℝ} {P : MeasureTheory.Measure Ω}
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j)
      (ProbabilityTheory.centeredGumbelMeasure (1 / μ)) P) :
    ProbabilityTheory.strictChoiceProb ε P (fun j ↦ v k j.1 + V j.1) ⟨a, ha⟩ =
      rlLinkProb net v μ V k a := by
  have htie := ProbabilityTheory.isTieFree_of_centeredGumbelMeasure hindep hlaw
  rw [← ProbabilityTheory.choiceProb_eq_strictChoiceProb htie]
  exact choiceProb_eq_rlLinkProb_of_centeredGumbelMeasure net v hμ V ha hVk hindep hlaw

private theorem hasLaw_scale_stdGumbel {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.centeredGumbelMeasure 1) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ s * X ω)
      (ProbabilityTheory.centeredGumbelMeasure (1 / s)) P := by
  rw [ProbabilityTheory.centeredGumbelMeasure_def] at hX ⊢
  have haff := TauCeti.Probability.hasLaw_affine_gumbelMeasure hs 0 hX
  have hm : 0 + s * (-(1 / 1) * Real.eulerMascheroniConstant) =
      -(1 / (1 / s)) * Real.eulerMascheroniConstant := by
    rw [one_div_one_div, zero_add, div_one]; ring
  have hsc : s * (1 / 1) = 1 / (1 / s) := by rw [one_div_one_div, div_one, mul_one]
  rw [hm, hsc] at haff
  simpa only [zero_add] using haff

/-- **NRL Gumbel derivation (Equation (3))**: if $\epsilon'(a \mid k)$ are i.i.d. standard
zero-mean Gumbel (`centeredGumbelMeasure 1`) and $\mu_k > 0$, then the scaled perturbations
$\epsilon(a \mid k) = \mu_k \epsilon'(a \mid k)$ satisfy `rumBellmanRHS = nrlBellmanRHS`. -/
theorem rumBellmanRHS_scaled_stdGumbel_eq_nrlBellmanRHS (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) {k : L} (hμk : 0 < μ k) [Nonempty ↥(net.outgoing k)]
    {Ω : Type*} [MeasurableSpace Ω] {ε' : ↥(net.outgoing k) → Ω → ℝ}
    {P : MeasureTheory.Measure Ω} (hindep : ProbabilityTheory.iIndepFun ε' P)
    (hlaw : ∀ a, ProbabilityTheory.HasLaw (ε' a)
      (ProbabilityTheory.centeredGumbelMeasure 1) P) :
    rumBellmanRHS net v V k (fun a ω ↦ μ k * ε' a ω) P = nrlBellmanRHS net v μ V k := by
  have hindep_s : ProbabilityTheory.iIndepFun (fun a ω ↦ μ k * ε' a ω) P :=
    hindep.comp (fun _ x ↦ μ k * x) (fun _ ↦ measurable_const_mul (μ k))
  have hlaw_s : ∀ a, ProbabilityTheory.HasLaw (fun ω ↦ μ k * ε' a ω)
      (ProbabilityTheory.centeredGumbelMeasure (1 / μ k)) P :=
    fun a ↦ hasLaw_scale_stdGumbel hμk (hlaw a)
  exact (rumBellmanRHS_eq_rlBellmanRHS net v hμk V k hindep_s hlaw_s).trans
    (by rw [rlBellmanRHS_def, nrlBellmanRHS_def])

/-- Under scaled standard Gumbel noise $\epsilon(a \mid k) = \mu_k \epsilon'(a \mid k)$
($\mu_k > 0$) and the NRL Bellman equation at `k`, `ProbabilityTheory.choiceProb` equals
`nrlLinkProb`. -/
theorem choiceProb_scaled_stdGumbel_eq_nrlLinkProb [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ) {k a : L} (hμk : 0 < μ k)
    [Nonempty ↥(net.outgoing k)] (ha : a ∈ net.outgoing k)
    (hVk : V k = nrlBellmanRHS net v μ V k) {Ω : Type*} [MeasurableSpace Ω]
    {ε' : ↥(net.outgoing k) → Ω → ℝ} {P : MeasureTheory.Measure Ω}
    (hindep : ProbabilityTheory.iIndepFun ε' P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε' j)
      (ProbabilityTheory.centeredGumbelMeasure 1) P) :
    ProbabilityTheory.choiceProb (fun j ω ↦ μ k * ε' j ω) P (fun j ↦ v k j.1 + V j.1) ⟨a, ha⟩ =
      nrlLinkProb net v μ V k a := by
  have hindep_s : ProbabilityTheory.iIndepFun (fun j ω ↦ μ k * ε' j ω) P :=
    hindep.comp (fun _ x ↦ μ k * x) (fun _ ↦ measurable_const_mul (μ k))
  have hlaw_s : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ μ k * ε' j ω)
      (ProbabilityTheory.centeredGumbelMeasure (1 / μ k)) P :=
    fun j ↦ hasLaw_scale_stdGumbel hμk (hlaw j)
  have hVk' : V k = rlBellmanRHS net v (μ k) V k := by
    rw [hVk, nrlBellmanRHS_def, rlBellmanRHS_def]
  have hrl := choiceProb_eq_rlLinkProb_of_centeredGumbelMeasure net v hμk V ha hVk' hindep_s hlaw_s
  simpa only [nrlLinkProb_def, rlLinkProb_def] using hrl

/-! ### 2. RL Linear System and Boundary-Condition Discrepancy -/

/-- Every entry $Z_k = \exp(V(k)/\mu)$ of `rlExpValue` is strictly positive. -/
theorem rlExpValue_pos (μ : ℝ) (V : L → ℝ) (k : L) : 0 < rlExpValue μ V k := by
  rw [rlExpValue_apply]; exact Real.exp_pos (V k / μ)

/-- Every entry of `rlUtilityMatrix` is nonnegative. -/
theorem rlUtilityMatrix_nonneg [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (k a : L) : 0 ≤ rlUtilityMatrix net v μ k a := by
  rw [rlUtilityMatrix_apply]; split_ifs <;> positivity

/-- The row of `rlUtilityMatrix` at `net.dest` is identically zero. -/
theorem rlUtilityMatrix_dest_apply [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (a : L) : rlUtilityMatrix net v μ net.dest a = 0 := by
  simp [rlUtilityMatrix_apply]

/-- Matrix-vector product `(rlUtilityMatrix net v μ *ᵥ x) k` restricts to a sum over
`net.outgoing k`. -/
theorem rlUtilityMatrix_mulVec_apply [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : ℝ) (x : L → ℝ) (k : L) :
    (rlUtilityMatrix net v μ *ᵥ x) k = ∑ a ∈ net.outgoing k, Real.exp (v k a / μ) * x a := by
  simp only [Matrix.mulVec, dotProduct, rlUtilityMatrix_apply, ite_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- For $V_{\mathrm{dest}} = 0$, `rlTerminalVecWithBoundary` coincides with `rlTerminalVec`. -/
@[simp, grind =]
theorem rlTerminalVecWithBoundary_zero [DecidableEq L] (net : RouteNetwork L) (μ : ℝ) :
    rlTerminalVecWithBoundary net μ 0 = rlTerminalVec net := by
  ext k; simp [rlTerminalVecWithBoundary_apply, rlTerminalVec_apply]

/-- For $\mu \neq 0$ and a route network where every non-destination link has at least one outgoing
link, $\mathbf{Z} = \exp(\mathbf{V}/\mu)$ satisfies
$\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}(V_{\mathrm{dest}})$ iff $V$ satisfies the
general-boundary RL Bellman equation with terminal value $V(d) = V_{\mathrm{dest}}$. -/
theorem rlExpValue_eq_mulVec_add_iff_satisfiesRLBellmanWithBoundary [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (V_dest : ℝ) (V : L → ℝ)
    (hnet : net.HasNonemptyOutgoing) :
    rlExpValue μ V =
        rlUtilityMatrix net v μ *ᵥ rlExpValue μ V + rlTerminalVecWithBoundary net μ V_dest ↔
      SatisfiesRLBellmanWithBoundary net v μ V_dest V := by
  rw [funext_iff, satisfiesRLBellmanWithBoundary_iff]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hk_eq := h k
      simp only [Pi.add_apply, rlExpValue_apply, rlUtilityMatrix_mulVec_apply,
        rlTerminalVecWithBoundary_apply, hk, ↓reduceIte, add_zero] at hk_eq
      have hsum_eq :
          ∑ a ∈ net.outgoing k, Real.exp (v k a / μ) * Real.exp (V a / μ) =
            Real.exp ((net.outgoing k).logSumExp (fun a ↦ (v k a + V a) / μ)) := by
        rw [Finset.exp_logSumExp (RouteNetwork.hasNonemptyOutgoing_iff.mp hnet k hk)]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [← Real.exp_add, ← add_div]
      rw [hsum_eq, Real.exp_eq_exp] at hk_eq
      rw [rlBellmanRHS_def, ← hk_eq, mul_div_cancel₀ _ hμ]
    · have hd_eq := h net.dest
      simp only [Pi.add_apply, rlExpValue_apply, rlUtilityMatrix_mulVec_apply,
        net.outgoing_dest, Finset.sum_empty, zero_add,
        rlTerminalVecWithBoundary_apply, ↓reduceIte, Real.exp_eq_exp] at hd_eq
      exact (div_left_inj₀ hμ).mp hd_eq
  · rintro ⟨hbell, hdest⟩ k
    simp only [Pi.add_apply, rlExpValue_apply, rlUtilityMatrix_mulVec_apply,
      rlTerminalVecWithBoundary_apply]
    by_cases hk : k = net.dest
    · subst hk; simp [hdest]
    · simp only [hk, ↓reduceIte, add_zero]
      rw [hbell k hk, rlBellmanRHS_def, mul_div_cancel_left₀ _ hμ,
        Finset.exp_logSumExp (RouteNetwork.hasNonemptyOutgoing_iff.mp hnet k hk)]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [← Real.exp_add, ← add_div]

/-- For $\mu \neq 0$ and a route network with nonempty outgoing sets at all non-destination links,
the linear system $\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$ (with $b_d = 1$) holds iff $V$
satisfies the zero-terminal RL Bellman equation ($V(d) = 0$). -/
theorem rlExpValue_eq_mulVec_add_iff_satisfiesRLBellman [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (V : L → ℝ)
    (hnet : net.HasNonemptyOutgoing) :
    rlExpValue μ V = rlUtilityMatrix net v μ *ᵥ rlExpValue μ V + rlTerminalVec net ↔
      SatisfiesRLBellman net v μ V := by
  rw [← rlTerminalVecWithBoundary_zero net μ, satisfiesRLBellman_def,
    rlExpValue_eq_mulVec_add_iff_satisfiesRLBellmanWithBoundary net v hμ 0 V hnet]

/-- The canonical two-link route network on `Fin 2` with origin link `0`, absorbing destination
link `1`, and `outgoing 0 = {1}`, `outgoing 1 = ∅`. -/
def twoLinkNetwork : RouteNetwork (Fin 2) where
  outgoing k := if k = 0 then {1} else ∅
  dest := 1
  outgoing_dest := by decide

/-- Definitional expansion of `twoLinkNetwork.outgoing`. -/
theorem twoLinkNetwork_outgoing (k : Fin 2) :
    twoLinkNetwork.outgoing k = if k = 0 then {1} else ∅ := by rfl

/-- The destination of `twoLinkNetwork` is `1`. -/
@[simp, grind =]
theorem twoLinkNetwork_dest : twoLinkNetwork.dest = 1 := by rfl

/-- In `twoLinkNetwork`, every non-destination link has a nonempty outgoing link set. -/
theorem twoLinkNetwork_hasNonemptyOutgoing : twoLinkNetwork.HasNonemptyOutgoing := by
  rw [RouteNetwork.hasNonemptyOutgoing_iff]
  intro k hk; fin_cases k
  · exact Finset.singleton_nonempty 1
  · exact (hk rfl).elim

/-- Concrete negative deterministic link utility $v(a \mid k) = -1 < 0$ on `Fin 2`. -/
def twoLinkUtility : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -1

/-- Definitional evaluation of `twoLinkUtility`. -/
@[simp, grind =]
theorem twoLinkUtility_apply (k a : Fin 2) : twoLinkUtility k a = -1 := by rfl

/-- `twoLinkUtility` satisfies the strict negativity assumption on `twoLinkNetwork`. -/
theorem twoLinkUtility_hasNegativeUtilities :
    twoLinkNetwork.HasNegativeUtilities twoLinkUtility := by
  rw [RouteNetwork.hasNegativeUtilities_iff]
  intro k a _; rw [twoLinkUtility_apply]; norm_num

/-- Concrete value function on `twoLinkNetwork` satisfying the literal unit-boundary RL Bellman
equation ($V(1) = 1$, $V(0) = v(1 \mid 0) + V(1) = -1 + 1 = 0$) for $\mu = 1$. -/
def twoLinkValueEq2 : Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else 1

/-- Definitional evaluation of `twoLinkValueEq2`. -/
@[simp, grind =]
theorem twoLinkValueEq2_apply (k : Fin 2) :
    twoLinkValueEq2 k = if k = 0 then 0 else 1 := by rfl

/-- `twoLinkValueEq2` satisfies `SatisfiesRLBellmanEq2` on `twoLinkNetwork` with negative utility
`twoLinkUtility` and scale $\mu = 1$. -/
theorem satisfiesRLBellmanEq2_twoLinkValueEq2 :
    SatisfiesRLBellmanEq2 twoLinkNetwork twoLinkUtility 1 twoLinkValueEq2 := by
  rw [satisfiesRLBellmanEq2_iff]
  refine ⟨fun k hk ↦ ?_, rfl⟩
  fin_cases k
  · rw [rlBellmanRHS_def, twoLinkValueEq2_apply, twoLinkNetwork_outgoing]
    simp
  · exact (hk rfl).elim

/-- Any value function $V$ on `twoLinkNetwork` satisfying the unit-boundary RL Bellman equation
`SatisfiesRLBellmanEq2` ($V(d) = 1$) with scale $\mu = 1$ fails to satisfy the linear system
$\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$ with $b_d = 1$. -/
theorem not_rlExpValue_eq_mulVec_add_of_satisfiesRLBellmanEq2 (v : Fin 2 → Fin 2 → ℝ)
    (V : Fin 2 → ℝ) (hV : SatisfiesRLBellmanEq2 twoLinkNetwork v 1 V) :
    rlExpValue 1 V ≠
      rlUtilityMatrix twoLinkNetwork v 1 *ᵥ rlExpValue 1 V + rlTerminalVec twoLinkNetwork := by
  intro heq
  rw [satisfiesRLBellmanEq2_iff] at hV
  have h1 := congrFun heq twoLinkNetwork.dest
  simp only [Pi.add_apply, rlExpValue_apply, hV.2, div_one, rlUtilityMatrix_mulVec_apply,
    RouteNetwork.outgoing_dest, Finset.sum_empty, rlTerminalVec_apply, ↓reduceIte, zero_add] at h1
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' h1

/-! ### 3. NRL Nonlinear System and Reduction to RL -/

/-- Under a constant scale $\mu_k \equiv \mu_0$, `nrlBellmanRHS` reduces to `rlBellmanRHS`. -/
theorem nrlBellmanRHS_const (net : RouteNetwork L) (v : L → L → ℝ) (μ₀ : ℝ) (V : L → ℝ) (k : L) :
    nrlBellmanRHS net v (fun _ ↦ μ₀) V k = rlBellmanRHS net v μ₀ V k := by
  rw [nrlBellmanRHS_def, rlBellmanRHS_def]

/-- Under a constant scale $\mu_k \equiv \mu_0$, `SatisfiesNRLBellmanWithBoundary` is equivalent
to `SatisfiesRLBellmanWithBoundary`. -/
theorem satisfiesNRLBellmanWithBoundary_const_iff (net : RouteNetwork L) (v : L → L → ℝ)
    (μ₀ V_dest : ℝ) (V : L → ℝ) :
    SatisfiesNRLBellmanWithBoundary net v (fun _ ↦ μ₀) V_dest V ↔
      SatisfiesRLBellmanWithBoundary net v μ₀ V_dest V := by
  simp [satisfiesNRLBellmanWithBoundary_iff, satisfiesRLBellmanWithBoundary_iff,
    nrlBellmanRHS_const]

/-- Under a constant scale $\mu_k \equiv \mu_0$, `SatisfiesNRLBellman` is equivalent to
`SatisfiesRLBellman`. -/
theorem satisfiesNRLBellman_const_iff (net : RouteNetwork L) (v : L → L → ℝ) (μ₀ : ℝ)
    (V : L → ℝ) :
    SatisfiesNRLBellman net v (fun _ ↦ μ₀) V ↔ SatisfiesRLBellman net v μ₀ V := by
  rw [satisfiesNRLBellman_def, satisfiesRLBellman_def,
    satisfiesNRLBellmanWithBoundary_const_iff]

/-- `twoLinkValueEq2` also satisfies the literal unit-boundary NRL Bellman equation
`SatisfiesNRLBellmanEq3` ($V(d) = 1$) on `twoLinkNetwork` with constant scale $\mu \equiv 1$. -/
theorem satisfiesNRLBellmanEq3_twoLinkValueEq2 :
    SatisfiesNRLBellmanEq3 twoLinkNetwork twoLinkUtility (fun _ ↦ 1) twoLinkValueEq2 := by
  rw [satisfiesNRLBellmanEq3_def, satisfiesNRLBellmanWithBoundary_const_iff,
    ← satisfiesRLBellmanEq2_def]
  exact satisfiesRLBellmanEq2_twoLinkValueEq2

/-- Any value function $V$ on `twoLinkNetwork` satisfying the literal unit-boundary NRL Bellman
equation `SatisfiesNRLBellmanEq3` ($V(d) = 1$) with scale $\mu \equiv 1$ fails to satisfy the
nonlinear system $Z_k = \sum_{a \in A(k)} M_{ka} Z_a^{\phi_{ka}} + b_k$ with $b_d = 1$. -/
theorem not_nrlExpValue_eq_sum_rpow_add_of_satisfiesNRLBellmanEq3 (v : Fin 2 → Fin 2 → ℝ)
    (V : Fin 2 → ℝ) (hV : SatisfiesNRLBellmanEq3 twoLinkNetwork v (fun _ ↦ 1) V) :
    ¬ (∀ k : Fin 2, nrlExpValue (fun _ ↦ 1) V k =
      (∑ a ∈ twoLinkNetwork.outgoing k, nrlUtilityMatrix twoLinkNetwork v (fun _ ↦ 1) k a *
        (nrlExpValue (fun _ ↦ 1) V a) ^ (nrlScaleRatio (fun _ ↦ 1) k a)) +
        rlTerminalVec twoLinkNetwork k) := by
  intro heq
  rw [satisfiesNRLBellmanEq3_iff] at hV
  have h1 := heq twoLinkNetwork.dest
  simp only [nrlExpValue_apply, hV.2, div_one, RouteNetwork.outgoing_dest, Finset.sum_empty,
    rlTerminalVec_apply, ↓reduceIte, zero_add] at h1
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' h1

/-- Every entry $Z_k = \exp(V(k)/\mu_k)$ of `nrlExpValue` is strictly positive. -/
theorem nrlExpValue_pos (μ : L → ℝ) (V : L → ℝ) (k : L) : 0 < nrlExpValue μ V k := by
  rw [nrlExpValue_apply]; exact Real.exp_pos (V k / μ k)

/-- Under a constant scale $\mu_k \equiv \mu_0$, `nrlExpValue` reduces to `rlExpValue`. -/
theorem nrlExpValue_const (μ₀ : ℝ) (V : L → ℝ) :
    nrlExpValue (fun _ ↦ μ₀) V = rlExpValue μ₀ V := by
  ext k; rw [nrlExpValue_apply, rlExpValue_apply]

/-- Under a constant scale $\mu_k \equiv \mu_0$, `nrlUtilityMatrix` reduces to
`rlUtilityMatrix`. -/
theorem nrlUtilityMatrix_const [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ₀ : ℝ) :
    nrlUtilityMatrix net v (fun _ ↦ μ₀) = rlUtilityMatrix net v μ₀ := by
  ext k a; rw [nrlUtilityMatrix_apply, rlUtilityMatrix_apply]

/-- Under a constant nonzero scale $\mu_k \equiv \mu_0 \neq 0$, every scale ratio $\phi_{ka}$
equals $1$. -/
theorem nrlScaleRatio_const {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) (k a : L) :
    nrlScaleRatio (fun _ ↦ μ₀) k a = 1 := by
  rw [nrlScaleRatio_apply, div_self hμ₀]

/-- For $a \in A(k)$ and $\mu_a \neq 0$, the nonlinear summand $M_{ka} Z_a^{\phi_{ka}}$ equals
$\exp((v(a \mid k) + V(a)) / \mu_k)$. -/
theorem nrlUtilityMatrix_mul_nrlExpValue_rpow_eq [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ) {k a : L} (ha : a ∈ net.outgoing k)
    (hμa : μ a ≠ 0) :
    nrlUtilityMatrix net v μ k a * (nrlExpValue μ V a) ^ (nrlScaleRatio μ k a) =
      Real.exp ((v k a + V a) / μ k) := by
  simp only [nrlUtilityMatrix_apply, ha, ↓reduceIte, nrlExpValue_apply, nrlScaleRatio_apply]
  rw [← Real.exp_mul, div_mul_div_cancel₀ hμa, ← Real.exp_add, ← add_div]

/-- When $\mu_k \neq 0$ for all $k$ and every non-destination link has a nonempty outgoing link
set, the NRL transformed variables $Z_k = \exp(V(k)/\mu_k)$ satisfy the nonlinear system
$Z_k = \sum_{a \in A(k)} M_{ka} Z_a^{\phi_{ka}} + b_k(V_{\mathrm{dest}})$ for all $k$ iff $V$
satisfies `SatisfiesNRLBellmanWithBoundary`. -/
theorem nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellmanWithBoundary [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) {μ : L → ℝ} (hμ : ∀ k, μ k ≠ 0) (V_dest : ℝ)
    (V : L → ℝ) (hnet : net.HasNonemptyOutgoing) :
    (∀ k : L,
        nrlExpValue μ V k =
          (∑ a ∈ net.outgoing k,
            nrlUtilityMatrix net v μ k a * (nrlExpValue μ V a) ^ (nrlScaleRatio μ k a)) +
            rlTerminalVecWithBoundary net (μ net.dest) V_dest k) ↔
      SatisfiesNRLBellmanWithBoundary net v μ V_dest V := by
  rw [satisfiesNRLBellmanWithBoundary_iff]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hk_eq := h k
      simp only [nrlExpValue_apply, rlTerminalVecWithBoundary_apply, hk, ↓reduceIte,
        add_zero] at hk_eq
      have hsum_eq :
          (∑ a ∈ net.outgoing k,
              nrlUtilityMatrix net v μ k a * (Real.exp (V a / μ a)) ^ (nrlScaleRatio μ k a)) =
            Real.exp ((net.outgoing k).logSumExp (fun a ↦ (v k a + V a) / μ k)) := by
        rw [Finset.exp_logSumExp (RouteNetwork.hasNonemptyOutgoing_iff.mp hnet k hk)]
        exact Finset.sum_congr rfl fun a ha ↦ by
          simpa [nrlExpValue_apply] using nrlUtilityMatrix_mul_nrlExpValue_rpow_eq net v μ V ha
            (hμ a)
      rw [hsum_eq, Real.exp_eq_exp] at hk_eq
      rw [nrlBellmanRHS_def, ← hk_eq, mul_div_cancel₀ _ (hμ k)]
    · have hd_eq := h net.dest
      simp only [nrlExpValue_apply, net.outgoing_dest, Finset.sum_empty, zero_add,
        rlTerminalVecWithBoundary_apply, ↓reduceIte, Real.exp_eq_exp] at hd_eq
      exact (div_left_inj₀ (hμ net.dest)).mp hd_eq
  · rintro ⟨hbell, hdest⟩ k
    simp only [nrlExpValue_apply, rlTerminalVecWithBoundary_apply]
    by_cases hk : k = net.dest
    · subst hk; simp [hdest]
    · simp only [hk, ↓reduceIte, add_zero]
      rw [hbell k hk, nrlBellmanRHS_def, mul_div_cancel_left₀ _ (hμ k),
        Finset.exp_logSumExp (RouteNetwork.hasNonemptyOutgoing_iff.mp hnet k hk)]
      exact Finset.sum_congr rfl fun a ha ↦ by
        simpa [nrlExpValue_apply] using
          (nrlUtilityMatrix_mul_nrlExpValue_rpow_eq net v μ V ha (hμ a)).symm

/-- When $\mu_k \neq 0$ for all $k$ and every non-destination link has a nonempty outgoing link
set, the NRL nonlinear system $Z_k = \sum_{a \in A(k)} M_{ka} Z_a^{\phi_{ka}} + b_k$ (with
$b_d = 1$) holds for all $k$ iff $V$ satisfies `SatisfiesNRLBellman` ($V(d) = 0$). -/
theorem nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellman [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) {μ : L → ℝ} (hμ : ∀ k, μ k ≠ 0) (V : L → ℝ)
    (hnet : net.HasNonemptyOutgoing) :
    (∀ k : L,
        nrlExpValue μ V k =
          (∑ a ∈ net.outgoing k,
            nrlUtilityMatrix net v μ k a * (nrlExpValue μ V a) ^ (nrlScaleRatio μ k a)) +
            rlTerminalVec net k) ↔
      SatisfiesNRLBellman net v μ V := by
  rw [← rlTerminalVecWithBoundary_zero net (μ net.dest), satisfiesNRLBellman_def,
    nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellmanWithBoundary net v hμ 0 V hnet]

/-! ### 4. Link Probabilities, Softmax, Row-Substochasticity, IIA, and First-Hit Paths -/

/-- Under a constant scale $\mu_k \equiv \mu_0$, `nrlLinkProb` reduces to `rlLinkProb`. -/
theorem nrlLinkProb_const [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ₀ : ℝ)
    (V : L → ℝ) : nrlLinkProb net v (fun _ ↦ μ₀) V = rlLinkProb net v μ₀ V := by
  ext k a; rw [nrlLinkProb_def, rlLinkProb_def]

/-- Under a constant scale $\mu_k \equiv \mu_0$, `nrlTransitionMatrix` reduces to
`rlTransitionMatrix`. -/
theorem nrlTransitionMatrix_const [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ₀ : ℝ) (V : L → ℝ) :
    nrlTransitionMatrix net v (fun _ ↦ μ₀) V = rlTransitionMatrix net v μ₀ V := by
  ext k a; simp [nrlTransitionMatrix_apply, rlTransitionMatrix_apply, nrlLinkProb_const]

/-- NRL link choice probabilities are always nonnegative. -/
theorem nrlLinkProb_nonneg [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ)
    (V : L → ℝ) (k a : L) : 0 ≤ nrlLinkProb net v μ V k a := by
  rw [nrlLinkProb_def]; split_ifs <;> positivity

/-- RL link choice probabilities are always nonnegative. -/
theorem rlLinkProb_nonneg [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) (k a : L) : 0 ≤ rlLinkProb net v μ V k a := by
  rw [← nrlLinkProb_const]; exact nrlLinkProb_nonneg net v (fun _ ↦ μ) V k a

/-- For any connected outgoing link $a \in A(k)$, the NRL link choice probability $P(a \mid k)$ is
strictly positive. -/
theorem nrlLinkProb_pos_of_mem [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) {k a : L} (ha : a ∈ net.outgoing k) :
    0 < nrlLinkProb net v μ V k a := by
  rw [nrlLinkProb_def, ite_eq_left ha]; exact Real.exp_pos _

/-- For any connected outgoing link $a \in A(k)$, the RL link choice probability $P(a \mid k)$ is
strictly positive. -/
theorem rlLinkProb_pos_of_mem [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) {k a : L} (ha : a ∈ net.outgoing k) :
    0 < rlLinkProb net v μ V k a := by
  rw [← nrlLinkProb_const]; exact nrlLinkProb_pos_of_mem net v (fun _ ↦ μ) V ha

/-- For any unconnected link $a \notin A(k)$, the NRL link choice probability $P(a \mid k)$ is
zero. -/
theorem nrlLinkProb_eq_zero_of_notMem [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) {k a : L} (ha : a ∉ net.outgoing k) :
    nrlLinkProb net v μ V k a = 0 := by rw [nrlLinkProb_def, ite_eq_right ha]

/-- For any unconnected link $a \notin A(k)$, the RL link choice probability $P(a \mid k)$ is
zero. -/
theorem rlLinkProb_eq_zero_of_notMem [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) {k a : L} (ha : a ∉ net.outgoing k) :
    rlLinkProb net v μ V k a = 0 := by
  rw [← nrlLinkProb_const]; exact nrlLinkProb_eq_zero_of_notMem net v (fun _ ↦ μ) V ha

/-- The NRL link transition matrix is supported on `net.outgoing`. -/
theorem supportsMatrix_nrlLinkProb [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) : net.SupportsMatrix (nrlLinkProb net v μ V) := by
  rw [RouteNetwork.supportsMatrix_iff]
  exact fun _ _ ha ↦ nrlLinkProb_eq_zero_of_notMem net v μ V ha

/-- The RL link transition matrix is supported on `net.outgoing`. -/
theorem supportsMatrix_rlLinkProb [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) : net.SupportsMatrix (rlLinkProb net v μ V) := by
  rw [RouteNetwork.supportsMatrix_iff]
  exact fun _ _ ha ↦ rlLinkProb_eq_zero_of_notMem net v μ V ha

/-- At the absorbing destination link `net.dest`, all NRL outgoing link choice probabilities are
zero. -/
@[simp, grind =]
theorem nrlLinkProb_dest [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ)
    (V : L → ℝ) (a : L) : nrlLinkProb net v μ V net.dest a = 0 := by
  rw [nrlLinkProb_def]; simp

/-- At the absorbing destination link `net.dest`, all RL outgoing link choice probabilities are
zero. -/
@[simp, grind =]
theorem rlLinkProb_dest [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) (a : L) : rlLinkProb net v μ V net.dest a = 0 := by
  rw [rlLinkProb_def]; simp

/-- Algebraic factorization of the RL link choice probability: $P(a \mid k) = M_{ka} Z_a / Z_k$. -/
theorem rlLinkProb_eq_rlUtilityMatrix_mul_div [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) (k a : L) :
    rlLinkProb net v μ V k a =
      rlUtilityMatrix net v μ k a * rlExpValue μ V a / rlExpValue μ V k := by
  rw [rlLinkProb_def, rlUtilityMatrix_apply, rlExpValue_apply, rlExpValue_apply]
  split_ifs
  · rw [← Real.exp_add, ← Real.exp_sub, ← add_div, ← sub_div]
  · simp

/-- Algebraic factorization of the NRL link choice probability: for $\mu_a \neq 0$,
$P(a \mid k) = M_{ka} Z_a^{\phi_{ka}} / Z_k$. -/
theorem nrlLinkProb_eq_nrlUtilityMatrix_mul_rpow_div [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ) (k : L) {a : L} (hμa : μ a ≠ 0) :
    nrlLinkProb net v μ V k a =
      nrlUtilityMatrix net v μ k a * (nrlExpValue μ V a) ^ (nrlScaleRatio μ k a) /
        nrlExpValue μ V k := by
  by_cases ha : a ∈ net.outgoing k
  · rw [nrlUtilityMatrix_mul_nrlExpValue_rpow_eq net v μ V ha hμa, nrlLinkProb_def,
      ite_eq_left ha, nrlExpValue_apply, ← Real.exp_sub, ← sub_div]
  · rw [nrlLinkProb_eq_zero_of_notMem net v μ V ha, nrlUtilityMatrix_apply,
      ite_eq_right ha, zero_mul, zero_div]

/-- When $V$ satisfies the NRL Bellman equation at link $k$ with $\mu_k \neq 0$, the NRL link
choice probability for any $a \in A(k)$ coincides with the softmax weight
`(net.outgoing k).softmax (fun a' ↦ (v k a' + V a') / μ k) a`. -/
theorem nrlLinkProb_eq_softmax_of_mem [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) {k a : L} (hVk : V k = nrlBellmanRHS net v μ V k) (hμk : μ k ≠ 0)
    (ha : a ∈ net.outgoing k) :
    nrlLinkProb net v μ V k a =
      (net.outgoing k).softmax (fun a' ↦ (v k a' + V a') / μ k) a := by
  have hne : (net.outgoing k).Nonempty := ⟨a, ha⟩
  have hVdiv : V k / μ k = (net.outgoing k).logSumExp (fun a' ↦ (v k a' + V a') / μ k) := by
    rw [hVk, nrlBellmanRHS_def, mul_div_cancel_left₀ _ hμk]
  rw [nrlLinkProb_def, ite_eq_left ha, Finset.softmax_apply,
    ← Finset.exp_logSumExp hne, ← hVdiv, ← Real.exp_sub, ← sub_div]

/-- When $V$ satisfies the RL Bellman equation at link $k$ with $\mu \neq 0$, the RL link choice
probability for any $a \in A(k)$ coincides with the softmax weight
`(net.outgoing k).softmax (fun a' ↦ (v k a' + V a') / μ) a`. -/
theorem rlLinkProb_eq_softmax_of_mem [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) {k a : L} (hVk : V k = rlBellmanRHS net v μ V k) (hμ : μ ≠ 0)
    (ha : a ∈ net.outgoing k) :
    rlLinkProb net v μ V k a = (net.outgoing k).softmax (fun a' ↦ (v k a' + V a') / μ) a := by
  have hVk' : V k = nrlBellmanRHS net v (fun _ ↦ μ) V k := by
    rw [hVk, rlBellmanRHS_def, nrlBellmanRHS_def]
  rw [← nrlLinkProb_const]
  exact nrlLinkProb_eq_softmax_of_mem net v (fun _ ↦ μ) V hVk' hμ ha

/-- When $V$ satisfies the NRL Bellman equation at link $k$ with $\mu_k \neq 0$ and $A(k)$ is
nonempty, the NRL link choice probabilities over $A(k)$ sum to $1$. -/
theorem sum_nrlLinkProb_outgoing [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) {k : L} (hVk : V k = nrlBellmanRHS net v μ V k) (hμk : μ k ≠ 0)
    (hne : (net.outgoing k).Nonempty) :
    ∑ a ∈ net.outgoing k, nrlLinkProb net v μ V k a = 1 := by
  have hcongr :
      ∑ a ∈ net.outgoing k, nrlLinkProb net v μ V k a =
        ∑ a ∈ net.outgoing k, (net.outgoing k).softmax (fun a' ↦ (v k a' + V a') / μ k) a :=
    Finset.sum_congr rfl fun a ha ↦ nrlLinkProb_eq_softmax_of_mem net v μ V hVk hμk ha
  rw [hcongr, Finset.sum_softmax hne]

/-- When $V$ satisfies the RL Bellman equation at link $k$ with $\mu \neq 0$ and $A(k)$ is
nonempty, the RL link choice probabilities over $A(k)$ sum to $1$. -/
theorem sum_rlLinkProb_outgoing [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) {k : L} (hVk : V k = rlBellmanRHS net v μ V k) (hμ : μ ≠ 0)
    (hne : (net.outgoing k).Nonempty) :
    ∑ a ∈ net.outgoing k, rlLinkProb net v μ V k a = 1 := by
  have hVk' : V k = nrlBellmanRHS net v (fun _ ↦ μ) V k := by
    rw [hVk, rlBellmanRHS_def, nrlBellmanRHS_def]
  simp_rw [← nrlLinkProb_const]; exact sum_nrlLinkProb_outgoing net v (fun _ ↦ μ) V hVk' hμ hne

/-- The full sum of `nrlLinkProb net v μ V k` over `L` equals the sum over `net.outgoing k`. -/
theorem sum_nrlLinkProb_univ_eq_sum_outgoing [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ) (k : L) :
    ∑ a : L, nrlLinkProb net v μ V k a = ∑ a ∈ net.outgoing k, nrlLinkProb net v μ V k a := by
  simp only [nrlLinkProb_def, Finset.sum_ite_mem, Finset.univ_inter, Finset.inter_self]

/-- The full sum of `rlLinkProb net v μ V k` over `L` equals the sum over `net.outgoing k`. -/
theorem sum_rlLinkProb_univ_eq_sum_outgoing [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) (k : L) :
    ∑ a : L, rlLinkProb net v μ V k a = ∑ a ∈ net.outgoing k, rlLinkProb net v μ V k a := by
  simp_rw [← nrlLinkProb_const]; exact sum_nrlLinkProb_univ_eq_sum_outgoing net v (fun _ ↦ μ) V k

/-- When $V$ satisfies the NRL Bellman equation at link $k$ with $\mu_k \neq 0$ and $A(k)$ is
nonempty, the full row sum $\sum_{a \in L} P(a \mid k)$ equals $1$. -/
theorem sum_nrlLinkProb_univ [Fintype L] [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) {k : L} (hVk : V k = nrlBellmanRHS net v μ V k) (hμk : μ k ≠ 0)
    (hne : (net.outgoing k).Nonempty) :
    ∑ a : L, nrlLinkProb net v μ V k a = 1 := by
  rw [sum_nrlLinkProb_univ_eq_sum_outgoing, sum_nrlLinkProb_outgoing net v μ V hVk hμk hne]

/-- When $V$ satisfies the RL Bellman equation at link $k$ with $\mu \neq 0$ and $A(k)$ is
nonempty, the full row sum $\sum_{a \in L} P(a \mid k)$ equals $1$. -/
theorem sum_rlLinkProb_univ [Fintype L] [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) {k : L} (hVk : V k = rlBellmanRHS net v μ V k) (hμ : μ ≠ 0)
    (hne : (net.outgoing k).Nonempty) :
    ∑ a : L, rlLinkProb net v μ V k a = 1 := by
  have hVk' : V k = nrlBellmanRHS net v (fun _ ↦ μ) V k := by
    rw [hVk, rlBellmanRHS_def, nrlBellmanRHS_def]
  simp_rw [← nrlLinkProb_const]; exact sum_nrlLinkProb_univ net v (fun _ ↦ μ) V hVk' hμ hne

/-- At `net.dest`, the full row sum of NRL link choice probabilities is $0$. -/
theorem sum_nrlLinkProb_dest [Fintype L] [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) : ∑ a : L, nrlLinkProb net v μ V net.dest a = 0 := by simp

/-- At `net.dest`, the full row sum of RL link choice probabilities is $0$. -/
theorem sum_rlLinkProb_dest [Fintype L] [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) : ∑ a : L, rlLinkProb net v μ V net.dest a = 0 := by simp

/-- If $V$ satisfies the NRL Bellman equation at all non-destination links ($k \neq d$) with
$\mu_k \neq 0$, then `nrlTransitionMatrix net v μ V` is row-substochastic. -/
theorem isRowSubstochastic_nrlTransitionMatrix [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) (hμ : ∀ k ≠ net.dest, μ k ≠ 0) :
    (nrlTransitionMatrix net v μ V).IsRowSubstochastic := by
  refine ⟨fun k a ↦ ?_, fun k ↦ ?_⟩
  · rw [nrlTransitionMatrix_apply]; exact nrlLinkProb_nonneg net v μ V k a
  · simp only [nrlTransitionMatrix_apply]
    by_cases hk : k = net.dest
    · subst hk; simp
    · rw [sum_nrlLinkProb_univ_eq_sum_outgoing]
      rcases (net.outgoing k).eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · rw [sum_nrlLinkProb_outgoing net v μ V (hV k hk) (hμ k hk) hne]

/-- If $V$ satisfies the RL Bellman equation at all non-destination links ($k \neq d$) with
$\mu \neq 0$, then `rlTransitionMatrix net v μ V` is row-substochastic. -/
theorem isRowSubstochastic_rlTransitionMatrix [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k) :
    (rlTransitionMatrix net v μ V).IsRowSubstochastic := by
  have hV' : ∀ k ≠ net.dest, V k = nrlBellmanRHS net v (fun _ ↦ μ) V k :=
    fun k hk ↦ by rw [hV k hk, rlBellmanRHS_def, nrlBellmanRHS_def]
  rw [← nrlTransitionMatrix_const]
  exact isRowSubstochastic_nrlTransitionMatrix net v (fun _ ↦ μ) V hV' (fun _ _ ↦ hμ)

/-- Independence from Irrelevant Alternatives (IIA) odds-ratio identity for the NRL model. -/
theorem nrlLinkProb_div_nrlLinkProb_eq [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) {k a₁ a₂ : L} (ha₁ : a₁ ∈ net.outgoing k)
    (ha₂ : a₂ ∈ net.outgoing k) :
    nrlLinkProb net v μ V k a₁ / nrlLinkProb net v μ V k a₂ =
      Real.exp ((v k a₁ + V a₁ - (v k a₂ + V a₂)) / μ k) := by
  rw [nrlLinkProb_def, ite_eq_left ha₁, nrlLinkProb_def,
    ite_eq_left ha₂, ← Real.exp_sub, ← sub_div]
  ring_nf

/-- Independence from Irrelevant Alternatives (IIA) odds-ratio identity for the RL model: for any
$a_1, a_2 \in A(k)$, $P(a_1 \mid k) / P(a_2 \mid k) =
\exp(((v(a_1 \mid k) + V(a_1)) - (v(a_2 \mid k) + V(a_2))) / \mu)$. -/
theorem rlLinkProb_div_rlLinkProb_eq [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) {k a₁ a₂ : L} (ha₁ : a₁ ∈ net.outgoing k)
    (ha₂ : a₂ ∈ net.outgoing k) :
    rlLinkProb net v μ V k a₁ / rlLinkProb net v μ V k a₂ =
      Real.exp ((v k a₁ + V a₁ - (v k a₂ + V a₂)) / μ) := by
  simp_rw [← nrlLinkProb_const]; exact nrlLinkProb_div_nrlLinkProb_eq net v (fun _ ↦ μ) V ha₁ ha₂

/-- If every link transition probability `P k a` is nonnegative, then `pathChoiceProb P σ` is
nonnegative for any path `σ`. -/
theorem pathChoiceProb_nonneg {P : L → L → ℝ} (hP : ∀ k a, 0 ≤ P k a) (σ : List L) :
    0 ≤ pathChoiceProb P σ := by
  rw [pathChoiceProb_def]
  refine List.prod_nonneg fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
  exact hP p.1 p.2

/-- If `σ` is a complete path in `net`, then its NRL path choice probability is strictly
positive. -/
theorem pathChoiceProb_nrlLinkProb_pos [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) {σ : List L} (hσ : net.IsCompletePath σ) :
    0 < pathChoiceProb (nrlLinkProb net v μ V) σ := by
  rw [pathChoiceProb_def]
  refine List.prod_pos fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  exact nrlLinkProb_pos_of_mem net v μ V
    (RouteNetwork.isConnectedPair_iff.mp (RouteNetwork.isCompletePath_iff.mp hσ p hp))

/-- If `σ` is a complete path in `net`, then its RL path choice probability is strictly
positive. -/
theorem pathChoiceProb_rlLinkProb_pos [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) {σ : List L} (hσ : net.IsCompletePath σ) :
    0 < pathChoiceProb (rlLinkProb net v μ V) σ := by
  rw [← nrlLinkProb_const]; exact pathChoiceProb_nrlLinkProb_pos net v (fun _ ↦ μ) V hσ

/-- Telescoping identity for the RL path choice probability along any nonempty complete path
`k₀ :: rest`. -/
theorem pathChoiceProb_rlLinkProb_cons_eq_exp [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) (k₀ : L) (rest : List L)
    (hσ : net.IsCompletePath (k₀ :: rest)) :
    pathChoiceProb (rlLinkProb net v μ V) (k₀ :: rest) =
      Real.exp
        ((pathUtility v (k₀ :: rest) +
            V ((k₀ :: rest).getLast (List.cons_ne_nil k₀ rest)) - V k₀) / μ) := by
  induction rest generalizing k₀ with
  | nil => simp
  | cons k₁ rest' ih =>
    rcases (net.isCompletePath_cons_cons_iff k₀ k₁ rest').mp hσ with ⟨hk₁, hrest'⟩
    rw [pathChoiceProb_cons_cons, ih k₁ hrest', rlLinkProb_def, ite_eq_left hk₁,
      ← Real.exp_add, pathUtility_cons_cons]
    congr 1
    have hlast :
        (k₀ :: k₁ :: rest').getLast (List.cons_ne_nil k₀ (k₁ :: rest')) =
          (k₁ :: rest').getLast (List.cons_ne_nil k₁ rest') :=
      List.getLast_cons (List.cons_ne_nil k₁ rest')
    rw [hlast, ← add_div]
    ring

/-- Telescoping identity for the RL path choice probability along any complete path
$\sigma = k_0 :: \text{rest}$ with terminal link $\sigma.\text{getLast?} = \text{some }
k_{\mathcal{T}}$:
$P(\sigma) = \exp((\text{pathUtility}(v, \sigma) + V(k_{\mathcal{T}}) - V(k_0)) / \mu)$. -/
theorem pathChoiceProb_rlLinkProb_eq_exp [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) {σ : List L} {k₀ k_T : L} {rest : List L} (hhead : σ = k₀ :: rest)
    (hlast : σ.getLast? = some k_T) (hσ : net.IsCompletePath σ) :
    pathChoiceProb (rlLinkProb net v μ V) σ =
      Real.exp ((pathUtility v σ + V k_T - V k₀) / μ) := by
  subst hhead
  have hgetLast : (k₀ :: rest).getLast (List.cons_ne_nil k₀ rest) = k_T := by
    have hsome :
        some ((k₀ :: rest).getLast (List.cons_ne_nil k₀ rest)) = some k_T := by
      rw [← List.getLast?_eq_some_getLast (List.cons_ne_nil k₀ rest), hlast]
    exact Option.some.inj hsome
  rw [pathChoiceProb_rlLinkProb_cons_eq_exp net v μ V k₀ rest hσ, hgetLast]

/-- For a complete path $\sigma = k_0 :: \text{rest}$ ending at $k_{\mathcal{T}} = d$ under
$V(d) = 0$, the RL path choice probability simplifies to
$\exp(\text{pathUtility}(v, \sigma) / \mu) / Z_{k_0}$. -/
theorem pathChoiceProb_rlLinkProb_dest_eq_div [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) {σ : List L} {k₀ : L} {rest : List L}
    (hhead : σ = k₀ :: rest) (hlast : σ.getLast? = some net.dest) (hσ : net.IsCompletePath σ)
    (hVd : V net.dest = 0) :
    pathChoiceProb (rlLinkProb net v μ V) σ =
      Real.exp (pathUtility v σ / μ) / rlExpValue μ V k₀ := by
  rw [pathChoiceProb_rlLinkProb_eq_exp net v μ V hhead hlast hσ, hVd, add_zero, rlExpValue_apply,
    ← Real.exp_sub, sub_div]

/-- Over an empty path set $\Omega^{ka} = \emptyset$, `enumeratedReachingProb` is $0$. -/
@[simp, grind =]
theorem enumeratedReachingProb_empty (P : L → L → ℝ) :
    enumeratedReachingProb P ∅ = 0 := by
  rw [enumeratedReachingProb_def, Finset.sum_empty]

/-- Over a singleton path set $\Omega^{ka} = \{\sigma\}$, `enumeratedReachingProb` equals
`pathChoiceProb P σ`. -/
@[simp, grind =]
theorem enumeratedReachingProb_singleton (P : L → L → ℝ) (σ : List L) :
    enumeratedReachingProb P {σ} = pathChoiceProb P σ := by
  rw [enumeratedReachingProb_def, Finset.sum_singleton]

/-- If all link transition probabilities are nonnegative, then `enumeratedReachingProb P Ω_ka` is
nonnegative. -/
theorem enumeratedReachingProb_nonneg {P : L → L → ℝ} (hP : ∀ k a, 0 ≤ P k a)
    (Ω_ka : Finset (List L)) : 0 ≤ enumeratedReachingProb P Ω_ka := by
  rw [enumeratedReachingProb_def]; exact Finset.sum_nonneg fun σ _ ↦ pathChoiceProb_nonneg hP σ

/-- Every individual path probability $P(\sigma)$ for $\sigma \in \Omega^{ka}$ is bounded above by
`enumeratedReachingProb P Ω_ka` when link probabilities are nonnegative. -/
theorem pathChoiceProb_le_enumeratedReachingProb {P : L → L → ℝ} (hP : ∀ k a, 0 ≤ P k a)
    {Ω_ka : Finset (List L)} {σ : List L} (hσ : σ ∈ Ω_ka) :
    pathChoiceProb P σ ≤ enumeratedReachingProb P Ω_ka := by
  rw [enumeratedReachingProb_def]
  exact Finset.single_le_sum (fun τ _ ↦ pathChoiceProb_nonneg hP τ) hσ

/-! ### 4a. Equation (4): First-Hitting Path Enumeration and Neumann Series Bridge -/

/-- Structural properties of any path $\sigma \in \mathrm{firstHitPaths}\ k\ a\ t$: `σ` is nonempty,
starts at `k`, ends at `a`, has length `t + 1`, and is complete in `net`. -/
theorem firstHitPaths_spec [DecidableEq L] (net : RouteNetwork L) {k a : L} {t : ℕ}
    {σ : List L} (hσ : σ ∈ firstHitPaths net k a t) :
    σ ≠ [] ∧ σ.head? = some k ∧ σ.getLast? = some a ∧ σ.length = t + 1 ∧
      net.IsCompletePath σ := by
  induction t generalizing k σ with
  | zero =>
    rw [firstHitPaths_zero] at hσ
    split_ifs at hσ with hka
    · subst hka
      rw [Finset.mem_singleton] at hσ; subst hσ
      exact ⟨by simp, rfl, rfl, rfl, net.isCompletePath_singleton _⟩
    · simp at hσ
  | succ t ih =>
    by_cases hka : k = a
    · subst hka; simp at hσ
    · rw [firstHitPaths_succ_of_ne net hka, Finset.mem_biUnion] at hσ
      rcases hσ with ⟨b, hb, hmem⟩
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨τ, hτ, rfl⟩
      rcases ih hτ with ⟨hτ_ne, hτ_head, hτ_last, hτ_len, hτ_comp⟩
      rcases List.exists_cons_of_ne_nil hτ_ne with ⟨b', rest, hτ_eq⟩
      have hbb' : b = b' := by
        have := hτ_head; rw [hτ_eq] at this; exact Option.some.inj this.symm
      subst hbb'
      refine ⟨List.cons_ne_nil k _, rfl, ?_, by simp [hτ_len], ?_⟩
      · simpa [hτ_eq, List.getLast?_cons_cons] using hτ_last
      · rw [hτ_eq]; exact (net.isCompletePath_cons_cons_iff k b rest).mpr ⟨hb, hτ_eq ▸ hτ_comp⟩

private theorem firstHitPaths_biUnion_pairwiseDisjoint [DecidableEq L] (net : RouteNetwork L)
    (k a : L) (t : ℕ) :
    (net.outgoing k : Set L).PairwiseDisjoint
      fun b ↦ (firstHitPaths net b a t).image (k :: ·) := by
  intro b₁ _ b₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro σ h₁ h₂
  rw [Finset.mem_image] at h₁ h₂
  rcases h₁ with ⟨τ₁, hτ₁, rfl⟩
  rcases h₂ with ⟨τ₂, hτ₂, heq⟩
  have h1 := (firstHitPaths_spec net hτ₁).2.1
  have h2 := (firstHitPaths_spec net hτ₂).2.1
  have hτeq : τ₁ = τ₂ := (List.cons.inj heq).2.symm
  rw [hτeq, h2] at h1
  exact hne (Option.some.inj h1).symm

/-- **Finite-horizon Equation (4) correspondence**: when `P` is supported on `net.outgoing`, the
sum of path choice probabilities over `firstHitPaths net k a t` equals the `(k, a)` entry of
`(Q^a) ^ t`, i.e., `(((absorbedTransitionMatrix P a) ^ t) *ᵥ targetIndicator a) k`. -/
theorem enumeratedReachingProb_firstHitPaths_eq_pow_mulVec [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) {P : Matrix L L ℝ} (hsupp : net.SupportsMatrix (fun k b ↦ P k b))
    (k a : L) (t : ℕ) :
    enumeratedReachingProb (fun i j ↦ P i j) (firstHitPaths net k a t) =
      ((absorbedTransitionMatrix P a ^ t) *ᵥ targetIndicator a) k := by
  induction t generalizing k with
  | zero =>
    rw [enumeratedReachingProb_def, firstHitPaths_zero, pow_zero, Matrix.one_mulVec,
      targetIndicator_apply]
    split_ifs <;> simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    by_cases hka : k = a
    · subst hka
      rw [enumeratedReachingProb_def, firstHitPaths_succ_self, Finset.sum_empty,
        Matrix.mulVec, dotProduct]
      simp [absorbedTransitionMatrix_apply]
    · rw [enumeratedReachingProb_def, firstHitPaths_succ_of_ne net hka,
        Finset.sum_biUnion (firstHitPaths_biUnion_pairwiseDisjoint net k a t)]
      have hterm (b : L) (hb : b ∈ net.outgoing k) :
          ∑ σ ∈ (firstHitPaths net b a t).image (k :: ·),
              pathChoiceProb (fun i j ↦ P i j) σ =
            P k b * ((absorbedTransitionMatrix P a ^ t) *ᵥ targetIndicator a) b := by
        rw [Finset.sum_image (fun x _ y _ hxy ↦ (List.cons.inj hxy).2)]
        have hstep :
            ∑ τ ∈ firstHitPaths net b a t, pathChoiceProb (fun i j ↦ P i j) (k :: τ) =
              ∑ τ ∈ firstHitPaths net b a t, P k b * pathChoiceProb (fun i j ↦ P i j) τ := by
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          have hspec := firstHitPaths_spec net hτ
          rcases List.exists_cons_of_ne_nil hspec.1 with ⟨b', rest, hτ_eq⟩
          have hbb' : b = b' := by
            have := hspec.2.1; rw [hτ_eq] at this; exact Option.some.inj this.symm
          subst hbb'
          rw [hτ_eq, pathChoiceProb_cons_cons]
        rw [hstep, ← Finset.mul_sum, ← enumeratedReachingProb_def, ih b]
      rw [Finset.sum_congr rfl hterm, Matrix.mulVec, dotProduct]
      simp only [absorbedTransitionMatrix_apply, hka, ↓reduceIte]
      refine Finset.sum_subset (Finset.subset_univ (net.outgoing k)) fun b _ hb ↦ ?_
      rw [RouteNetwork.supportsMatrix_iff.mp hsupp k b hb, zero_mul]

/-- **Infinite-horizon Equation (4) Neumann-series identity**: when `P` is supported on
`net.outgoing` and `Matrix.perronRoot (absorbedTransitionMatrix P a) < 1`, the enumerated
`t`-step first-hitting path probabilities `enumeratedReachingProb P (firstHitPaths net k a t)`
are summable with infinite sum equal to `reachingProb P k a`. -/
theorem hasSum_enumeratedReachingProb_firstHitPaths [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) {P : Matrix L L ℝ} (hsupp : net.SupportsMatrix (fun k b ↦ P k b))
    {k a : L} (hρ : Matrix.perronRoot (absorbedTransitionMatrix P a) < 1) :
    HasSum (fun t : ℕ ↦ enumeratedReachingProb (fun i j ↦ P i j) (firstHitPaths net k a t))
      (reachingProb P k a) := by
  have hsum :
      HasSum (fun t : ℕ ↦ ((absorbedTransitionMatrix P a) ^ t) k a)
        ((1 - absorbedTransitionMatrix P a)⁻¹ k a) := by
    simpa only [inv_one, one_pow, one_mul, one_smul] using
      Matrix.hasSum_inv_smul_one_sub_apply hρ k a
  have hvec (t : ℕ) :
      ((absorbedTransitionMatrix P a ^ t) *ᵥ targetIndicator a) k =
        ((absorbedTransitionMatrix P a) ^ t) k a := by
    simp [Matrix.mulVec, dotProduct, targetIndicator_apply]
  have hr : reachingProb P k a = (1 - absorbedTransitionMatrix P a)⁻¹ k a := by
    rw [reachingProb_def, reachingProbVec_def]
    simp [Matrix.mulVec, dotProduct, targetIndicator_apply]
  rw [hr]
  simpa only [enumeratedReachingProb_firstHitPaths_eq_pow_mulVec net hsupp k a, hvec] using hsum

/-! ### 4b. Finite Acyclic Route Networks: Bellman Uniqueness, Existence, and Closed-Form LSE -/

private theorem firstHitPaths_rank_bound [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (σ : L ≃ Fin (Fintype.card L)) (hσ : ∀ ⦃u v : L⦄, net.toDigraph.Adj u v → σ u < σ v)
    {k a : L} {t : ℕ} {τ : List L} (hτ : τ ∈ firstHitPaths net k a t) :
    (σ k : ℕ) + t ≤ (σ a : ℕ) := by
  induction t generalizing k τ with
  | zero =>
    rw [firstHitPaths_zero] at hτ
    split_ifs at hτ with hka
    · subst hka; omega
    · simp at hτ
  | succ t ih =>
    by_cases hka : k = a
    · subst hka; simp at hτ
    · rw [firstHitPaths_succ_of_ne net hka, Finset.mem_biUnion] at hτ
      rcases hτ with ⟨b, hb, hmem⟩
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨τ', hτ', _⟩
      have hkb : (σ k : ℕ) < (σ b : ℕ) := hσ ((net.toDigraph_adj k b).mpr hb)
      have hba := ih hτ'
      omega

/-- On a finite acyclic route network, `firstHitPaths net k a t = ∅` for all
`t ≥ Fintype.card L`. -/
theorem firstHitPaths_eq_empty_of_card_le [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic) (k a : L) {t : ℕ} (ht : Fintype.card L ≤ t) :
    firstHitPaths net k a t = ∅ := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  rw [Finset.eq_empty_iff_forall_notMem]
  intro τ hτ
  have hle := firstHitPaths_rank_bound net σ hσ hτ
  have hlt := (σ a).isLt
  omega

/-- On a finite route network, `completePathsToDest net net.dest = {[net.dest]}`. -/
@[simp]
theorem completePathsToDest_dest [Fintype L] [DecidableEq L] (net : RouteNetwork L) :
    completePathsToDest net net.dest = {[net.dest]} := by
  rw [completePathsToDest_def]
  ext τ
  rw [Finset.mem_biUnion, Finset.mem_singleton]
  constructor
  · rintro ⟨t, _, hτ⟩
    cases t with
    | zero => simpa [firstHitPaths_zero] using hτ
    | succ t => simp at hτ
  · rintro rfl
    refine ⟨0, Finset.mem_range.mpr (Fintype.card_pos_iff.mpr ⟨net.dest⟩), ?_⟩
    simp [firstHitPaths_zero]

/-- On a finite acyclic route network, `completePathsToDest net k` for `k ≠ net.dest` satisfies
the one-step decomposition over `completePathsToDest net b` for `b ∈ net.outgoing k`. -/
theorem completePathsToDest_eq_biUnion_of_ne [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic) {k : L} (hk : k ≠ net.dest) :
    completePathsToDest net k =
      (net.outgoing k).biUnion fun b ↦ (completePathsToDest net b).image (k :: ·) := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  rw [completePathsToDest_def]
  ext τ
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, completePathsToDest_def]
  constructor
  · rintro ⟨t, ht, hτ⟩
    cases t with
    | zero => simp [firstHitPaths_zero, hk] at hτ
    | succ t =>
      rw [firstHitPaths_succ_of_ne net hk, Finset.mem_biUnion] at hτ
      rcases hτ with ⟨b, hb, hmem⟩
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨τ', hτ', rfl⟩
      exact ⟨b, hb, τ', ⟨t, by omega, hτ'⟩, rfl⟩
  · rintro ⟨b, hb, τ', ⟨t, ht, hτ'⟩, rfl⟩
    have hkb : (σ k : ℕ) < (σ b : ℕ) := hσ ((net.toDigraph_adj k b).mpr hb)
    have hle := firstHitPaths_rank_bound net σ hσ hτ'
    have hlt := (σ net.dest).isLt
    refine ⟨t + 1, by omega, ?_⟩
    rw [firstHitPaths_succ_of_ne net hk, Finset.mem_biUnion]
    exact ⟨b, hb, Finset.mem_image.mpr ⟨τ', hτ', rfl⟩⟩

private theorem completePathsToDest_biUnion_pairwiseDisjoint [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (k : L) :
    (net.outgoing k : Set L).PairwiseDisjoint
      fun b ↦ (completePathsToDest net b).image (k :: ·) := by
  intro b₁ _ b₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro σ h₁ h₂
  rw [Finset.mem_image] at h₁ h₂
  rcases h₁ with ⟨τ₁, hτ₁, rfl⟩
  rcases h₂ with ⟨τ₂, hτ₂, heq⟩
  rw [completePathsToDest_def, Finset.mem_biUnion] at hτ₁ hτ₂
  rcases hτ₁ with ⟨t₁, _, ht₁⟩
  rcases hτ₂ with ⟨t₂, _, ht₂⟩
  have h1 := (firstHitPaths_spec net ht₁).2.1
  have h2 := (firstHitPaths_spec net ht₂).2.1
  have hτeq : τ₁ = τ₂ := (List.cons.inj heq).2.symm
  rw [hτeq, h2] at h1
  exact hne (Option.some.inj h1).symm

/-- Structural properties of any path in `completePathsToDest net k`. -/
theorem completePathsToDest_spec [Fintype L] [DecidableEq L] (net : RouteNetwork L) {k : L}
    {τ : List L} (hτ : τ ∈ completePathsToDest net k) :
    τ ≠ [] ∧ τ.head? = some k ∧ τ.getLast? = some net.dest ∧ net.IsCompletePath τ := by
  rw [completePathsToDest_def, Finset.mem_biUnion] at hτ
  rcases hτ with ⟨t, _, ht⟩
  have hsp := firstHitPaths_spec net ht
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2⟩

/-- On a finite acyclic route network, if `k` can reach `net.dest` in `net.toDigraph`, then
`completePathsToDest net k` is nonempty. -/
theorem completePathsToDest_nonempty [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic) {k : L}
    (hreach : Relation.ReflTransGen net.toDigraph.Adj k net.dest) :
    (completePathsToDest net k).Nonempty := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => rw [completePathsToDest_dest]; exact Finset.singleton_nonempty _
  | @head x y hxy _ ih =>
    have hx_ne : x ≠ net.dest := by
      rintro rfl; exact net.not_toDigraph_adj_dest y hxy
    rcases ih with ⟨τ, hτ⟩
    refine ⟨x :: τ, ?_⟩
    rw [completePathsToDest_eq_biUnion_of_ne net hacyc hx_ne, Finset.mem_biUnion]
    exact ⟨y, (net.toDigraph_adj x y).mp hxy, Finset.mem_image.mpr ⟨τ, hτ, rfl⟩⟩

/-- On a finite acyclic route network, `completePathsToDest net k` consists precisely of all
complete paths starting at `k` and ending at `net.dest`. -/
theorem mem_completePathsToDest_iff [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic) (k : L) (τ : List L) :
    τ ∈ completePathsToDest net k ↔
      net.IsCompletePath τ ∧ τ.head? = some k ∧ τ.getLast? = some net.dest := by
  refine ⟨fun hτ ↦ let h := completePathsToDest_spec net hτ; ⟨h.2.2.2, h.2.1, h.2.2.1⟩, ?_⟩
  rintro ⟨hcomp, hhead, hlast⟩
  induction τ generalizing k with
  | nil => simp at hhead
  | cons x rest ih =>
    have hkx : x = k := Option.some.inj hhead
    subst hkx
    cases rest with
    | nil =>
      have hxd : x = net.dest := Option.some.inj hlast
      subst hxd; simp
    | cons y rest' =>
      rcases (net.isCompletePath_cons_cons_iff x y rest').mp hcomp with ⟨hy, hrest⟩
      have hxd : x ≠ net.dest := by
        rintro rfl; simp at hy
      have hlast' : (y :: rest').getLast? = some net.dest := by
        simpa [List.getLast?_cons_cons] using hlast
      have hy_mem := ih y hrest rfl hlast'
      rw [completePathsToDest_eq_biUnion_of_ne net hacyc hxd, Finset.mem_biUnion]
      exact ⟨y, hy, Finset.mem_image.mpr ⟨y :: rest', hy_mem, rfl⟩⟩

/-- Closed-form Recursive Logit value function on a finite acyclic route network:
$V(k) = \mu \ln \sum_{\tau \in \Omega^k} \exp(v(\tau)/\mu)$ over `completePathsToDest net k`. -/
noncomputable def rlDAGValue [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : ℝ) (k : L) : ℝ :=
  μ * (completePathsToDest net k).logSumExp (fun τ ↦ pathUtility v τ / μ)

/-- Definitional expansion of `rlDAGValue`. -/
theorem rlDAGValue_def [Fintype L] [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (k : L) :
    rlDAGValue net v μ k =
      μ * (completePathsToDest net k).logSumExp (fun τ ↦ pathUtility v τ / μ) := by rfl

/-- On any finite acyclic route network where every link reaches `net.dest` and $\mu \neq 0$,
`rlDAGValue net v μ` satisfies the zero-terminal RL Bellman equation `SatisfiesRLBellman`. -/
theorem satisfiesRLBellman_rlDAGValue [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest)
    (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    SatisfiesRLBellman net v μ (rlDAGValue net v μ) := by
  rw [satisfiesRLBellman_iff]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [rlDAGValue_def, rlBellmanRHS_def]
    congr 1
    rw [Finset.logSumExp_def, Finset.logSumExp_def]
    congr 1
    rw [completePathsToDest_eq_biUnion_of_ne net hacyc hk,
      Finset.sum_biUnion (completePathsToDest_biUnion_pairwiseDisjoint net k)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_image (fun x _ y _ hxy ↦ (List.cons.inj hxy).2)]
    have hstep :
        ∑ τ ∈ completePathsToDest net b, Real.exp (pathUtility v (k :: τ) / μ) =
          Real.exp (v k b / μ) *
            ∑ τ ∈ completePathsToDest net b, Real.exp (pathUtility v τ / μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hsp := completePathsToDest_spec net hτ
      rcases List.exists_cons_of_ne_nil hsp.1 with ⟨b', rest, hτ_eq⟩
      have hbb' : b = b' := by
        have := hsp.2.1; rw [hτ_eq] at this; exact Option.some.inj this.symm
      subst hbb'
      rw [hτ_eq, pathUtility_cons_cons, add_div, Real.exp_add]
    rw [hstep]
    have hne_b := completePathsToDest_nonempty net hacyc (hreach b)
    rw [← Finset.exp_logSumExp hne_b, ← Real.exp_add]
    congr 1
    rw [rlDAGValue_def, add_div, mul_div_cancel_left₀ _ hμ]
  · rw [rlDAGValue_def, completePathsToDest_dest, Finset.logSumExp_singleton, pathUtility_singleton,
      zero_div, mul_zero]

/-- **Uniqueness of NRL (and hence RL) Bellman solutions on a finite acyclic route network**: any
two value functions satisfying `SatisfiesNRLBellmanWithBoundary` on a DAG are equal. -/
theorem eq_of_satisfiesNRLBellmanWithBoundary_of_isAcyclic [Finite L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic) (v : L → L → ℝ) (μ : L → ℝ) (V_dest : ℝ) {V₁ V₂ : L → ℝ}
    (hV₁ : SatisfiesNRLBellmanWithBoundary net v μ V_dest V₁)
    (hV₂ : SatisfiesNRLBellmanWithBoundary net v μ V_dest V₂) : V₁ = V₂ := by
  classical
  have : Fintype L := Fintype.ofFinite L
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  rw [satisfiesNRLBellmanWithBoundary_iff] at hV₁ hV₂
  have hrank : ∀ n : ℕ, ∀ k : L, Fintype.card L - (σ k : ℕ) ≤ n → V₁ k = V₂ k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hlt := (σ k).isLt
      omega
    | succ n ih =>
      intro k hk
      by_cases hkd : k = net.dest
      · subst hkd; exact hV₁.2.trans hV₂.2.symm
      · rw [hV₁.1 k hkd, hV₂.1 k hkd, nrlBellmanRHS_def, nrlBellmanRHS_def,
          Finset.logSumExp_def, Finset.logSumExp_def]
        congr 2
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hka : (σ k : ℕ) < (σ a : ℕ) := hσ ((net.toDigraph_adj k a).mpr ha)
        have hlt := (σ a).isLt
        rw [ih a (by omega)]
  ext k
  exact hrank (Fintype.card L) k (Nat.sub_le _ _)

/-- **Uniqueness of RL Bellman solutions on a finite acyclic route network**. -/
theorem eq_of_satisfiesRLBellmanWithBoundary_of_isAcyclic [Finite L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic) (v : L → L → ℝ) (μ V_dest : ℝ) {V₁ V₂ : L → ℝ}
    (hV₁ : SatisfiesRLBellmanWithBoundary net v μ V_dest V₁)
    (hV₂ : SatisfiesRLBellmanWithBoundary net v μ V_dest V₂) : V₁ = V₂ :=
  eq_of_satisfiesNRLBellmanWithBoundary_of_isAcyclic net hacyc v (fun _ ↦ μ) V_dest
    ((satisfiesNRLBellmanWithBoundary_const_iff net v μ V_dest V₁).mpr hV₁)
    ((satisfiesNRLBellmanWithBoundary_const_iff net v μ V_dest V₂).mpr hV₂)

/-- On any finite acyclic route network where every link reaches `net.dest` and $\mu \neq 0$,
any solution `V` to `SatisfiesRLBellman` equals the closed-form `rlDAGValue net v μ`. -/
theorem eq_rlDAGValue_of_satisfiesRLBellman [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest)
    (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) {V : L → ℝ}
    (hV : SatisfiesRLBellman net v μ V) : V = rlDAGValue net v μ :=
  eq_of_satisfiesRLBellmanWithBoundary_of_isAcyclic net hacyc v μ 0
    (satisfiesRLBellman_def net v μ V ▸ hV)
    (satisfiesRLBellman_def net v μ (rlDAGValue net v μ) ▸
      satisfiesRLBellman_rlDAGValue net hacyc hreach v hμ)

/-- Normalization of complete-path RL choice probabilities on a finite acyclic network:
$\sum_{\tau \in \Omega^k} P(\tau \mid k) = 1$. -/
theorem sum_pathChoiceProb_completePathsToDest [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest)
    (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) {V : L → ℝ}
    (hV : SatisfiesRLBellman net v μ V) (k : L) :
    ∑ τ ∈ completePathsToDest net k, pathChoiceProb (rlLinkProb net v μ V) τ = 1 := by
  have hV_eq := eq_rlDAGValue_of_satisfiesRLBellman net hacyc hreach v hμ hV
  have hterm (τ : List L) (hτ : τ ∈ completePathsToDest net k) :
      pathChoiceProb (rlLinkProb net v μ V) τ =
        Real.exp (pathUtility v τ / μ) / rlExpValue μ V k := by
    have hsp := completePathsToDest_spec net hτ
    rcases List.exists_cons_of_ne_nil hsp.1 with ⟨k₀, rest, hτ_eq⟩
    have hkk₀ : k = k₀ := by
      have := hsp.2.1; rw [hτ_eq] at this; exact Option.some.inj this.symm
    subst hkk₀
    exact pathChoiceProb_rlLinkProb_dest_eq_div net v μ V hτ_eq hsp.2.2.1 hsp.2.2.2
      (satisfiesRLBellman_iff.mp hV).2
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hZ : rlExpValue μ V k =
      ∑ τ ∈ completePathsToDest net k, Real.exp (pathUtility v τ / μ) := by
    rw [rlExpValue_apply, hV_eq, rlDAGValue_def, mul_div_cancel_left₀ _ hμ,
      Finset.exp_logSumExp (completePathsToDest_nonempty net hacyc (hreach k))]
  rw [← hZ]
  exact div_self (rlExpValue_pos μ V k).ne'

/-- **Constructive existence (and uniqueness) of NRL Bellman solutions on a finite acyclic route
network** via topological order recursion. -/
theorem exists_satisfiesNRLBellmanWithBoundary_of_isAcyclic [Finite L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic) (v : L → L → ℝ) (μ : L → ℝ) (V_dest : ℝ) :
    ∃! V : L → ℝ, SatisfiesNRLBellmanWithBoundary net v μ V_dest V := by
  classical
  have : Fintype L := Fintype.ofFinite L
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  let rank : L → ℕ := fun k ↦ Fintype.card L - (σ k : ℕ)
  have hwf : WellFounded (InvImage (· < ·) rank) := InvImage.wf rank Nat.lt_wfRel.wf
  let step (k : L) (rec : ∀ a : L, InvImage (· < ·) rank a k → ℝ) : ℝ :=
    if k = net.dest then V_dest
    else μ k * (net.outgoing k).logSumExp fun a ↦
      if ha : a ∈ net.outgoing k then
        (v k a + rec a (by
          have hka : (σ k : ℕ) < (σ a : ℕ) := hσ ((net.toDigraph_adj k a).mpr ha)
          have hlt := (σ a).isLt
          change Fintype.card L - (σ a : ℕ) < Fintype.card L - (σ k : ℕ)
          omega)) / μ k
      else 0
  let V : L → ℝ := hwf.fix step
  have hV : SatisfiesNRLBellmanWithBoundary net v μ V_dest V := by
    rw [satisfiesNRLBellmanWithBoundary_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · conv_lhs => rw [show V k = hwf.fix step k from rfl, hwf.fix_eq]
      dsimp only [step]
      rw [ite_eq_right hk, nrlBellmanRHS_def]
      congr 1
      rw [Finset.logSumExp_def, Finset.logSumExp_def]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [dite_eq_left ha]
    · conv_lhs => rw [show V net.dest = hwf.fix step net.dest from rfl, hwf.fix_eq]
      simp [step]
  exact ⟨V, hV, fun V' hV' ↦
    eq_of_satisfiesNRLBellmanWithBoundary_of_isAcyclic net hacyc v μ V_dest hV' hV⟩

/-! ### 5. Section 5.1 Borlänge Specifications -/

/-- `leftTurnDummy` is always nonnegative. -/
theorem leftTurnDummy_nonneg (angle : ℝ) : 0 ≤ leftTurnDummy angle := by
  rw [leftTurnDummy_def]; split_ifs <;> norm_num

/-- `uTurnDummy` is always nonnegative. -/
theorem uTurnDummy_nonneg (angle : ℝ) : 0 ≤ uTurnDummy angle := by
  rw [uTurnDummy_def]; split_ifs <;> norm_num

/-- A single turn angle cannot simultaneously trigger both `leftTurnDummy` and `uTurnDummy`. -/
theorem leftTurnDummy_mul_uTurnDummy_eq_zero (angle : ℝ) :
    leftTurnDummy angle * uTurnDummy angle = 0 := by
  rw [leftTurnDummy_def, uTurnDummy_def]
  split_ifs with h₁ h₂
  · linarith [h₁.2]
  · ring
  · ring
  · ring

/-- At $\boldsymbol{\theta} = 0$, the Borlänge link utility is zero. -/
@[simp, grind =]
theorem borlangeLinkUtility_zero (TT : L → ℝ) (angle : L → L → ℝ) (k a : L) :
    borlangeLinkUtility TT angle 0 k a = 0 := by simp [borlangeLinkUtility_def]

/-- Additivity of `borlangeLinkUtility` in $\boldsymbol{\theta}$. -/
theorem borlangeLinkUtility_add (TT : L → ℝ) (angle : L → L → ℝ) (θ₁ θ₂ : Fin 4 → ℝ)
    (k a : L) :
    borlangeLinkUtility TT angle (θ₁ + θ₂) k a =
      borlangeLinkUtility TT angle θ₁ k a + borlangeLinkUtility TT angle θ₂ k a := by
  simp only [borlangeLinkUtility_def, Pi.add_apply]; ring

/-- Scalar homogeneity of `borlangeLinkUtility` in $\boldsymbol{\theta}$. -/
theorem borlangeLinkUtility_smul (TT : L → ℝ) (angle : L → L → ℝ) (c : ℝ) (θ : Fin 4 → ℝ)
    (k a : L) :
    borlangeLinkUtility TT angle (c • θ) k a = c * borlangeLinkUtility TT angle θ k a := by
  simp only [borlangeLinkUtility_def, Pi.smul_apply, smul_eq_mul]; ring

/-- When travel times are nonnegative and all Borlänge coefficients are strictly negative
($\theta_i < 0$), `borlangeLinkUtility` is strictly negative (satisfying `HasNegativeUtilities`). -/
theorem borlangeLinkUtility_neg_of_neg {TT : L → ℝ} {angle : L → L → ℝ} {θ : Fin 4 → ℝ}
    (hTT : ∀ a, 0 ≤ TT a) (hθ : ∀ i, θ i < 0) (k a : L) :
    borlangeLinkUtility TT angle θ k a < 0 := by
  rw [borlangeLinkUtility_def, linkConstant_def]
  have h0 : θ 0 * TT a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hθ 0).le (hTT a)
  have h1 : θ 1 * leftTurnDummy (angle k a) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hθ 1).le (leftTurnDummy_nonneg (angle k a))
  have h2 : θ 2 * uTurnDummy (angle k a) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hθ 2).le (uTurnDummy_nonneg (angle k a))
  have h3 : θ 3 * 1 < 0 := by simpa using hθ 3
  linarith

/-- The Borlänge link utility bundled as an $\mathbb{R}$-linear map in $\boldsymbol{\theta} \in
\mathbb{R}^4$. -/
noncomputable def borlangeLinkUtilityLinearMap (TT : L → ℝ) (angle : L → L → ℝ) (k a : L) :
    (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun θ := borlangeLinkUtility TT angle θ k a
  map_add' θ₁ θ₂ := borlangeLinkUtility_add TT angle θ₁ θ₂ k a
  map_smul' c θ := by simp [borlangeLinkUtility_smul]

/-- Evaluation of `borlangeLinkUtilityLinearMap`. -/
@[simp, grind =]
theorem borlangeLinkUtilityLinearMap_apply (TT : L → ℝ) (angle : L → L → ℝ) (k a : L)
    (θ : Fin 4 → ℝ) :
    borlangeLinkUtilityLinearMap TT angle k a θ = borlangeLinkUtility TT angle θ k a := by rfl

/-- Every Borlänge NRL scale parameter $\mu_k(\boldsymbol{\alpha})$ is strictly positive. -/
theorem borlangeNRLScale_pos (TT LS OL : L → ℝ) (α : Fin 3 → ℝ) (k : L) :
    0 < borlangeNRLScale TT LS OL α k := by
  rw [borlangeNRLScale_def]; exact Real.exp_pos _

/-- Every Borlänge NRL scale parameter $\mu_k(\boldsymbol{\alpha})$ is nonzero. -/
theorem borlangeNRLScale_ne_zero (TT LS OL : L → ℝ) (α : Fin 3 → ℝ) (k : L) :
    borlangeNRLScale TT LS OL α k ≠ 0 := by
  rw [borlangeNRLScale_def]; exact Real.exp_ne_zero _

/-- When $\boldsymbol{\alpha} = 0$, the Borlänge NRL scale is identically $1$. -/
@[simp, grind =]
theorem borlangeNRLScale_zero (TT LS OL : L → ℝ) (k : L) :
    borlangeNRLScale TT LS OL 0 k = 1 := by simp [borlangeNRLScale_def]

/-- The natural logarithm of `borlangeNRLScale` recovers the linear predictor. -/
@[simp, grind =]
theorem log_borlangeNRLScale (TT LS OL : L → ℝ) (α : Fin 3 → ℝ) (k : L) :
    Real.log (borlangeNRLScale TT LS OL α k) = α 0 * TT k + α 1 * LS k + α 2 * OL k := by
  rw [borlangeNRLScale_def, Real.log_exp]

end

end Papers.arxiv_2204_12992
