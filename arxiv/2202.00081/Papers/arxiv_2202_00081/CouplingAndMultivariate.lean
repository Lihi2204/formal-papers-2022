module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v3),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.AffineRecurrence.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2202_00081.BellmanMatrixSeries
public import Papers.arxiv_2202_00081.Existence
public import Papers.arxiv_2202_00081.MarkovPrelims
public import Papers.arxiv_2202_00081.Operator
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ProductMeasure

/-!
# Couplings, Multivariate Fixed Point Equations, and Top Lyapunov Exponent

Formalizes Section 2.1 and Corollary 1 (`cor:multivariate`) of
Gerstenberg, Neininger, and Spiegel, *On solutions of the distributional Bellman equation*
(`arXiv:2202.00081v3`), using standard Lean axioms:

1. **Couplings and induced multivariate Bellman operator**: `couplingMarginals`, `indepCoupling`,
   `multivariateBellmanStep`, `multivariateBellmanOp`, `map_eval_multivariateBellmanOp`
   (the marginal connection identity), `fixedPoint_couplingMarginals_of_multivariateBellmanOp`
   (the marginal fixed-point projection), `couplingMatrix`, `couplingReward`, and
   `fixedPoint_multivariateBellmanOp_iff_distributional` (the multivariate fixed-point equation).
2. **Canonical i.i.d. coupling process and $n$-fold iteration**: `CouplingProcessSpace`,
   `couplingProcessMeasure`, `couplingRJ`, `bellmanPartialSeries`, and
   `iterate_multivariateBellmanOp_eq_law`.
3. **Corollary 1**: `hasLaw_bellmanIndex_chain`,
   `ae_summable_bellmanSeries_of_essential_logPlus`, `tfae_multivariateBellmanOp_existence`,
   `fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries`,
   `tendsto_iterate_multivariateBellmanOp_of_fixedPoint`,
   `unique_fixedPoint_multivariateBellmanOp`, `fixedPoint_couplingMarginals_eq_eval_map`, and
   `exists_unique_fixedPoint_multivariateBellmanOp_of_marginal`.
4. **Top Lyapunov exponent and $\ell^2$ op-norm witness**:
   `l2_opNorm_bellmanMatrixProd_ge`, `l2_opNorm_bellmanMatrixProd_le`,
   `iInf_topLyapunov_bellmanMatrix`, `hasNegativeTopLyapunov_bellmanMatrix`,
   `l2_opNorm_bellmanMatrix_const`, and `bellmanMatrix_const_l2_opNorm` (witnessing that
   `‖bellmanMatrix γ (fun _ : Fin 2 ↦ 0)‖ = √2 * γ > γ`, correcting the manuscript's
   induced Euclidean operator norm claim in Sections 2.1 and 3.3).
-/

public section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability WithLp
open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2202_00081

/-! ### 1. Couplings and Induced Multivariate Bellman Operator -/

section MultivariateOperator

variable {d : ℕ}

/-- Coordinate marginal pair laws extracted from a coupling `jointLaw`. -/
noncomputable def couplingMarginals (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    Fin d → ProbabilityMeasure (ℝ × Fin d) :=
  fun i ↦ jointLaw.map (Function.eval i)

/-- Definitional unfolding of `couplingMarginals`. -/
lemma couplingMarginals_def (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    couplingMarginals jointLaw = fun i ↦ jointLaw.map (Function.eval i) := by rfl

/-- Evaluation of `couplingMarginals` at state `i`. -/
@[simp, grind =]
lemma couplingMarginals_apply (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (i : Fin d) :
    couplingMarginals jointLaw i = jointLaw.map (Function.eval i) := by rfl

/-- Independence coupling `ProbabilityMeasure.pi pairLaw` of marginal pair laws. -/
noncomputable def indepCoupling (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    ProbabilityMeasure (Fin d → ℝ × Fin d) :=
  ProbabilityMeasure.pi pairLaw

/-- Definitional unfolding of `indepCoupling`. -/
lemma indepCoupling_def (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    indepCoupling pairLaw = ProbabilityMeasure.pi pairLaw := by rfl

/-- Underlying measure of `indepCoupling pairLaw`. -/
@[simp]
lemma toMeasure_indepCoupling (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    (indepCoupling pairLaw : Measure (Fin d → ℝ × Fin d)) =
      Measure.pi fun i ↦ (pairLaw i : Measure (ℝ × Fin d)) := by
  rw [indepCoupling_def, ProbabilityMeasure.toMeasure_pi]

/-- Coordinate marginals of `indepCoupling pairLaw` recover `pairLaw`. -/
theorem couplingMarginals_indepCoupling (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    couplingMarginals (indepCoupling pairLaw) = pairLaw := by
  ext1 i; apply ProbabilityMeasure.toMeasure_injective
  rw [couplingMarginals_apply, ProbabilityMeasure.toMeasure_map, toMeasure_indepCoupling,
    (measurePreserving_eval (fun k ↦ (pairLaw k : Measure (ℝ × Fin d))) i).map_eq]

/-- Pointwise multivariate Bellman update step `g ↦ (r_i + γ * g (j_i))_{i : Fin d}`. -/
def multivariateBellmanStep (γ : ℝ) (g : Fin d → ℝ) (rj : Fin d → ℝ × Fin d) : Fin d → ℝ :=
  fun i ↦ (rj i).1 + γ * g (rj i).2

/-- Definitional unfolding of `multivariateBellmanStep`. -/
lemma multivariateBellmanStep_def (γ : ℝ) (g : Fin d → ℝ) (rj : Fin d → ℝ × Fin d) :
    multivariateBellmanStep γ g rj = fun i ↦ (rj i).1 + γ * g (rj i).2 := by rfl

/-- Coordinate evaluation of `multivariateBellmanStep`. -/
@[simp, grind =]
lemma multivariateBellmanStep_apply (γ : ℝ) (g : Fin d → ℝ) (rj : Fin d → ℝ × Fin d) (i : Fin d) :
    multivariateBellmanStep γ g rj i = (rj i).1 + γ * g (rj i).2 := by rfl

/-- Continuity of `(g, rj) ↦ multivariateBellmanStep γ g rj`. -/
lemma continuous_multivariateBellmanStep (γ : ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ × Fin d) ↦
      multivariateBellmanStep γ p.1 p.2) := by
  refine continuous_pi fun i ↦
    (continuous_fst.comp ((continuous_apply i).comp continuous_snd)).add
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun p ↦ ?_))
  refine ContinuousAt.congr ((continuous_apply (p.2 i).2).comp continuous_fst).continuousAt ?_
  have hnhds : (fun q : (Fin d → ℝ) × (Fin d → ℝ × Fin d) ↦ (q.2 i).2) ⁻¹' {(p.2 i).2} ∈ 𝓝 p :=
    ((isOpen_discrete {(p.2 i).2}).preimage
      (continuous_snd.comp ((continuous_apply i).comp continuous_snd))).mem_nhds rfl
  filter_upwards [hnhds] with q (hq : (q.2 i).2 = (p.2 i).2)
  simp [hq]

/-- Borel measurability of `(g, rj) ↦ multivariateBellmanStep γ g rj`. -/
@[fun_prop]
lemma measurable_multivariateBellmanStep (γ : ℝ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ × Fin d) ↦
      multivariateBellmanStep γ p.1 p.2) :=
  (continuous_multivariateBellmanStep γ).measurable

/-- Induced multivariate distributional Bellman operator
$\mathcal{S}(\zeta) = \mathcal{L}(R_1 + \gamma G_{J_1}, \dots, R_d + \gamma G_{J_d})$ on
`ProbabilityMeasure (Fin d → ℝ)`. -/
noncomputable def multivariateBellmanOp (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (ζ : ProbabilityMeasure (Fin d → ℝ)) : ProbabilityMeasure (Fin d → ℝ) :=
  (ζ.prod jointLaw).map (fun p ↦ multivariateBellmanStep γ p.1 p.2)

/-- Definitional unfolding of `multivariateBellmanOp`. -/
lemma multivariateBellmanOp_def (γ : ℝ) (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (ζ : ProbabilityMeasure (Fin d → ℝ)) :
    multivariateBellmanOp γ jointLaw ζ =
      (ζ.prod jointLaw).map (fun p ↦ multivariateBellmanStep γ p.1 p.2) := by rfl

/-- Underlying measure of `multivariateBellmanOp γ jointLaw ζ`. -/
@[simp]
lemma toMeasure_multivariateBellmanOp (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (ζ : ProbabilityMeasure (Fin d → ℝ)) :
    (multivariateBellmanOp γ jointLaw ζ : Measure (Fin d → ℝ)) =
      ((ζ : Measure (Fin d → ℝ)).prod (jointLaw : Measure (Fin d → ℝ × Fin d))).map
        (fun p ↦ multivariateBellmanStep γ p.1 p.2) := by
  rw [multivariateBellmanOp_def, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]

/-- Continuity of `multivariateBellmanOp γ jointLaw` in the topology of weak convergence. -/
theorem continuous_multivariateBellmanOp (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    Continuous (multivariateBellmanOp γ jointLaw) := by
  rw [show multivariateBellmanOp γ jointLaw = fun ζ ↦
      (ζ.prod jointLaw).map (fun p ↦ multivariateBellmanStep γ p.1 p.2) from
    funext fun ζ ↦ multivariateBellmanOp_def γ jointLaw ζ]
  exact (ProbabilityMeasure.continuous_map (continuous_multivariateBellmanStep γ)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const))

/-- Independence invariance of `multivariateBellmanOp`: for independent `G ~ ζ` and
`RJ ~ jointLaw`, the law of `multivariateBellmanStep γ (G ω) (RJ ω)` equals
`multivariateBellmanOp γ jointLaw ζ`. -/
theorem multivariateBellmanOp_apply_eq_law_of_indep (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (ζ : ProbabilityMeasure (Fin d → ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → Fin d → ℝ} {RJ : Ω → Fin d → ℝ × Fin d}
    (hG : HasLaw G (ζ : Measure (Fin d → ℝ)) P)
    (hRJ : HasLaw RJ (jointLaw : Measure (Fin d → ℝ × Fin d)) P) (hind : IndepFun G RJ P) :
    P.map (fun ω ↦ multivariateBellmanStep γ (G ω) (RJ ω)) =
      (multivariateBellmanOp γ jointLaw ζ : Measure (Fin d → ℝ)) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hprod : P.map (fun ω ↦ (G ω, RJ ω)) =
      (ζ : Measure (Fin d → ℝ)).prod (jointLaw : Measure (Fin d → ℝ × Fin d)) := by
    rw [hind.map_prod_eq_prod_map_map hG.aemeasurable hRJ.aemeasurable, hG.map_eq, hRJ.map_eq]
  rw [toMeasure_multivariateBellmanOp, ← hprod,
    AEMeasurable.map_map_of_aemeasurable (measurable_multivariateBellmanStep γ).aemeasurable
      (hG.aemeasurable.prodMk hRJ.aemeasurable)]
  rfl

/-- `HasLaw` form of `multivariateBellmanOp_apply_eq_law_of_indep`. -/
lemma hasLaw_multivariateBellmanOp_of_indep (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (ζ : ProbabilityMeasure (Fin d → ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → Fin d → ℝ} {RJ : Ω → Fin d → ℝ × Fin d}
    (hG : HasLaw G (ζ : Measure (Fin d → ℝ)) P)
    (hRJ : HasLaw RJ (jointLaw : Measure (Fin d → ℝ × Fin d)) P) (hind : IndepFun G RJ P) :
    HasLaw (fun ω ↦ multivariateBellmanStep γ (G ω) (RJ ω))
      (multivariateBellmanOp γ jointLaw ζ : Measure (Fin d → ℝ)) P :=
  ⟨(measurable_multivariateBellmanStep γ).comp_aemeasurable
      (hG.aemeasurable.prodMk hRJ.aemeasurable),
    multivariateBellmanOp_apply_eq_law_of_indep γ jointLaw ζ hG hRJ hind⟩

/-- Marginal connection (`\eqref{eq:connection}`): the `i`-th marginal of
`multivariateBellmanOp γ jointLaw ζ` agrees with `bellmanOp γ (couplingMarginals jointLaw)`
applied to the coordinate marginals of `ζ`. -/
theorem map_eval_multivariateBellmanOp (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (ζ : ProbabilityMeasure (Fin d → ℝ)) (i : Fin d) :
    (multivariateBellmanOp γ jointLaw ζ).map (Function.eval i) =
      bellmanOp γ (couplingMarginals jointLaw) (fun k ↦ ζ.map (Function.eval k)) i := by
  apply ProbabilityMeasure.toMeasure_injective
  let P : Measure ((Fin d → ℝ) × (Fin d → ℝ × Fin d)) :=
    (ζ : Measure (Fin d → ℝ)).prod (jointLaw : Measure (Fin d → ℝ × Fin d))
  let G : Fin d → ((Fin d → ℝ) × (Fin d → ℝ × Fin d)) → ℝ := fun k p ↦ p.1 k
  let RJᵢ : ((Fin d → ℝ) × (Fin d → ℝ × Fin d)) → ℝ × Fin d := fun p ↦ p.2 i
  have hG :
      ∀ k, HasLaw (G k) ((ζ.map (Function.eval k) : ProbabilityMeasure ℝ) : Measure ℝ) P :=
    fun k ↦ ⟨((measurable_pi_apply k).comp measurable_fst).aemeasurable, by
      rw [ProbabilityMeasure.toMeasure_map, show G k = Function.eval k ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]⟩
  have hRJᵢ : HasLaw RJᵢ (couplingMarginals jointLaw i : Measure (ℝ × Fin d)) P :=
    ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, by
      rw [couplingMarginals_apply, ProbabilityMeasure.toMeasure_map,
        show RJᵢ = Function.eval i ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]⟩
  have hind : IndepFun RJᵢ (fun p k ↦ G k p) P :=
    (indepFun_prod measurable_id measurable_id).symm.comp (measurable_pi_apply i) measurable_id
  have hbell := bellmanOp_apply_eq_law_of_indep γ (couplingMarginals jointLaw)
    (fun k ↦ ζ.map (Function.eval k)) i P G RJᵢ hG hRJᵢ hind
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_multivariateBellmanOp,
    Measure.map_map (measurable_pi_apply i) (measurable_multivariateBellmanStep γ)]
  simpa [P, G, RJᵢ, Function.comp_def] using hbell

/-- Fixed point projection (`\eqref{eq:fixed}`): any fixed point of
`multivariateBellmanOp γ jointLaw` projects to a fixed point of
`bellmanOp γ (couplingMarginals jointLaw)`. -/
theorem fixedPoint_couplingMarginals_of_multivariateBellmanOp (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ) :
    bellmanOp γ (couplingMarginals jointLaw) (fun i ↦ ζ.map (Function.eval i)) =
      fun i ↦ ζ.map (Function.eval i) := by
  funext i; rw [← map_eval_multivariateBellmanOp, hfix]

/-- Random transition matrix $\mathbf{J}$ with entries $\gamma \cdot \mathbf{1}_{\{J_i = j\}}$. -/
def couplingMatrix (γ : ℝ) (rj : Fin d → ℝ × Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  bellmanMatrix γ (fun i ↦ (rj i).2)

/-- Definitional unfolding of `couplingMatrix`. -/
lemma couplingMatrix_def (γ : ℝ) (rj : Fin d → ℝ × Fin d) :
    couplingMatrix γ rj = bellmanMatrix γ (fun i ↦ (rj i).2) := by rfl

/-- Entrywise evaluation of `couplingMatrix`. -/
@[simp, grind =]
lemma couplingMatrix_apply (γ : ℝ) (rj : Fin d → ℝ × Fin d) (i j : Fin d) :
    couplingMatrix γ rj i j = if (rj i).2 = j then γ else 0 := by
  rw [couplingMatrix_def, bellmanMatrix_apply]

/-- Measurability of `couplingMatrix γ`. -/
@[fun_prop]
lemma measurable_couplingMatrix (γ : ℝ) : Measurable (couplingMatrix (d := d) γ) := by
  rw [show couplingMatrix (d := d) γ = fun rj ↦ bellmanMatrix γ (fun i ↦ (rj i).2) from
    funext fun rj ↦ couplingMatrix_def γ rj]
  exact (measurable_bellmanMatrix γ).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))

/-- Reward vector $\mathbf{R} = (R_1, \dots, R_d)^T$ extracted from `rj`. -/
def couplingReward (rj : Fin d → ℝ × Fin d) : Fin d → ℝ := fun i ↦ (rj i).1

/-- Definitional unfolding of `couplingReward`. -/
lemma couplingReward_def (rj : Fin d → ℝ × Fin d) :
    couplingReward rj = fun i ↦ (rj i).1 := by rfl

/-- Coordinate evaluation of `couplingReward`. -/
@[simp, grind =]
lemma couplingReward_apply (rj : Fin d → ℝ × Fin d) (i : Fin d) :
    couplingReward rj i = (rj i).1 := by rfl

/-- Measurability of `couplingReward`. -/
@[fun_prop]
lemma measurable_couplingReward : Measurable (couplingReward (d := d)) := by
  rw [show couplingReward (d := d) = fun rj i ↦ (rj i).1 from
    funext fun rj ↦ couplingReward_def rj]
  exact measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)

/-- Matrix-vector identity $\mathbf{J} \mathbf{g} + \mathbf{R} =
(R_i + \gamma g_{J_i})_{i \in \mathrm{Fin}\,d}$. -/
theorem couplingMatrix_mulVec_add_couplingReward (γ : ℝ) (g : Fin d → ℝ)
    (rj : Fin d → ℝ × Fin d) :
    couplingMatrix γ rj *ᵥ g + couplingReward rj = multivariateBellmanStep γ g rj := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, couplingMatrix_apply, couplingReward_apply,
    multivariateBellmanStep_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring

/-- Fixed-point equivalence on a fixed space `(Ω, P)` carrying independent `G ~ ζ` and
`RJ ~ jointLaw`. -/
theorem fixedPoint_multivariateBellmanOp_iff_identDistrib_of_indep (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (ζ : ProbabilityMeasure (Fin d → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → Fin d → ℝ) (RJ : Ω → Fin d → ℝ × Fin d)
    (hG : HasLaw G (ζ : Measure (Fin d → ℝ)) P)
    (hRJ : HasLaw RJ (jointLaw : Measure (Fin d → ℝ × Fin d)) P) (hind : IndepFun G RJ P) :
    multivariateBellmanOp γ jointLaw ζ = ζ ↔
      IdentDistrib G (fun ω ↦ couplingMatrix γ (RJ ω) *ᵥ G ω + couplingReward (RJ ω)) P P := by
  have hstep : (fun ω ↦ couplingMatrix γ (RJ ω) *ᵥ G ω + couplingReward (RJ ω)) =
      fun ω ↦ multivariateBellmanStep γ (G ω) (RJ ω) :=
    funext fun ω ↦ couplingMatrix_mulVec_add_couplingReward γ (G ω) (RJ ω)
  have hlaw := hasLaw_multivariateBellmanOp_of_indep γ jointLaw ζ hG hRJ hind
  rw [hstep]
  exact ⟨fun hfix ↦ hG.identDistrib (hfix ▸ hlaw), fun hid ↦
    ProbabilityMeasure.toMeasure_injective (by rw [← hG.map_eq, hid.map_eq, hlaw.map_eq])⟩

/-- Multivariate distributional fixed-point characterization (`\eqref{eq:multivariate}`):
`multivariateBellmanOp γ jointLaw ζ = ζ` iff there exists `(Ω, P)` with independent `G ~ ζ`
and `RJ ~ jointLaw` satisfying $\mathbf{G} \stackrel{d}{=} \mathbf{J}\mathbf{G} + \mathbf{R}$. -/
theorem fixedPoint_multivariateBellmanOp_iff_distributional (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (ζ : ProbabilityMeasure (Fin d → ℝ)) :
    multivariateBellmanOp γ jointLaw ζ = ζ ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (G : Ω → Fin d → ℝ) (RJ : Ω → Fin d → ℝ × Fin d),
        HasLaw G (ζ : Measure (Fin d → ℝ)) P ∧
        HasLaw RJ (jointLaw : Measure (Fin d → ℝ × Fin d)) P ∧ IndepFun G RJ P ∧
        IdentDistrib G
          (fun ω ↦ couplingMatrix γ (RJ ω) *ᵥ G ω + couplingReward (RJ ω)) P P := by
  constructor
  · intro hfix
    let Ω : Type := (Fin d → ℝ) × (Fin d → ℝ × Fin d)
    let P : Measure Ω := (ζ : Measure (Fin d → ℝ)).prod (jointLaw : Measure (Fin d → ℝ × Fin d))
    have hG : HasLaw Prod.fst (ζ : Measure (Fin d → ℝ)) P :=
      ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
    have hRJ : HasLaw Prod.snd (jointLaw : Measure (Fin d → ℝ × Fin d)) P :=
      ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
    have hind : IndepFun (Prod.fst : Ω → Fin d → ℝ) Prod.snd P :=
      indepFun_prod measurable_id measurable_id
    exact ⟨Ω, inferInstance, P, inferInstance, Prod.fst, Prod.snd, hG, hRJ, hind,
      (fixedPoint_multivariateBellmanOp_iff_identDistrib_of_indep γ jointLaw ζ P
        Prod.fst Prod.snd hG hRJ hind).mp hfix⟩
  · rintro ⟨Ω, _, P, _, G, RJ, hG, hRJ, hind, hid⟩
    exact (fixedPoint_multivariateBellmanOp_iff_identDistrib_of_indep γ jointLaw ζ P
      G RJ hG hRJ hind).mpr hid

end MultivariateOperator

/-! ### 2. Canonical i.i.d. Coupling Process and `n`-Fold Iteration Formula -/

section CouplingProcess

variable {d : ℕ}

/-- Canonical sample space supporting an i.i.d. sequence `((R^{(t)}, J^{(t)}))_{t ∈ ℕ}`. -/
abbrev CouplingProcessSpace (d : ℕ) : Type := ℕ → Fin d → ℝ × Fin d

/-- Infinite product probability measure on `CouplingProcessSpace d` with marginal `jointLaw`. -/
noncomputable def couplingProcessMeasure (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    Measure (CouplingProcessSpace d) :=
  Measure.infinitePi fun _ ↦ (jointLaw : Measure (Fin d → ℝ × Fin d))

/-- Definitional unfolding of `couplingProcessMeasure`. -/
lemma couplingProcessMeasure_def (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    couplingProcessMeasure jointLaw =
      Measure.infinitePi fun _ ↦ (jointLaw : Measure (Fin d → ℝ × Fin d)) := by rfl

instance isProbabilityMeasure_couplingProcessMeasure
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    IsProbabilityMeasure (couplingProcessMeasure jointLaw) := by
  rw [couplingProcessMeasure_def]; infer_instance

/-- Time-`t` reward vector and transition map pair `((R^{(t)}_i)_i, (J^{(t)}_i)_i)`. -/
def couplingRJ (t : ℕ) (ω : CouplingProcessSpace d) : (Fin d → ℝ) × (Fin d → Fin d) :=
  (fun i ↦ (ω t i).1, fun i ↦ (ω t i).2)

/-- Definitional unfolding of `couplingRJ`. -/
lemma couplingRJ_def (t : ℕ) (ω : CouplingProcessSpace d) :
    couplingRJ t ω = (fun i ↦ (ω t i).1, fun i ↦ (ω t i).2) := by rfl

/-- Evaluation of `couplingRJ` at time `t` and outcome `ω`. -/
@[simp, grind =]
lemma couplingRJ_apply (t : ℕ) (ω : CouplingProcessSpace d) :
    couplingRJ t ω = (fun i ↦ (ω t i).1, fun i ↦ (ω t i).2) := by rfl

private lemma measurable_splitCoupling :
    Measurable (fun rj : Fin d → ℝ × Fin d ↦ (fun i ↦ (rj i).1, fun i ↦ (rj i).2)) :=
  (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))

private lemma couplingRJ_eq_comp (t : ℕ) :
    couplingRJ (d := d) t =
      (fun rj : Fin d → ℝ × Fin d ↦ (fun i ↦ (rj i).1, fun i ↦ (rj i).2)) ∘
        fun ω : CouplingProcessSpace d ↦ ω t :=
  funext fun ω ↦ couplingRJ_def t ω

/-- Measurability of `couplingRJ t`. -/
@[fun_prop]
lemma measurable_couplingRJ (t : ℕ) : Measurable (couplingRJ (d := d) t) := by
  rw [couplingRJ_eq_comp]; exact measurable_splitCoupling.comp (measurable_pi_apply t)

/-- Coordinate evaluation `ω ↦ ω t` under `couplingProcessMeasure jointLaw` has law `jointLaw`. -/
lemma hasLaw_couplingCoord (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (t : ℕ) :
    HasLaw (fun ω : CouplingProcessSpace d ↦ ω t)
      (jointLaw : Measure (Fin d → ℝ × Fin d)) (couplingProcessMeasure jointLaw) :=
  ⟨(measurable_pi_apply t).aemeasurable, by
    rw [couplingProcessMeasure_def, Measure.infinitePi_map_eval]⟩

/-- The coordinates `(ω t)_{t ∈ ℕ}` are mutually independent under
`couplingProcessMeasure jointLaw`. -/
lemma iIndepFun_couplingCoord (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    iIndepFun (fun (t : ℕ) (ω : CouplingProcessSpace d) ↦ ω t)
      (couplingProcessMeasure jointLaw) := by
  rw [couplingProcessMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ (jointLaw : Measure (Fin d → ℝ × Fin d)))
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-- Mutual independence of `(couplingRJ t)_{t ∈ ℕ}` under `couplingProcessMeasure jointLaw`. -/
lemma iIndepFun_couplingRJ (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    iIndepFun (couplingRJ (d := d)) (couplingProcessMeasure jointLaw) := by
  rw [show couplingRJ (d := d) = fun t ↦ couplingRJ t from rfl]
  simp_rw [couplingRJ_eq_comp]
  exact (iIndepFun_couplingCoord jointLaw).comp (fun _ ↦ _) (fun _ ↦ measurable_splitCoupling)

/-- Identical distribution of `couplingRJ t` and `couplingRJ 0`. -/
lemma identDistrib_couplingRJ (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (t : ℕ) :
    IdentDistrib (couplingRJ (d := d) t) (couplingRJ 0)
      (couplingProcessMeasure jointLaw) (couplingProcessMeasure jointLaw) := by
  refine ⟨(measurable_couplingRJ t).aemeasurable, (measurable_couplingRJ 0).aemeasurable, ?_⟩
  rw [couplingRJ_eq_comp t, couplingRJ_eq_comp 0,
    ← Measure.map_map measurable_splitCoupling (measurable_pi_apply t),
    ← Measure.map_map measurable_splitCoupling (measurable_pi_apply 0),
    (hasLaw_couplingCoord jointLaw t).map_eq, (hasLaw_couplingCoord jointLaw 0).map_eq]

/-- Law of the reward vector `(couplingRJ t ·).1` under `couplingProcessMeasure jointLaw`. -/
lemma hasLaw_couplingRJ_fst (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (t : ℕ) :
    HasLaw (fun ω : CouplingProcessSpace d ↦ (couplingRJ t ω).1)
      ((jointLaw : Measure (Fin d → ℝ × Fin d)).map (fun rj i ↦ (rj i).1))
      (couplingProcessMeasure jointLaw) := by
  refine ⟨(measurable_fst.comp (measurable_couplingRJ t)).aemeasurable, ?_⟩
  have hfst : Measurable (fun rj : Fin d → ℝ × Fin d ↦ fun i ↦ (rj i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have heq : (fun ω : CouplingProcessSpace d ↦ (couplingRJ t ω).1) =
      (fun rj i ↦ (rj i).1) ∘ fun ω ↦ ω t := by ext ω; simp [couplingRJ_apply]
  rw [heq, ← Measure.map_map hfst (measurable_pi_apply t),
    (hasLaw_couplingCoord jointLaw t).map_eq]

/-- Finite partial sum $\sum_{t=0}^{n-1} (\prod_{s=0}^{t-1} \mathbf{J}^{(s)}) \mathbf{R}^{(t)}$
associated with `bellmanTerm`. -/
def bellmanPartialSeries {Ω : Type*} {d : ℕ} (γ : ℝ)
    (RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)) (n : ℕ) (ω : Ω) : Fin d → ℝ :=
  ∑ t ∈ Finset.range n, bellmanTerm γ RJ t ω

/-- Definitional unfolding of `bellmanPartialSeries`. -/
lemma bellmanPartialSeries_def {Ω : Type*} {d : ℕ} (γ : ℝ)
    (RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)) (n : ℕ) (ω : Ω) :
    bellmanPartialSeries γ RJ n ω = ∑ t ∈ Finset.range n, bellmanTerm γ RJ t ω := by rfl

/-- Base case `n = 0` of `bellmanPartialSeries`. -/
@[simp, grind =]
lemma bellmanPartialSeries_zero {Ω : Type*} {d : ℕ} (γ : ℝ)
    (RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)) (ω : Ω) :
    bellmanPartialSeries γ RJ 0 ω = 0 := by
  simp [bellmanPartialSeries_def]

/-- Inductive step `n + 1` of `bellmanPartialSeries`. -/
@[simp, grind =]
lemma bellmanPartialSeries_succ {Ω : Type*} {d : ℕ} (γ : ℝ)
    (RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)) (n : ℕ) (ω : Ω) :
    bellmanPartialSeries γ RJ (n + 1) ω =
      bellmanPartialSeries γ RJ n ω + bellmanTerm γ RJ n ω := by
  simp [bellmanPartialSeries_def, Finset.sum_range_succ]

/-- Almost-everywhere measurability of `bellmanPartialSeries γ RJ n`. -/
lemma aemeasurable_bellmanPartialSeries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hMeas : ∀ s, AEMeasurable (RJ s) P) (n : ℕ) :
    AEMeasurable (bellmanPartialSeries γ RJ n) P := by
  rw [show bellmanPartialSeries γ RJ n =
      fun ω ↦ ∑ t ∈ Finset.range n, bellmanTerm γ RJ t ω from
    funext fun ω ↦ bellmanPartialSeries_def γ RJ n ω]
  exact Finset.aemeasurable_fun_sum (Finset.range n) fun t _ ↦
    aemeasurable_bellmanTerm P γ hMeas t

private lemma measurable_bellmanMatrixProd_couplingRJ (γ : ℝ) (k : ℕ) :
    Measurable (fun ω : CouplingProcessSpace d ↦
      bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) k) := by
  induction k with
  | zero => simp only [bellmanMatrixProd_zero]; exact measurable_const
  | succ k ih =>
    simp only [bellmanMatrixProd_succ]
    exact measurable_matrix_mul ih
      ((measurable_bellmanMatrix γ).comp (measurable_snd.comp (measurable_couplingRJ k)))

/-- Measurability of `bellmanPartialSeries γ couplingRJ n` on `CouplingProcessSpace d`. -/
@[fun_prop]
lemma measurable_bellmanPartialSeries (γ : ℝ) (n : ℕ) :
    Measurable (bellmanPartialSeries (d := d) γ couplingRJ n) := by
  rw [show bellmanPartialSeries (d := d) γ couplingRJ n =
      fun ω ↦ ∑ t ∈ Finset.range n, bellmanTerm γ couplingRJ t ω from
    funext fun ω ↦ bellmanPartialSeries_def γ couplingRJ n ω]
  exact Finset.measurable_sum (Finset.range n) fun t _ ↦
    measurable_mulVec (measurable_bellmanMatrixProd_couplingRJ γ t)
      (measurable_fst.comp (measurable_couplingRJ t))

private lemma measurable_update_coord (n : ℕ) :
    Measurable (fun p : (Fin d → ℝ × Fin d) × CouplingProcessSpace d ↦
      Function.update p.2 n p.1) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  have hpi : Measurable (fun ω : CouplingProcessSpace d ↦ ω t) := measurable_pi_apply t
  by_cases ht : t = n
  · subst ht; simpa only [Function.update_self] using measurable_fst
  · simp only [Function.update_of_ne ht]; exact hpi.comp measurable_snd

private lemma map_update_couplingProcessMeasure
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (n : ℕ) :
    ((jointLaw : Measure (Fin d → ℝ × Fin d)).prod (couplingProcessMeasure jointLaw)).map
      (fun p ↦ Function.update p.2 n p.1) = couplingProcessMeasure jointLaw := by
  let P := couplingProcessMeasure jointLaw
  let μ' : Measure ((Fin d → ℝ × Fin d) × CouplingProcessSpace d) :=
    (jointLaw : Measure (Fin d → ℝ × Fin d)).prod P
  let X : ℕ → ((Fin d → ℝ × Fin d) × CouplingProcessSpace d) → (Fin d → ℝ × Fin d) :=
    fun t p ↦ Function.update p.2 n p.1 t
  have hX_m : ∀ t : ℕ, Measurable (X t) := fun t ↦
    (measurable_pi_apply t).comp (measurable_update_coord n)
  have hX_law : ∀ t : ℕ, HasLaw (X t) (jointLaw : Measure (Fin d → ℝ × Fin d)) μ' := fun t ↦ by
    refine ⟨(hX_m t).aemeasurable, ?_⟩
    by_cases ht : t = n
    · subst ht; simp [X, μ', Measure.map_fst_prod]
    · have hfn : X t = (fun ω : CouplingProcessSpace d ↦ ω t) ∘ Prod.snd := by
        funext p; simp [X, Function.update_of_ne ht]
      rw [hfn, ← Measure.map_map (measurable_pi_apply t) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, (hasLaw_couplingCoord jointLaw t).map_eq]
  have hX_ind : iIndepFun X μ' := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hP_ind :=
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_couplingCoord jointLaw)
    let A₀ : Set (Fin d → ℝ × Fin d) := if n ∈ S then sets n else Set.univ
    let S' : Finset ℕ := S.erase n
    have hsub : (⋂ t ∈ S, X t ⁻¹' sets t) =
        A₀ ×ˢ (⋂ t ∈ S', (fun ω : CouplingProcessSpace d ↦ ω t) ⁻¹' sets t) := by
      ext ⟨rj, ω⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, X, A₀, S', Finset.mem_erase]
      refine ⟨fun h ↦ ⟨by split_ifs with hn <;> [simpa using h n hn; trivial],
        fun t ⟨htn, htS⟩ ↦ by simpa [Function.update_of_ne htn] using h t htS⟩,
        fun ⟨h1, h2⟩ t htS ↦ ?_⟩
      by_cases htn : t = n
      · subst htn; simpa [htS] using h1
      · simpa [Function.update_of_ne htn] using h2 t ⟨htn, htS⟩
    have hterm : ∀ t ∈ S, P ((fun ω : CouplingProcessSpace d ↦ ω t) ⁻¹' sets t) =
        μ' (X t ⁻¹' sets t) := fun t ht ↦ by
      rw [← Measure.map_apply (measurable_pi_apply t) (hsets t ht),
        (hasLaw_couplingCoord jointLaw t).map_eq, ← (hX_law t).map_eq,
        Measure.map_apply (hX_m t) (hsets t ht)]
    rw [hsub, Measure.prod_prod, hP_ind S' (fun t ht ↦ hsets t (Finset.erase_subset n S ht))]
    by_cases hn : n ∈ S
    · simp only [A₀, hn, ↓reduceIte, S']
      rw [← Finset.mul_prod_erase S _ hn]
      congr 1
      · rw [← Measure.map_apply (hX_m n) (hsets n hn), (hX_law n).map_eq]
      · exact Finset.prod_congr rfl fun t ht ↦ hterm t (Finset.mem_erase.mp ht).2
    · simp only [A₀, hn, ↓reduceIte, measure_univ, one_mul, S', Finset.erase_eq_of_notMem hn]
      exact Finset.prod_congr rfl fun t ht ↦ hterm t ht
  rw [couplingProcessMeasure_def]
  exact (hX_ind.hasLaw_infinitePi hX_law
    (aemeasurable_pi_iff.2 fun t ↦ (hX_m t).aemeasurable)).map_eq

private lemma bellmanMatrixProd_update_eq (γ : ℝ) (ω : CouplingProcessSpace d)
    (n : ℕ) (rj : Fin d → ℝ × Fin d) :
    ∀ k ≤ n,
      bellmanMatrixProd γ (fun s ↦ (couplingRJ s (Function.update ω n rj)).2) k =
        bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) k := fun k hk ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := hk
    rw [bellmanMatrixProd_succ, bellmanMatrixProd_succ, ih hkn.le,
      couplingRJ_apply, couplingRJ_apply, Function.update_of_ne hkn.ne]

private lemma bellmanPartialSeries_update_eq (γ : ℝ) (ω : CouplingProcessSpace d)
    (n : ℕ) (rj : Fin d → ℝ × Fin d) :
    bellmanPartialSeries γ couplingRJ n (Function.update ω n rj) =
      bellmanPartialSeries γ couplingRJ n ω := by
  simp only [bellmanPartialSeries_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htn : t < n := Finset.mem_range.mp ht
  change bellmanMatrixProd γ (fun s ↦ (couplingRJ s (Function.update ω n rj)).2) t *ᵥ
      (couplingRJ t (Function.update ω n rj)).1 =
    bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ (couplingRJ t ω).1
  rw [bellmanMatrixProd_update_eq γ ω n rj t htn.le, couplingRJ_apply, couplingRJ_apply,
    Function.update_of_ne htn.ne]

/-- Explicit $n$-fold iteration formula for `(multivariateBellmanOp γ jointLaw)^[n] ζ`
(lines 562–565) on the canonical i.i.d. coupling process. -/
theorem iterate_multivariateBellmanOp_eq_law (γ : ℝ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (ζ : ProbabilityMeasure (Fin d → ℝ)) (n : ℕ) :
    ((multivariateBellmanOp γ jointLaw)^[n] ζ : Measure (Fin d → ℝ)) =
      ((ζ : Measure (Fin d → ℝ)).prod (couplingProcessMeasure jointLaw)).map
        (fun z ↦ bellmanPartialSeries γ couplingRJ n z.2 +
          bellmanMatrixProd γ (fun s ↦ (couplingRJ s z.2).2) n *ᵥ z.1) := by
  let P := couplingProcessMeasure jointLaw
  induction n generalizing ζ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, bellmanPartialSeries_zero, bellmanMatrixProd_zero,
      zero_add, one_mulVec, show (fun z : (Fin d → ℝ) × CouplingProcessSpace d ↦ z.1) =
        Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (multivariateBellmanOp γ jointLaw ζ),
      toMeasure_multivariateBellmanOp]
    let step : (Fin d → ℝ) × (Fin d → ℝ × Fin d) → Fin d → ℝ :=
      fun p ↦ multivariateBellmanStep γ p.1 p.2
    let Φ : ℕ → (Fin d → ℝ) × CouplingProcessSpace d → Fin d → ℝ := fun k z ↦
      bellmanPartialSeries γ couplingRJ k z.2 +
        bellmanMatrixProd γ (fun s ↦ (couplingRJ s z.2).2) k *ᵥ z.1
    have hΦ_m : ∀ k, Measurable (Φ k) := fun k ↦
      ((measurable_bellmanPartialSeries γ k).comp measurable_snd).add
        (measurable_mulVec ((measurable_bellmanMatrixProd_couplingRJ γ k).comp measurable_snd)
          measurable_fst)
    have hprod_map :
        (((ζ : Measure (Fin d → ℝ)).prod (jointLaw : Measure (Fin d → ℝ × Fin d))).map
            (fun p ↦ multivariateBellmanStep γ p.1 p.2)).prod P =
        (((ζ : Measure (Fin d → ℝ)).prod (jointLaw : Measure (Fin d → ℝ × Fin d))).prod P).map
          (Prod.map (fun p ↦ multivariateBellmanStep γ p.1 p.2) id) := by
      refine Measure.ext_prod fun hA hB ↦ ?_
      rw [Measure.prod_prod,
        Measure.map_apply (measurable_multivariateBellmanStep γ) hA,
        Measure.map_apply ((measurable_multivariateBellmanStep γ).prodMap measurable_id)
          (hA.prod hB),
        ← Measure.prod_prod]
      congr 1
    have hcomp : Φ n ∘ Prod.map step id =
        Φ (n + 1) ∘ (fun q : ((Fin d → ℝ) × (Fin d → ℝ × Fin d)) × CouplingProcessSpace d ↦
          (q.1.1, Function.update q.2 n q.1.2)) := by
      ext ⟨⟨g, rj⟩, ω⟩ i
      simp only [Function.comp_apply, Prod.map_apply, id_eq, Φ, step]
      let ω' := Function.update ω n rj
      have hstep_eq : multivariateBellmanStep γ g rj =
          bellmanMatrix γ (couplingRJ n ω').2 *ᵥ g + (couplingRJ n ω').1 := by
        rw [← couplingMatrix_mulVec_add_couplingReward γ g rj]
        simp [ω', couplingMatrix_def, couplingReward_def, couplingRJ_apply]
      rw [hstep_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        ← bellmanPartialSeries_update_eq γ ω n rj,
        ← bellmanMatrixProd_update_eq γ ω n rj n le_rfl,
        bellmanPartialSeries_succ, bellmanMatrixProd_succ]
      change (bellmanPartialSeries γ couplingRJ n ω' +
          ((bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω').2) n *
              bellmanMatrix γ (couplingRJ n ω').2) *ᵥ g +
            bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω').2) n *ᵥ (couplingRJ n ω').1)) i =
        (bellmanPartialSeries γ couplingRJ n ω' +
          bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω').2) n *ᵥ (couplingRJ n ω').1 +
          (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω').2) n *
            bellmanMatrix γ (couplingRJ n ω').2) *ᵥ g) i
      simp only [Pi.add_apply]; ring
    have hupd_m : Measurable
        (fun q : ((Fin d → ℝ) × (Fin d → ℝ × Fin d)) × CouplingProcessSpace d ↦
          (q.1.1, Function.update q.2 n q.1.2)) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_update_coord n).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hpush :
        ((((ζ : Measure (Fin d → ℝ)).prod (jointLaw : Measure (Fin d → ℝ × Fin d))).prod P).map
          (fun q : ((Fin d → ℝ) × (Fin d → ℝ × Fin d)) × CouplingProcessSpace d ↦
            (q.1.1, Function.update q.2 n q.1.2))) =
        (ζ : Measure (Fin d → ℝ)).prod P := by
      have hfactor :
          (fun q : ((Fin d → ℝ) × (Fin d → ℝ × Fin d)) × CouplingProcessSpace d ↦
            (q.1.1, Function.update q.2 n q.1.2)) =
          Prod.map id (fun p : (Fin d → ℝ × Fin d) × CouplingProcessSpace d ↦
            Function.update p.2 n p.1) ∘ MeasurableEquiv.prodAssoc := rfl
      rw [hfactor, ← Measure.map_map (measurable_id.prodMap (measurable_update_coord n))
          MeasurableEquiv.prodAssoc.measurable,
        Measure.prodAssoc_prod]
      conv_rhs =>
        dsimp only [P]
        rw [← Measure.map_id (μ := (ζ : Measure (Fin d → ℝ))),
          ← map_update_couplingProcessMeasure jointLaw n]
      exact (Measure.map_prod_map _ _ measurable_id (measurable_update_coord n)).symm
    rw [hprod_map, Measure.map_map (hΦ_m n)
        ((measurable_multivariateBellmanStep γ).prodMap measurable_id),
      hcomp, ← Measure.map_map (hΦ_m (n + 1)) hupd_m, hpush]

end CouplingProcess

/-! ### 3. Corollary 1: Existence and Uniqueness for `multivariateBellmanOp` -/

section CorollaryMultivariate

variable {d : ℕ}

private lemma measurable_bellmanIndex_step (t : ℕ) (i : Fin d) :
    Measurable (fun ω : CouplingProcessSpace d ↦
      bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i) := by
  induction t with
  | zero => simp only [bellmanIndex_zero]; exact measurable_const
  | succ t ih =>
    simp only [bellmanIndex_succ]; intro s _
    rw [show (fun ω : CouplingProcessSpace d ↦
          (couplingRJ t ω).2 (bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i)) ⁻¹' s =
        ⋃ k : Fin d,
          (fun ω : CouplingProcessSpace d ↦
            bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i) ⁻¹' {k} ∩
          (fun ω : CouplingProcessSpace d ↦ (couplingRJ t ω).2 k) ⁻¹' s from by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩]
    exact MeasurableSet.iUnion fun k ↦ (ih (measurableSet_singleton k)).inter
      (((measurable_pi_apply k).comp (measurable_snd.comp (measurable_couplingRJ t)))
        MeasurableSet.of_discrete)

/-- For each `i : Fin d`, the iterated index chain
`t ↦ bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i` under `couplingProcessMeasure jointLaw` has
law `markovChainLaw` starting at `i` with kernel
`transitionKernel (bellmanTransition (couplingMarginals jointLaw))`. -/
theorem hasLaw_bellmanIndex_chain (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (i : Fin d) :
    HasLaw (fun (ω : CouplingProcessSpace d) t ↦ bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i)
      (markovChainLaw (diracStateMeasure i : Measure (Fin d))
        (transitionKernel (bellmanTransition (couplingMarginals jointLaw))))
      (couplingProcessMeasure jointLaw) := by
  let P := couplingProcessMeasure jointLaw
  let Q := bellmanTransition (couplingMarginals jointLaw)
  let I : ℕ → CouplingProcessSpace d → Fin d :=
    fun t ω ↦ bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i
  have hI_m : ∀ t : ℕ, Measurable (I t) := fun t ↦ measurable_bellmanIndex_step t i
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (diracStateMeasure i : Measure (Fin d)) (transitionKernel Q)
    (fun t ↦ (hI_m t).aemeasurable)).mpr fun n w ↦ ?_
  rw [prefixLaw_def, blockLaw_def,
    Measure.map_apply (measurable_pi_iff.2 fun k ↦ hI_m k.1) (measurableSet_singleton w)]
  change P ((fun ω (k : Fin (n + 1)) ↦ I k.1 ω) ⁻¹' {w}) = _
  by_cases hw0 : w 0 = i
  · have hstep_iff : ∀ ω : CouplingProcessSpace d,
        (fun (k : Fin (n + 1)) ↦ I k.1 ω) = w ↔
          ∀ k : Fin n, (ω k.1 (w k.castSucc)).2 = w k.succ := fun ω ↦ by
      refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
      · have h1 : I k.1 ω = w k.castSucc := congrFun h k.castSucc
        have h2 : I (k.1 + 1) ω = w k.succ := congrFun h k.succ
        rw [show I (k.1 + 1) ω = (ω k.1 (I k.1 ω)).2 by
          simp [I, bellmanIndex_succ, couplingRJ_apply], h1] at h2
        exact h2
      · have hm : ∀ (m : ℕ) (hm : m < n + 1), I m ω = w ⟨m, hm⟩ := fun m hm ↦ by
          induction m with
          | zero => simpa [I, bellmanIndex_zero] using hw0.symm
          | succ m ih =>
            have hmm : m < n := Nat.lt_of_succ_lt_succ hm
            change (ω m (I m ω)).2 = w ⟨m + 1, hm⟩
            rw [ih (Nat.lt_succ_of_lt hmm)]; exact h ⟨m, hmm⟩
        exact funext fun k ↦ hm k.1 k.isLt
    let E : ℕ → Set (Fin d → ℝ × Fin d) := fun t ↦
      if ht : t < n then
        {rj | (rj (w ⟨t, Nat.lt_succ_of_lt ht⟩)).2 = w ⟨t + 1, Nat.succ_lt_succ ht⟩}
      else Set.univ
    have hpre : (fun ω (k : Fin (n + 1)) ↦ I k.1 ω) ⁻¹' {w} = Set.pi (Finset.range n) E := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hstep_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range]
      exact ⟨fun h t ht ↦ by simpa [E, ht] using h ⟨t, ht⟩,
        fun h k ↦ by
          have hk := h k.1 k.isLt
          simp only [E, k.isLt, ↓reduceDIte, Set.mem_ofPred_eq] at hk
          exact hk⟩
    have hE_m : ∀ t ∈ Finset.range n, MeasurableSet (E t) := fun t ht ↦ by
      have ht' : t < n := Finset.mem_range.mp ht
      simp only [E, ht', ↓reduceDIte]
      exact (measurable_snd.comp (measurable_pi_apply (w ⟨t, Nat.lt_succ_of_lt ht'⟩)))
        (measurableSet_singleton _)
    rw [hpre, show P = Measure.infinitePi (fun _ : ℕ ↦ (jointLaw : Measure (Fin d → ℝ × Fin d)))
        from couplingProcessMeasure_def jointLaw,
      Measure.infinitePi_pi _ hE_m, toMeasure_diracStateMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton (w 0)), Set.indicator_of_mem hw0.symm,
      Pi.one_apply, one_mul, ← Fin.prod_univ_eq_prod_range _ n]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [E, t.isLt, ↓reduceDIte]
    have hpre_ev : {rj : Fin d → ℝ × Fin d |
        (rj (w ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩)).2 = w ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩} =
        Function.eval (w t.castSucc) ⁻¹' (Set.univ ×ˢ {w t.succ}) := by
      rw [show (⟨t.1, Nat.lt_succ_of_lt t.isLt⟩ : Fin (n + 1)) = t.castSucc from Fin.ext rfl,
        show (⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩ : Fin (n + 1)) = t.succ from Fin.ext rfl]
      ext rj; simp
    rw [hpre_ev, ← Measure.map_apply (measurable_pi_apply (w t.castSucc))
        (MeasurableSet.univ.prod (measurableSet_singleton _)),
      ← ProbabilityMeasure.toMeasure_map, ← couplingMarginals_apply,
      transitionKernel_bellmanTransition_apply_singleton, transProb_def,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  · have hemp : (fun ω (k : Fin (n + 1)) ↦ I k.1 ω) ⁻¹' {w} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; have h0 : I 0 ω = w 0 := congrFun h 0
      simp only [I, bellmanIndex_zero] at h0; exact hw0 h0.symm
    rw [hemp, measure_empty, toMeasure_diracStateMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton (w 0)),
      Set.indicator_of_notMem (fun h ↦ hw0 (Set.mem_singleton_iff.mp h).symm), zero_mul]

private lemma tsum_measure_ge_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) :
    ∑' m : ℕ, μ {x | ((m + 1 : ℕ) : ℝ) ≤ f x} < ⊤ := by
  let g : α → ℝ := fun x ↦ max (hf_int.aemeasurable.mk f x) 0
  have hg_m : Measurable g := hf_int.aemeasurable.measurable_mk.max measurable_const
  have hS_m : ∀ m : ℕ, MeasurableSet {x : α | ((m + 1 : ℕ) : ℝ) ≤ g x} := fun m ↦
    measurableSet_le measurable_const hg_m
  have htsum_eq : ∑' m : ℕ, μ {x | ((m + 1 : ℕ) : ℝ) ≤ f x} =
      ∫⁻ x, ∑' m : ℕ, {x : α | ((m + 1 : ℕ) : ℝ) ≤ g x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
    rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hS_m m)).aemeasurable]
    refine tsum_congr fun m ↦ ?_
    rw [lintegral_indicator (hS_m m), setLIntegral_const, one_mul]
    refine measure_congr (hf_int.aemeasurable.ae_eq_mk.mono fun x hx ↦ ?_)
    simp only [Set.mem_ofPred_eq, g]
    rw [← hx, max_eq_left (hf_nonneg x)]
  have hpt : ∀ x : α,
      (∑' m : ℕ, {x : α | ((m + 1 : ℕ) : ℝ) ≤ g x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ≤
        ENNReal.ofReal (g x) := fun x ↦ by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let s' := s.filter fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ≤ g x
    have hsum_eq :
        ∑ m ∈ s, {x : α | ((m + 1 : ℕ) : ℝ) ≤ g x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
          (s'.card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ ↦ by
        by_cases hm : ((m + 1 : ℕ) : ℝ) ≤ g x
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm, ↓reduceIte]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm, ↓reduceIte]
    have hsub : s' ⊆ Finset.range ⌊g x⌋₊ := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor (Finset.mem_filter.mp hm).2))
    exact hsum_eq.le.trans ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (by rw [Finset.card_range, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.floor_le (le_max_right _ _))))
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ⊤ := by
    have hcongr : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[μ] fun x ↦ ‖f x‖ₑ :=
      hf_int.aemeasurable.ae_eq_mk.mono fun x hx ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg x)]
        simp [g, ← hx, max_eq_left (hf_nonneg x)]
    rw [lintegral_congr_ae hcongr]; exact hf_int.hasFiniteIntegral
  exact htsum_eq ▸ lt_of_le_of_lt (lintegral_mono hpt) hfin

/-- Almost-sure absolute summability of the multivariate Bellman series under
`couplingProcessMeasure jointLaw` assuming $\mathbb{E}[\log^+ |R_k|] < \infty$ for every
essential state `k`. -/
theorem ae_summable_bellmanSeries_of_essential_logPlus {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (hess : ∀ k : Fin d, IsEssential (bellmanTransition (couplingMarginals jointLaw)) k →
      Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|)
        (couplingMarginals jointLaw k : Measure (ℝ × Fin d))) :
    ∀ᵐ ω ∂couplingProcessMeasure jointLaw,
      Summable (fun t : ℕ ↦ ‖bellmanTerm γ couplingRJ t ω‖) := by
  classical
  by_cases hd : d = 0
  · subst hd; refine Eventually.of_forall fun ω ↦ ?_
    simp_rw [fun t ↦ norm_eq_zero.mpr (Subsingleton.elim (bellmanTerm γ couplingRJ t ω) 0)]
    exact summable_zero
  · have : NeZero d := ⟨hd⟩
    let P := couplingProcessMeasure jointLaw
    let pairLaw := couplingMarginals jointLaw
    let Q := bellmanTransition pairLaw
    let c : ℝ := -Real.log γ / 2
    have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
    have hc_pos : 0 < c := by dsimp [c]; linarith
    let c' : ℝ := -Real.log γ - c
    have hc'_pos : 0 < c' := by dsimp [c', c]; linarith
    have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P,
        Summable (fun t : ℕ ↦
          γ ^ t * |(ω t (bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i)).1|) := fun i ↦ by
      let I : ℕ → CouplingProcessSpace d → Fin d :=
        fun t ω ↦ bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i
      have h_ess_ae : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ t ≥ N, IsEssential Q (I t ω) := by
        let S : Set (ℕ → Fin d) :=
          {w | ∃ N : ℕ, ∀ t ≥ N, IsAccessible (diracStateMeasure i) Q (w t) ∧ IsEssential Q (w t)}
        have hS_m : MeasurableSet S := by
          rw [show S = ⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : t ≥ N), (fun w : ℕ → Fin d ↦ w t) ⁻¹'
              {k | IsAccessible (diracStateMeasure i) Q k ∧ IsEssential Q k} from by
            ext w; simp [S]]
          exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun t ↦
            MeasurableSet.iInter fun _ ↦ (measurable_pi_apply t) MeasurableSet.of_discrete
        have hI_chain : Measurable (fun (ω : CouplingProcessSpace d) t ↦ I t ω) :=
          measurable_pi_iff.2 fun t ↦ measurable_bellmanIndex_step t i
        have h_acc_ae : ∀ᵐ ω ∂P, (fun t ↦ I t ω) ∈ S := by
          rw [ae_iff, show {ω : CouplingProcessSpace d | ¬ (fun t ↦ I t ω) ∈ S} =
              (fun ω t ↦ I t ω) ⁻¹' Sᶜ from rfl,
            ← Measure.map_apply hI_chain hS_m.compl,
            (hasLaw_bellmanIndex_chain jointLaw i).map_eq]
          exact ae_iff.mp (ae_eventually_isAccessible_and_isEssential (diracStateMeasure i) Q)
        exact h_acc_ae.mono fun ω ⟨N, hN⟩ ↦ ⟨N, fun t ht ↦ (hN t ht).2⟩
      let A : ℕ → Set (CouplingProcessSpace d) := fun t ↦
        {ω | IsEssential Q (I t ω) ∧ Real.exp (-c * t) ≤ γ ^ t * |(ω t (I t ω)).1|}
      have hsum_k : ∀ k : Fin d, IsEssential Q k →
          ∑' m : ℕ, P {ω | c' * ((m + 1 : ℕ) : ℝ) ≤ logPlus |(ω (m + 1) k).1|} < ⊤ :=
        fun k hk ↦ by
          have heq_m : ∀ m : ℕ,
              P {ω | c' * ((m + 1 : ℕ) : ℝ) ≤ logPlus |(ω (m + 1) k).1|} =
                (pairLaw k : Measure (ℝ × Fin d)) {p | ((m + 1 : ℕ) : ℝ) ≤ logPlus |p.1| / c'} :=
            fun m ↦ by
              have hpre : {ω : CouplingProcessSpace d |
                  c' * ((m + 1 : ℕ) : ℝ) ≤ logPlus |(ω (m + 1) k).1|} =
                  ((fun rj : Fin d → ℝ × Fin d ↦ rj k) ∘ fun ω ↦ ω (m + 1)) ⁻¹'
                    {p : ℝ × Fin d | ((m + 1 : ℕ) : ℝ) ≤ logPlus |p.1| / c'} := by
                ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
                  le_div_iff₀' hc'_pos]
              have hms : MeasurableSet {p : ℝ × Fin d | ((m + 1 : ℕ) : ℝ) ≤ logPlus |p.1| / c'} :=
                measurableSet_le measurable_const
                  (((measurable_logPlus.comp continuous_abs.measurable).comp
                    measurable_fst).div_const c')
              rw [hpre, ← Measure.map_apply
                  ((measurable_pi_apply k).comp (measurable_pi_apply (m + 1))) hms,
                ← Measure.map_map (measurable_pi_apply k) (measurable_pi_apply (m + 1)),
                (hasLaw_couplingCoord jointLaw (m + 1)).map_eq,
                ← ProbabilityMeasure.toMeasure_map, ← couplingMarginals_apply]
          simp_rw [heq_m]
          exact tsum_measure_ge_lt_top (fun p ↦ div_nonneg (logPlus_nonneg _) hc'_pos.le)
            ((hess k hk).div_const c')
      have hsub_m : ∀ m : ℕ,
          P (A (m + 1)) ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ IsEssential Q k),
            P {ω | c' * ((m + 1 : ℕ) : ℝ) ≤ logPlus |(ω (m + 1) k).1|} := fun m ↦ by
        have hAB : A (m + 1) ⊆ ⋃ k ∈ Finset.univ.filter (fun k : Fin d ↦ IsEssential Q k),
            {ω | c' * ((m + 1 : ℕ) : ℝ) ≤ logPlus |(ω (m + 1) k).1|} := fun ω ⟨hEss, hge⟩ ↦ by
          refine Set.mem_iUnion₂.mpr
            ⟨I (m + 1) ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEss⟩, ?_⟩
          have hexp_eq : Real.exp (-c * ((m + 1 : ℕ) : ℝ)) / γ ^ (m + 1) =
              Real.exp (c' * ((m + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast γ (m + 1), Real.rpow_def_of_pos hγ0, ← Real.exp_sub]
            congr 1; dsimp [c']; ring
          have hpow_le : Real.exp (c' * ((m + 1 : ℕ) : ℝ)) ≤ |(ω (m + 1) (I (m + 1) ω)).1| := by
            rw [← hexp_eq, div_le_iff₀' (pow_pos hγ0 (m + 1))]; exact hge
          have hgt1 : 1 ≤ |(ω (m + 1) (I (m + 1) ω)).1| :=
            (Real.one_le_exp (mul_nonneg hc'_pos.le (Nat.cast_nonneg _))).trans hpow_le
          rw [Set.mem_ofPred_eq, logPlus_eq_of_one_le hgt1]
          calc c' * ((m + 1 : ℕ) : ℝ) = Real.log (Real.exp (c' * ((m + 1 : ℕ) : ℝ))) :=
                (Real.log_exp _).symm
            _ ≤ Real.log |(ω (m + 1) (I (m + 1) ω)).1| :=
                Real.log_le_log (Real.exp_pos _) hpow_le
        exact (measure_mono hAB).trans (measure_biUnion_finset_le _ _)
      have hA_sum : ∑' t : ℕ, P (A t) ≠ ⊤ := by
        let F := Finset.univ.filter (fun k : Fin d ↦ IsEssential Q k)
        have htail : ∑' m : ℕ, P (A (m + 1)) < ⊤ := by
          have hsum_bd : (∑' m : ℕ, P (A (m + 1))) ≤
              ∑ k ∈ F, ∑' m : ℕ, P {ω | c' * ((m + 1 : ℕ) : ℝ) ≤ logPlus |(ω (m + 1) k).1|} := by
            refine (tsum_le_tsum hsub_m).trans_eq ?_
            rw [← Finset.sum_coe_sort F,
              show (∑' m : ℕ, ∑ k ∈ F,
                  P {ω | c' * ((m + 1 : ℕ) : ℝ) ≤ logPlus |(ω (m + 1) k).1|}) =
                  ∑' m : ℕ, ∑' k : F,
                    P {ω | c' * ((m + 1 : ℕ) : ℝ) ≤ logPlus |(ω (m + 1) k.1).1|} from
                tsum_congr fun m ↦ (Finset.sum_coe_sort F _).symm.trans (tsum_fintype _).symm,
              tsum_comm]
            exact tsum_fintype _
          exact lt_of_le_of_lt hsum_bd
            (ENNReal.sum_lt_top.mpr fun k hk ↦ hsum_k k (Finset.mem_filter.mp hk).2)
        have hle0 : ∑' t : ℕ, P (A t) ≤ P (A 0) + ∑' m : ℕ, P (A (m + 1)) := by
          rw [ENNReal.tsum_eq_iSup_nat]
          refine iSup_le fun n ↦ ?_
          rcases n with _ | n
          · simp
          · rw [Finset.sum_range_succ', add_comm]
            exact add_le_add le_rfl (sum_le_tsum _)
        exact (lt_of_le_of_lt hle0 (ENNReal.add_lt_top.mpr ⟨measure_lt_top P _, htail⟩)).ne
      filter_upwards [ae_eventually_notMem hA_sum, h_ess_ae] with ω hnotA ⟨N₁, hN₁⟩
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hnotA
      have hgeom : Summable (fun t : ℕ ↦ (Real.exp (-c)) ^ t) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine Summable.of_norm_bounded_eventually hgeom ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with t ht
      have hlt : γ ^ t * |(ω t (I t ω)).1| < Real.exp (-c * t) := by
        by_contra hge
        exact hN₂ t ((le_max_right N₁ N₂).trans ht)
          ⟨hN₁ t ((le_max_left N₁ N₂).trans ht), not_lt.mp hge⟩
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ0.le t) (abs_nonneg _)),
        ← Real.exp_nat_mul, mul_comm (t : ℝ) (-c)]
      exact hlt.le
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    refine (summable_sum (s := Finset.univ) fun i _ ↦ hω i).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (pow_nonneg hγ0.le t) (abs_nonneg _))]
    intro i
    have hterm_i : ‖bellmanTerm γ couplingRJ t ω i‖ =
        γ ^ t * |(ω t (bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i)).1| := by
      change ‖(bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ (couplingRJ t ω).1) i‖ = _
      rw [prod_bellmanMatrix_mulVec, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hγ0.le t), couplingRJ_apply]
    rw [hterm_i]
    exact Finset.single_le_sum
      (f := fun j : Fin d ↦ γ ^ t * |(ω t (bellmanIndex (fun s ↦ (couplingRJ s ω).2) t j)).1|)
      (fun j _ ↦ mul_nonneg (pow_nonneg hγ0.le t) (abs_nonneg _)) (Finset.mem_univ i)

/-- Almost-sure summability of the vector series `bellmanTerm γ couplingRJ t` under
`couplingProcessMeasure jointLaw` assuming essential `logPlus`-integrability. -/
theorem ae_summable_bellmanTerm_of_essential_logPlus {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (hess : ∀ k : Fin d, IsEssential (bellmanTransition (couplingMarginals jointLaw)) k →
      Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|)
        (couplingMarginals jointLaw k : Measure (ℝ × Fin d))) :
    ∀ᵐ ω ∂couplingProcessMeasure jointLaw,
      Summable (fun t : ℕ ↦ bellmanTerm γ couplingRJ t ω) :=
  (ae_summable_bellmanSeries_of_essential_logPlus hγ0 hγ1 jointLaw hess).mono fun _ h ↦ h.of_norm

private lemma tendsto_iterate_series_of_ae_summable_coupling {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (hsumm : ∀ᵐ ω ∂couplingProcessMeasure jointLaw,
      Summable (fun t : ℕ ↦ ‖bellmanTerm γ couplingRJ t ω‖))
    (ζ₀ : ProbabilityMeasure (Fin d → ℝ)) :
    ∃ ζ : ProbabilityMeasure (Fin d → ℝ),
      (ζ : Measure (Fin d → ℝ)) =
        (couplingProcessMeasure jointLaw).map (bellmanSeries γ couplingRJ) ∧
      Tendsto (fun n ↦ (multivariateBellmanOp γ jointLaw)^[n] ζ₀) atTop (𝓝 ζ) := by
  let P := couplingProcessMeasure jointLaw
  have hconv_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ bellmanPartialSeries γ couplingRJ n ω) atTop
        (𝓝 (bellmanSeries γ couplingRJ ω)) :=
    hsumm.mono fun ω hω ↦ by
      have h : Tendsto (fun n ↦ ∑ t ∈ Finset.range n, bellmanTerm γ couplingRJ t ω) atTop
          (𝓝 (∑' t : ℕ, bellmanTerm γ couplingRJ t ω)) := hω.of_norm.hasSum.tendsto_sum_nat
      exact h
  have h_ae : AEMeasurable (bellmanSeries γ couplingRJ) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n ↦ (measurable_bellmanPartialSeries γ n).aemeasurable) hconv_ae
  have hprob : IsProbabilityMeasure (P.map (bellmanSeries γ couplingRJ)) :=
    (Measure.isProbabilityMeasure_map_iff h_ae).mpr inferInstance
  let ζ_lim : ProbabilityMeasure (Fin d → ℝ) :=
    (P.map (bellmanSeries γ couplingRJ)).toProbabilityMeasure
  refine ⟨ζ_lim, Measure.coe_toProbabilityMeasure _, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  let P_prod := (ζ₀ : Measure (Fin d → ℝ)).prod P
  have hae_lim : ∀ᵐ z ∂P_prod,
      Tendsto (fun n ↦ bellmanPartialSeries γ couplingRJ n z.2 +
          bellmanMatrixProd γ (fun s ↦ (couplingRJ s z.2).2) n *ᵥ z.1)
        atTop (𝓝 (bellmanSeries γ couplingRJ z.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hconv_ae] with z hz
    have hrem : Tendsto (fun n ↦ bellmanMatrixProd γ (fun s ↦ (couplingRJ s z.2).2) n *ᵥ z.1)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds
        (by simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).mul_const ‖z.1‖)
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hγ0.le n) (norm_nonneg z.1))]
      intro i
      rw [prod_bellmanMatrix_mulVec, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hγ0.le n)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z.1 _) (pow_nonneg hγ0.le n)
    simpa only [add_zero] using hz.add hrem
  have hmeas_n : ∀ n : ℕ, Measurable (fun z : (Fin d → ℝ) × CouplingProcessSpace d ↦
      bellmanPartialSeries γ couplingRJ n z.2 +
        bellmanMatrixProd γ (fun s ↦ (couplingRJ s z.2).2) n *ᵥ z.1) := fun n ↦
    ((measurable_bellmanPartialSeries γ n).comp measurable_snd).add
      (measurable_mulVec ((measurable_bellmanMatrixProd_couplingRJ γ n).comp measurable_snd)
        measurable_fst)
  have hint_tend : Tendsto (fun n ↦
      ∫ z, f (bellmanPartialSeries γ couplingRJ n z.2 +
        bellmanMatrixProd γ (fun s ↦ (couplingRJ s z.2).2) n *ᵥ z.1) ∂P_prod)
      atTop (𝓝 (∫ z, f (bellmanSeries γ couplingRJ z.2) ∂P_prod)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.measurable.comp (hmeas_n n)).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ Eventually.of_forall fun z ↦ f.norm_coe_le_norm _)
      (by filter_upwards [hae_lim] with z hz; exact (f.continuous.tendsto _).comp hz)
  refine hint_tend.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
  · rw [iterate_multivariateBellmanOp_eq_law γ jointLaw ζ₀ n,
      integral_map (hmeas_n n).aemeasurable f.continuous.aestronglyMeasurable]
  · simp only [ζ_lim, Measure.coe_toProbabilityMeasure]
    congr 1
    have h_ae' : AEMeasurable (bellmanSeries γ couplingRJ) (P_prod.map Prod.snd) := by
      simpa [P_prod, Measure.map_snd_prod] using h_ae
    change ∫ z : (Fin d → ℝ) × CouplingProcessSpace d,
        f ((bellmanSeries γ couplingRJ ∘ Prod.snd) z) ∂P_prod =
      ∫ x, f x ∂(P.map (bellmanSeries γ couplingRJ))
    rw [← integral_map (h_ae'.comp_measurable measurable_snd) f.continuous.aestronglyMeasurable,
      ← AEMeasurable.map_map_of_aemeasurable h_ae' measurable_snd.aemeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]

/-- **Corollary 1 (`\label{cor:multivariate}`)**: six-way equivalence for existence and
uniqueness of fixed points of `multivariateBellmanOp γ jointLaw`, weak convergence of iterates,
almost-sure absolute convergence of the vector Bellman series, fixed-point existence for
`bellmanOp`, and finiteness of $\mathbb{E}[\log^+ |R_i|]$ for all essential states `i`. -/
theorem tfae_multivariateBellmanOp_existence [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    ([ ∃ ζ : ProbabilityMeasure (Fin d → ℝ), multivariateBellmanOp γ jointLaw ζ = ζ,
       ∀ ζ₀ : ProbabilityMeasure (Fin d → ℝ), ∃ ζ : ProbabilityMeasure (Fin d → ℝ),
         Tendsto (fun n ↦ (multivariateBellmanOp γ jointLaw)^[n] ζ₀) atTop (𝓝 ζ),
       ∃ ζ₀ ζ : ProbabilityMeasure (Fin d → ℝ),
         Tendsto (fun n ↦ (multivariateBellmanOp γ jointLaw)^[n] ζ₀) atTop (𝓝 ζ),
       ∀ᵐ ω ∂couplingProcessMeasure jointLaw,
         Summable (fun t : ℕ ↦ ‖bellmanTerm γ couplingRJ t ω‖),
       ∃ η : Fin d → ProbabilityMeasure ℝ,
         bellmanOp γ (couplingMarginals jointLaw) η = η,
       ∀ i : Fin d, IsEssential (bellmanTransition (couplingMarginals jointLaw)) i →
         Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|)
           (couplingMarginals jointLaw i : Measure (ℝ × Fin d)) ] : List Prop).TFAE := by
  tfae_have 1 → 5 :=
    fun (h : ∃ ζ : ProbabilityMeasure (Fin d → ℝ), multivariateBellmanOp γ jointLaw ζ = ζ) ↦
      let ⟨ζ, hfix⟩ := h
      ⟨fun i ↦ ζ.map (Function.eval i), fixedPoint_couplingMarginals_of_multivariateBellmanOp
        γ jointLaw hfix⟩
  tfae_have 5 ↔ 6 := (tfae_bellmanOp_existence d hγ0 hγ1 (couplingMarginals jointLaw)).out 1 2
  tfae_have 6 → 4 :=
    fun hess ↦ ae_summable_bellmanSeries_of_essential_logPlus hγ0 hγ1 jointLaw hess
  tfae_have 4 → 2 := by
    intro hsumm ζ₀
    obtain ⟨ζ, _, htend⟩ :=
      tendsto_iterate_series_of_ae_summable_coupling hγ0 hγ1 jointLaw hsumm ζ₀
    exact ⟨ζ, htend⟩
  tfae_have 2 → 3 := fun h ↦ ⟨⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩, h _⟩
  tfae_have 3 → 1 := fun ⟨ζ₀, ζ, hζ⟩ ↦ ⟨ζ, tendsto_nhds_unique
    (((continuous_multivariateBellmanOp γ jointLaw).tendsto ζ).comp hζ)
    ((hζ.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [← Function.iterate_succ_apply' (multivariateBellmanOp γ jointLaw) n ζ₀])⟩
  tfae_finish

private lemma ae_summable_of_multivariateFixedPoint {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ) :
    ∀ᵐ ω ∂couplingProcessMeasure jointLaw,
      Summable (fun t : ℕ ↦ ‖bellmanTerm γ couplingRJ t ω‖) := by
  by_cases hd : d = 0
  · subst hd; refine Eventually.of_forall fun ω ↦ ?_
    simp_rw [fun t ↦ norm_eq_zero.mpr (Subsingleton.elim (bellmanTerm γ couplingRJ t ω) 0)]
    exact summable_zero
  · have : NeZero d := ⟨hd⟩
    exact ((tfae_multivariateBellmanOp_existence hγ0 hγ1 jointLaw).out 1 4).mp
      (⟨ζ, hfix⟩ : ∃ ζ : ProbabilityMeasure (Fin d → ℝ), multivariateBellmanOp γ jointLaw ζ = ζ)

/-- Characterization of any fixed point `ζ` of `multivariateBellmanOp γ jointLaw` as the law of
`bellmanSeries γ couplingRJ` under `couplingProcessMeasure jointLaw`. -/
theorem fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ) :
    (ζ : Measure (Fin d → ℝ)) =
      (couplingProcessMeasure jointLaw).map (bellmanSeries γ couplingRJ) := by
  have hsumm := ae_summable_of_multivariateFixedPoint hγ0 hγ1 jointLaw hfix
  obtain ⟨ζ', hlaw, htend⟩ :=
    tendsto_iterate_series_of_ae_summable_coupling hγ0 hγ1 jointLaw hsumm ζ
  have hiter : ∀ n : ℕ, (multivariateBellmanOp γ jointLaw)^[n] ζ = ζ := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply, hfix, ih]
  simp_rw [hiter] at htend
  have hζ_eq : (ζ : ProbabilityMeasure (Fin d → ℝ)) = ζ' :=
    tendsto_nhds_unique tendsto_const_nhds htend
  exact (congrArg Subtype.val hζ_eq).trans hlaw

/-- Global weak convergence `(multivariateBellmanOp γ jointLaw)^[n] ζ₀ → ζ` for every `ζ₀`
whenever `ζ` is a fixed point of `multivariateBellmanOp γ jointLaw`. -/
theorem tendsto_iterate_multivariateBellmanOp_of_fixedPoint {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ) (ζ₀ : ProbabilityMeasure (Fin d → ℝ)) :
    Tendsto (fun n ↦ (multivariateBellmanOp γ jointLaw)^[n] ζ₀) atTop (𝓝 ζ) := by
  have hsumm := ae_summable_of_multivariateFixedPoint hγ0 hγ1 jointLaw hfix
  obtain ⟨ζ', hlaw', htend⟩ :=
    tendsto_iterate_series_of_ae_summable_coupling hγ0 hγ1 jointLaw hsumm ζ₀
  have hlaw := fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries hγ0 hγ1 jointLaw hfix
  have heq : ζ' = ζ := ProbabilityMeasure.toMeasure_injective (hlaw'.trans hlaw.symm)
  rwa [heq] at htend

/-- Uniqueness of the fixed point of `multivariateBellmanOp γ jointLaw` when `0 < γ < 1`. -/
theorem unique_fixedPoint_multivariateBellmanOp {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    {ζ₁ ζ₂ : ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : multivariateBellmanOp γ jointLaw ζ₁ = ζ₁)
    (h₂ : multivariateBellmanOp γ jointLaw ζ₂ = ζ₂) :
    ζ₁ = ζ₂ :=
  ProbabilityMeasure.toMeasure_injective
    ((fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries hγ0 hγ1 jointLaw h₁).trans
      (fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries hγ0 hγ1 jointLaw h₂).symm)

/-- Identification of the unique fixed point `η` of `bellmanOp γ (couplingMarginals jointLaw)` as
the coordinate marginal laws of a fixed point `ζ` of `multivariateBellmanOp γ jointLaw`. -/
theorem fixedPoint_couplingMarginals_eq_eval_map {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    {ζ : ProbabilityMeasure (Fin d → ℝ)} {η : Fin d → ProbabilityMeasure ℝ}
    (hζ : multivariateBellmanOp γ jointLaw ζ = ζ)
    (hη : bellmanOp γ (couplingMarginals jointLaw) η = η) :
    η = fun i ↦ ζ.map (Function.eval i) :=
  unique_fixedPoint_bellmanOp hγ0 hγ1 (couplingMarginals jointLaw) hη
    (fixedPoint_couplingMarginals_of_multivariateBellmanOp γ jointLaw hζ)

/-- Existence and uniqueness of the fixed point `ζ` of `multivariateBellmanOp γ jointLaw` lifting
a fixed point `η` of `bellmanOp γ (couplingMarginals jointLaw)`. -/
theorem exists_unique_fixedPoint_multivariateBellmanOp_of_marginal [NeZero d] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ}
    (hη : bellmanOp γ (couplingMarginals jointLaw) η = η) :
    ∃! ζ : ProbabilityMeasure (Fin d → ℝ),
      multivariateBellmanOp γ jointLaw ζ = ζ ∧ ∀ i, ζ.map (Function.eval i) = η i := by
  obtain ⟨ζ, hζ⟩ := ((tfae_multivariateBellmanOp_existence hγ0 hγ1 jointLaw).out 5 1).mp
    (⟨η, hη⟩ : ∃ η : Fin d → ProbabilityMeasure ℝ,
      bellmanOp γ (couplingMarginals jointLaw) η = η)
  have hm := fixedPoint_couplingMarginals_eq_eval_map hγ0 hγ1 jointLaw hζ hη
  refine ⟨ζ, ⟨hζ, fun i ↦ (congrFun hm i).symm⟩, fun ζ' ⟨hζ', _⟩ ↦
    unique_fixedPoint_multivariateBellmanOp hγ0 hγ1 jointLaw hζ' hζ⟩

end CorollaryMultivariate

/-! ### 4. Top Lyapunov Exponent and Euclidean Operator Norm Witness -/

section TopLyapunovAndWitness

/-- Universal lower bound $\gamma^t \le \|\prod_{s=0}^{t-1} \mathbf{J}^{(s)}\|_{\ell^2}$ when
`d ≥ 1` and `γ ≥ 0`. -/
theorem l2_opNorm_bellmanMatrixProd_ge {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 ≤ γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) :
    γ ^ t ≤ ‖bellmanMatrixProd γ J_seq t‖ := by
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hv_norm : ‖v‖ = Real.sqrt d := by
    rw [← Real.sqrt_sq (norm_nonneg v), PiLp.norm_sq_eq_of_L2]; simp [v]
  have hmul : ‖WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ v.ofLp)‖ = Real.sqrt d * γ ^ t := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hcoord : ∀ i : Fin d,
        ‖(WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ v.ofLp)) i‖ ^ 2 = (γ ^ t) ^ 2 :=
      fun i ↦ by
      change ‖(bellmanMatrixProd γ J_seq t *ᵥ v.ofLp) i‖ ^ 2 = (γ ^ t) ^ 2
      rw [prod_bellmanMatrix_mulVec]
      simp [v, Real.norm_eq_abs, abs_of_nonneg hγ]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (pow_nonneg hγ t)]
  have hop := Matrix.l2_opNorm_mulVec (bellmanMatrixProd γ J_seq t) v
  change ‖WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ v.ofLp)‖ ≤
    ‖bellmanMatrixProd γ J_seq t‖ * ‖v‖ at hop
  rw [hmul, hv_norm] at hop
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  exact (mul_le_mul_iff_left₀ hd_pos).mp (by simpa [mul_comm] using hop)

/-- Universal upper bound
$\|\prod_{s=0}^{t-1} \mathbf{J}^{(s)}\|_{\ell^2} \le \sqrt{d}\,\gamma^t$ when `γ ≥ 0`. -/
theorem l2_opNorm_bellmanMatrixProd_le {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) :
    ‖bellmanMatrixProd γ J_seq t‖ ≤ Real.sqrt d * γ ^ t := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp)‖ ≤ _
  simpa using norm_prod_bellmanMatrix_mulVec_le hγ J_seq t x.ofLp

private lemma log_opNorm_bellmanMatrixProd_bounds {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 < γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) :
    (t : ℝ) * Real.log γ ≤ Real.log ‖bellmanMatrixProd γ J_seq t‖ ∧
      Real.log ‖bellmanMatrixProd γ J_seq t‖ ≤ Real.log (Real.sqrt d) + (t : ℝ) * Real.log γ := by
  have hpow_pos : 0 < γ ^ t := pow_pos hγ t
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hge := l2_opNorm_bellmanMatrixProd_ge hγ.le J_seq t
  have hle := l2_opNorm_bellmanMatrixProd_le hγ.le J_seq t
  have hnorm_pos : 0 < ‖bellmanMatrixProd γ J_seq t‖ := lt_of_lt_of_le hpow_pos hge
  exact ⟨by rw [← Real.log_pow]; exact Real.log_le_log hpow_pos hge,
    (Real.log_le_log hnorm_pos hle).trans_eq
      (by rw [Real.log_mul hd_pos.ne' hpow_pos.ne', Real.log_pow])⟩

private lemma integrable_log_opNorm_bellmanMatrixProd {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 < γ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t‖)
      (couplingProcessMeasure jointLaw) := by
  have hmeas : Measurable
      (fun ω : CouplingProcessSpace d ↦
        Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t‖) :=
    Real.measurable_log.comp
      ((AffineRecurrence.measurable_opNorm (ι := Fin d)).comp
        (measurable_bellmanMatrixProd_couplingRJ γ t))
  let B : ℝ := max |(t : ℝ) * Real.log γ| |Real.log (Real.sqrt d) + (t : ℝ) * Real.log γ|
  refine Integrable.of_bound hmeas.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨h1, h2⟩ := log_opNorm_bellmanMatrixProd_bounds hγ (fun s ↦ (couplingRJ s ω).2) t
  exact ⟨by linarith [neg_abs_le ((t : ℝ) * Real.log γ),
      le_max_left |(t : ℝ) * Real.log γ| |Real.log (Real.sqrt d) + (t : ℝ) * Real.log γ|],
    by linarith [le_abs_self (Real.log (Real.sqrt d) + (t : ℝ) * Real.log γ),
      le_max_right |(t : ℝ) * Real.log γ| |Real.log (Real.sqrt d) + (t : ℝ) * Real.log γ|]⟩

/-- Exact top Lyapunov exponent (`\eqref{eq:Lyapunov}`) under `couplingProcessMeasure jointLaw`:
$\inf_{t \ge 1} t^{-1} \mathbb{E}[\log \|\prod_{s=0}^{t-1} \mathbf{J}^{(s)}\|] = \log \gamma$. -/
theorem iInf_topLyapunov_bellmanMatrix {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 < γ)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    (⨅ t : {t : ℕ // 0 < t}, (t.1 : ℝ)⁻¹ *
      ∫ ω, Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t.1‖
        ∂couplingProcessMeasure jointLaw) = Real.log γ := by
  let P := couplingProcessMeasure jointLaw
  let f : {t : ℕ // 0 < t} → ℝ := fun t ↦
    (t.1 : ℝ)⁻¹ * ∫ ω, Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t.1‖ ∂P
  have hf_bounds : ∀ t : {t : ℕ // 0 < t},
      Real.log γ ≤ f t ∧ f t ≤ (t.1 : ℝ)⁻¹ * Real.log (Real.sqrt d) + Real.log γ := fun t ↦ by
    have ht_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr t.2
    have hint := integrable_log_opNorm_bellmanMatrixProd hγ jointLaw t.1
    have hlow : (t.1 : ℝ) * Real.log γ ≤
        ∫ ω, Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t.1‖ ∂P := by
      simpa using integral_mono (integrable_const _) hint
        fun ω ↦ (log_opNorm_bellmanMatrixProd_bounds hγ (fun s ↦ (couplingRJ s ω).2) t.1).1
    have hup : ∫ ω, Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t.1‖ ∂P ≤
        Real.log (Real.sqrt d) + (t.1 : ℝ) * Real.log γ := by
      simpa using integral_mono hint (integrable_const _)
        fun ω ↦ (log_opNorm_bellmanMatrixProd_bounds hγ (fun s ↦ (couplingRJ s ω).2) t.1).2
    refine ⟨?_, ?_⟩
    · calc Real.log γ = (t.1 : ℝ)⁻¹ * ((t.1 : ℝ) * Real.log γ) := by field_simp
        _ ≤ f t := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr ht_pos.le)
    · calc f t ≤ (t.1 : ℝ)⁻¹ * (Real.log (Real.sqrt d) + (t.1 : ℝ) * Real.log γ) :=
            mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr ht_pos.le)
        _ = (t.1 : ℝ)⁻¹ * Real.log (Real.sqrt d) + Real.log γ := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
  have hbdd : BddBelow (Set.range f) := ⟨Real.log γ, by rintro _ ⟨t, rfl⟩; exact (hf_bounds t).1⟩
  refine le_antisymm ?_ (le_ciInf fun t ↦ (hf_bounds t).1)
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (Real.sqrt d) + Real.log γ)
      atTop (𝓝 (Real.log γ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [zero_mul, zero_add] using (h0.mul_const _).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦
    (ciInf_le hbdd ⟨n + 1, Nat.succ_pos n⟩).trans (hf_bounds ⟨n + 1, Nat.succ_pos n⟩).2

private lemma matrixProd_couplingMatrix_eq_bellmanMatrixProd {d : ℕ} (γ : ℝ)
    (ω : CouplingProcessSpace d) (k : ℕ) :
    AffineRecurrence.matrixProd (fun s : ℤ ↦ couplingMatrix γ (ω (s - 1).toNat)) k =
      bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) k := by
  induction k with
  | zero => rw [AffineRecurrence.matrixProd_zero, bellmanMatrixProd_zero]
  | succ k ih =>
    rw [AffineRecurrence.matrixProd_succ, bellmanMatrixProd_succ, ih]
    congr 1; simp [couplingMatrix_def, couplingRJ_apply]

/-- When `0 < γ < 1` and `d ≥ 1`, the random Bellman transition matrices satisfy
`ProbabilityTheory.AffineRecurrence.HasNegativeTopLyapunov`. -/
theorem hasNegativeTopLyapunov_bellmanMatrix {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) :
    AffineRecurrence.HasNegativeTopLyapunov
      (fun (s : ℤ) (ω : CouplingProcessSpace d) ↦ couplingMatrix γ (ω (s - 1).toNat))
      (couplingProcessMeasure jointLaw) := by
  let P := couplingProcessMeasure jointLaw
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (Real.log (Real.sqrt d) / (-Real.log γ)))
  have hk_pos : 0 < k := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hk)
  have hk_lt : Real.log (Real.sqrt d) + (k : ℝ) * Real.log γ < 0 := by
    have h1 := lt_of_le_of_lt (le_max_right _ _) hk
    rw [div_lt_iff₀ (by linarith : 0 < -Real.log γ)] at h1; linarith
  let L : ℝ := -(k : ℝ) * Real.log γ
  refine ⟨k, hk_pos, L, by dsimp [L]; nlinarith, ?_⟩
  have h_trunc_eq : (fun ω : CouplingProcessSpace d ↦
      AffineRecurrence.truncLog L
        ‖AffineRecurrence.matrixProd (fun s : ℤ ↦ couplingMatrix γ (ω (s - 1).toNat)) k‖) =
      fun ω ↦ Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) k‖ := funext fun ω ↦ by
    rw [matrixProd_couplingMatrix_eq_bellmanMatrixProd]
    have hnorm_pos : 0 < ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) k‖ :=
      lt_of_lt_of_le (pow_pos hγ0 k)
        (l2_opNorm_bellmanMatrixProd_ge hγ0.le (fun s ↦ (couplingRJ s ω).2) k)
    rw [AffineRecurrence.truncLog_pos hnorm_pos, max_eq_left]
    calc -L = (k : ℝ) * Real.log γ := by dsimp [L]; ring
      _ ≤ Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) k‖ :=
          (log_opNorm_bellmanMatrixProd_bounds hγ0 (fun s ↦ (couplingRJ s ω).2) k).1
  rw [h_trunc_eq]
  calc ∫ ω, Real.log ‖bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) k‖ ∂P
      ≤ ∫ _ : CouplingProcessSpace d, (Real.log (Real.sqrt d) + (k : ℝ) * Real.log γ) ∂P :=
        integral_mono (integrable_log_opNorm_bellmanMatrixProd hγ0 jointLaw k)
          (integrable_const _)
          fun ω ↦ (log_opNorm_bellmanMatrixProd_bounds hγ0 (fun s ↦ (couplingRJ s ω).2) k).2
    _ = Real.log (Real.sqrt d) + (k : ℝ) * Real.log γ := by simp
    _ < 0 := hk_lt

/-- Exact Euclidean operator norm of a constant-destination Bellman transition matrix:
`‖bellmanMatrix γ (fun _ : Fin d ↦ i₀)‖ = Real.sqrt d * γ` for `0 ≤ γ`. -/
theorem l2_opNorm_bellmanMatrix_const {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (i₀ : Fin d) :
    ‖bellmanMatrix γ (fun _ : Fin d ↦ i₀)‖ = Real.sqrt d * γ := by
  let J : Fin d → Fin d := fun _ ↦ i₀
  have hle : ‖bellmanMatrix γ J‖ ≤ Real.sqrt d * γ := by
    simpa only [bellmanMatrixProd_succ, bellmanMatrixProd_zero, one_mul, pow_one] using
      l2_opNorm_bellmanMatrixProd_le hγ (fun _ ↦ J) 1
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have hmul : ‖WithLp.toLp 2 (bellmanMatrix γ J *ᵥ v.ofLp)‖ = Real.sqrt d * γ := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hcoord : ∀ i : Fin d, ‖(WithLp.toLp 2 (bellmanMatrix γ J *ᵥ v.ofLp)) i‖ ^ 2 = γ ^ 2 :=
      fun i ↦ by
        change ‖(bellmanMatrix γ J *ᵥ v.ofLp) i‖ ^ 2 = γ ^ 2
        have h1 : bellmanMatrix γ J = bellmanMatrixProd γ (fun _ ↦ J) 1 := by
          simp [bellmanMatrixProd_succ, bellmanMatrixProd_zero]
        rw [h1, prod_bellmanMatrix_mulVec]
        simp [v, J, bellmanIndex_succ, Real.norm_eq_abs, abs_of_nonneg hγ]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hγ]
  have hop := Matrix.l2_opNorm_mulVec (bellmanMatrix γ J) v
  change ‖WithLp.toLp 2 (bellmanMatrix γ J *ᵥ v.ofLp)‖ ≤ ‖bellmanMatrix γ J‖ * ‖v‖ at hop
  rw [hmul, show ‖v‖ = 1 from by simp [v], mul_one] at hop
  exact le_antisymm hle hop

/-- Operator norm discrepancy witness (lines 555 and 746): in dimension `d = 2`, for `0 < γ`,
`‖bellmanMatrix γ (fun _ : Fin 2 ↦ (0 : Fin 2))‖ = Real.sqrt 2 * γ`. -/
theorem bellmanMatrix_const_l2_opNorm {γ : ℝ} (hγ : 0 < γ) :
    ‖bellmanMatrix γ (fun _ : Fin 2 ↦ (0 : Fin 2))‖ = Real.sqrt 2 * γ := by
  simpa using l2_opNorm_bellmanMatrix_const hγ.le (0 : Fin 2)

/-- Strict inequality `γ < ‖bellmanMatrix γ (fun _ : Fin 2 ↦ (0 : Fin 2))‖` for `0 < γ`. -/
theorem lt_bellmanMatrix_const_l2_opNorm {γ : ℝ} (hγ : 0 < γ) :
    γ < ‖bellmanMatrix γ (fun _ : Fin 2 ↦ (0 : Fin 2))‖ := by
  rw [bellmanMatrix_const_l2_opNorm hγ]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (zero_le_one' ℝ)]; norm_num
  simpa only [one_mul] using mul_lt_mul_of_pos_right hsqrt hγ

end TopLyapunovAndWitness

end Papers.arxiv_2202_00081
