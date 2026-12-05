module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.Defs
public import PaperLib.Probability.MonteCarlo.RheeGlynn.CoupledChain
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Four-Chain Lagged Initialization, Theoretical Assumptions, and Cross-Level Moment Bounds

Formalizes the four-chain lagged initialization measure $\overline{\nu}_{l,l-1}$ and marginal
trajectory projections from Section 2.4.3, the theoretical standing hypotheses `(A1)`–`(A5)` and
their structural consequences from Section 3.1, and the four-tuple closeness-ball escape and
$(2 + \varepsilon)$-moment estimates from Appendix A of Ruzayqat, Chada, and Jasra,
*Unbiased Estimation Using Underdamped Langevin Dynamics* (`arXiv:2206.07202`,
`ub_under_damped_06_10.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_07202.fourChainLaggedInit`,
  `Papers.arxiv_2206_07202.fst_fourChainLaggedInit`,
  `Papers.arxiv_2206_07202.snd_fourChainLaggedInit`,
  `Papers.arxiv_2206_07202.markovChainLaw_fourChain_map_fst`,
  `Papers.arxiv_2206_07202.markovChainLaw_fourChain_map_snd`:
  four-chain lagged initial law $\overline{\nu}_{l,l-1}$ and projections onto fine and coarse
  lagged Markov path laws and single-coordinate step-$n$ marginals.
* `Papers.arxiv_2206_07202.AssumptionA1`, `Papers.arxiv_2206_07202.AssumptionA2`,
  `Papers.arxiv_2206_07202.AssumptionA3`, `Papers.arxiv_2206_07202.AssumptionA4`,
  `Papers.arxiv_2206_07202.AssumptionA5`:
  Foster–Lyapunov drift and $\mathscr{V}$-uniform geometric ergodicity, geometric meeting-time
  tails, uniform metric-Lipschitz transition regularity, weak bias and cross-level kernel error,
  and four-tuple closeness-ball escape bounds with polynomial metric growth.
* `Papers.arxiv_2206_07202.measurable_uncurry_of_assumptionA3_A5`,
  `Papers.arxiv_2206_07202.AssumptionA1.integrable_and_kernelEval_pow_V_le`,
  `Papers.arxiv_2206_07202.AssumptionA2.unconditional_fine_and_coarse_tails`,
  `Papers.arxiv_2206_07202.kernelEval_cross_level_lip_sub_le`:
  joint measurability of $\tilde{\mathsf{d}}$, iterated Lyapunov moment bounds, unconditional
  fine/coarse/joint geometric meeting-time tails, and Lipschitz–discretization kernel bounds.
* `Papers.arxiv_2206_07202.appendix_lemma_ball_compl_and_cross_level_moment`,
  `Papers.arxiv_2206_07202.appendix_lemma_of_fourChainLaggedInit`:
  cumulative closeness-ball complement bound $C(n+1)\Delta_l^{\beta_2(2+\varepsilon)}$ and
  cross-level $(2+\varepsilon)$-moment bound $C(n+1)\Delta_l^{\beta_2(1 + \varepsilon / 2)}$.

## Source correspondence

* `ub_under_damped_06_10.tex:430-458` (Section 2.4.3): `fourChainLaggedInit`,
  `fst_fourChainLaggedInit`, `snd_fourChainLaggedInit`, `isCoupling_fourChainLaggedInit`,
  `markovChainLaw_fourChain_map_fst`, `markovChainLaw_fourChain_map_snd`,
  `markovChainLaw_fourChainLaggedInit_map_fst_fst`,
  `markovChainLaw_fourChainLaggedInit_map_fst_snd`,
  `markovChainLaw_fourChainLaggedInit_map_snd_fst`,
  `markovChainLaw_fourChainLaggedInit_map_snd_snd`.
* `ub_under_damped_06_10.tex:533-605` (Section 3.1, `\label{ass:1}`–`\label{ass:5}`):
  `AssumptionA1`–`AssumptionA5`, `measurable_uncurry_of_assumptionA3_A5`,
  `AssumptionA1.integrable_and_kernelEval_pow_V_le`, `AssumptionA1.integrable_V_π_lvl`,
  `AssumptionA2.unconditional_fine_and_coarse_tails`, `kernelEval_cross_level_lip_sub_le`.
* `ub_under_damped_06_10.tex:875-907` (Appendix A Lemma):
  `appendix_lemma_ball_compl_and_cross_level_moment`, `appendix_lemma_of_fourChainLaggedInit`.

## Formalization notes

* In `ub_under_damped_06_10.tex:876, 882` (Appendix A Lemma), `\ref{ass:4}` (`(A4)`) is printed
  where `(A5)` defines $\beta_2, \varepsilon$ and supplies the closeness-ball
  escape and $\tilde{\mathsf{d}}^{4(2+\varepsilon)} \in \mathcal{L}_{\mathscr{V} \otimes
  \mathscr{V}}$ hypotheses used in lines 886–896; the formalized lemma takes `AssumptionA1` and
  `AssumptionA5` (see `CrossLevelRepair.lean` for the repaired cross-level ball version
  `AssumptionA5Cross`).
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Four-Chain Lagged Initialization and Marginal Trajectory Projections -/

section FourChainInit

variable {U : Type*} [MeasurableSpace U]

private lemma measurable_prodProdProdComm :
    Measurable (Equiv.prodProdProdComm U U U U : (U × U) × (U × U) → (U × U) × (U × U)) :=
  (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

/-- Four-chain lagged initial law $\overline{\nu}_{l,l-1}$ on $\mathsf{U}^4$: advances the
primary pair $(u_l, u_{l-1})$ by $\overline{K}_{l,l-1}$ while holding the lagged pair
$(\tilde{u}_l, \tilde{u}_{l-1})$ fixed. -/
noncomputable def fourChainLaggedInit (νCheckPair : Measure ((U × U) × (U × U)))
    (KBar : Kernel (U × U) (U × U)) : Measure ((U × U) × (U × U)) :=
  (((KBar ∥ₖ (Kernel.id : Kernel (U × U) (U × U))) ∘ₘ
    (νCheckPair.map (Equiv.prodProdProdComm U U U U))).map (Equiv.prodProdProdComm U U U U))

lemma fourChainLaggedInit_def (νCheckPair : Measure ((U × U) × (U × U)))
    (KBar : Kernel (U × U) (U × U)) :
    fourChainLaggedInit νCheckPair KBar =
      (((KBar ∥ₖ (Kernel.id : Kernel (U × U) (U × U))) ∘ₘ
        (νCheckPair.map (Equiv.prodProdProdComm U U U U))).map
          (Equiv.prodProdProdComm U U U U)) := by rfl

private def prodProdProdCommMeasurableEquiv :
    ((U × U) × (U × U)) ≃ᵐ ((U × U) × (U × U)) :=
  ⟨Equiv.prodProdProdComm U U U U, measurable_prodProdProdComm, measurable_prodProdProdComm⟩

/-- `fourChainLaggedInit` is s-finite whenever `νCheckPair` is s-finite. -/
instance instSFiniteFourChainLaggedInit (νCheckPair : Measure ((U × U) × (U × U)))
    [SFinite νCheckPair] (KBar : Kernel (U × U) (U × U)) :
    SFinite (fourChainLaggedInit νCheckPair KBar) := by
  rw [fourChainLaggedInit_def]
  change SFinite (((KBar ∥ₖ (Kernel.id : Kernel (U × U) (U × U))) ∘ₘ
    (νCheckPair.map (prodProdProdCommMeasurableEquiv (U := U)))).map
      (prodProdProdCommMeasurableEquiv (U := U)))
  infer_instance

/-- `fourChainLaggedInit` is finite whenever `νCheckPair` is finite and `KBar` is finite. -/
instance instIsFiniteMeasureFourChainLaggedInit (νCheckPair : Measure ((U × U) × (U × U)))
    [IsFiniteMeasure νCheckPair] (KBar : Kernel (U × U) (U × U)) [IsFiniteKernel KBar] :
    IsFiniteMeasure (fourChainLaggedInit νCheckPair KBar) := by
  rw [fourChainLaggedInit_def]; have hm := measurable_prodProdProdComm (U := U)
  have _ : IsFiniteMeasure (νCheckPair.map (Equiv.prodProdProdComm U U U U)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; exact measure_lt_top _ _⟩
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; exact measure_lt_top _ _⟩

/-- `fourChainLaggedInit` is a probability measure for probability `νCheckPair` and Markov `KBar`.
-/
instance instIsProbabilityMeasureFourChainLaggedInit (νCheckPair : Measure ((U × U) × (U × U)))
    [IsProbabilityMeasure νCheckPair] (KBar : Kernel (U × U) (U × U)) [IsMarkovKernel KBar] :
    IsProbabilityMeasure (fourChainLaggedInit νCheckPair KBar) := by
  rw [fourChainLaggedInit_def]; have hm := measurable_prodProdProdComm (U := U)
  have _ : IsProbabilityMeasure (νCheckPair.map (Equiv.prodProdProdComm U U U U)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- First-pair marginal: `(fourChainLaggedInit νCheckPair KBar).fst` equals
`laggedCoupledInit νCheckF KF` under initial and kernel coupling marginals. -/
theorem fst_fourChainLaggedInit {νCheckPair : Measure ((U × U) × (U × U))}
    {νCheckF νCheckC : Measure (U × U)} (hν : IsCoupling νCheckPair νCheckF νCheckC)
    {KBar : Kernel (U × U) (U × U)} [IsMarkovKernel KBar] {KF KC : Kernel U U} [IsMarkovKernel KF]
    (hKBar : ∀ q : U × U, IsCoupling (KBar q) (KF q.1) (KC q.2)) :
    (fourChainLaggedInit νCheckPair KBar).fst = laggedCoupledInit νCheckF KF := by
  ext s hs; have hmσ := measurable_prodProdProdComm (U := U)
  have hm_proj : Measurable (Prod.map (Prod.fst : U × U → U) (Prod.fst : U × U → U)) :=
    measurable_fst.prodMap measurable_fst
  have hcomp_σ : (Prod.fst : (U × U) × (U × U) → U × U) ∘ (Equiv.prodProdProdComm U U U U) =
      Prod.map Prod.fst Prod.fst := by ext w <;> rfl
  rw [fourChainLaggedInit_def, Measure.fst_apply hs, Measure.map_apply hmσ (measurable_fst hs),
    ← Set.preimage_comp, hcomp_σ, Measure.bind_apply (hm_proj hs) (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ (hm_proj hs)) hmσ, ← hν.fst_eq, laggedCoupledInit_def,
    Measure.bind_apply hs (Kernel.aemeasurable _), Measure.fst,
    lintegral_map (Kernel.measurable_coe _ hs) measurable_fst]
  refine lintegral_congr fun z ↦ ?_
  rw [Kernel.parallelComp_apply, Kernel.id_apply, ← Measure.map_apply hm_proj hs,
    ← Measure.map_prod_map _ _ measurable_fst measurable_fst]
  simp only [Equiv.prodProdProdComm_apply]
  rw [← Measure.fst, (hKBar (z.1.1, z.2.1)).fst_eq, Measure.map_dirac' measurable_fst]
  simp [Kernel.parallelComp_apply, Kernel.id_apply]

/-- Second-pair marginal: `(fourChainLaggedInit νCheckPair KBar).snd` equals
`laggedCoupledInit νCheckC KC` under initial and kernel coupling marginals. -/
theorem snd_fourChainLaggedInit {νCheckPair : Measure ((U × U) × (U × U))}
    {νCheckF νCheckC : Measure (U × U)} (hν : IsCoupling νCheckPair νCheckF νCheckC)
    {KBar : Kernel (U × U) (U × U)} [IsMarkovKernel KBar] {KF KC : Kernel U U} [IsMarkovKernel KC]
    (hKBar : ∀ q : U × U, IsCoupling (KBar q) (KF q.1) (KC q.2)) :
    (fourChainLaggedInit νCheckPair KBar).snd = laggedCoupledInit νCheckC KC := by
  ext s hs; have hmσ := measurable_prodProdProdComm (U := U)
  have hm_proj : Measurable (Prod.map (Prod.snd : U × U → U) (Prod.snd : U × U → U)) :=
    measurable_snd.prodMap measurable_snd
  have hcomp_σ : (Prod.snd : (U × U) × (U × U) → U × U) ∘ (Equiv.prodProdProdComm U U U U) =
      Prod.map Prod.snd Prod.snd := by ext w <;> rfl
  rw [fourChainLaggedInit_def, Measure.snd_apply hs, Measure.map_apply hmσ (measurable_snd hs),
    ← Set.preimage_comp, hcomp_σ, Measure.bind_apply (hm_proj hs) (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ (hm_proj hs)) hmσ, ← hν.snd_eq, laggedCoupledInit_def,
    Measure.bind_apply hs (Kernel.aemeasurable _), Measure.snd,
    lintegral_map (Kernel.measurable_coe _ hs) measurable_snd]
  refine lintegral_congr fun z ↦ ?_
  rw [Kernel.parallelComp_apply, Kernel.id_apply, ← Measure.map_apply hm_proj hs,
    ← Measure.map_prod_map _ _ measurable_snd measurable_snd]
  simp only [Equiv.prodProdProdComm_apply]
  rw [← Measure.snd, (hKBar (z.1.1, z.2.1)).snd_eq, Measure.map_dirac' measurable_snd]
  simp [Kernel.parallelComp_apply, Kernel.id_apply]

/-- `fourChainLaggedInit νCheckPair KBar` couples `laggedCoupledInit νCheckF KF` and
`laggedCoupledInit νCheckC KC`. -/
theorem isCoupling_fourChainLaggedInit {νCheckPair : Measure ((U × U) × (U × U))}
    {νCheckF νCheckC : Measure (U × U)} (hν : IsCoupling νCheckPair νCheckF νCheckC)
    {KBar : Kernel (U × U) (U × U)} [IsMarkovKernel KBar]
    {KF KC : Kernel U U} [IsMarkovKernel KF] [IsMarkovKernel KC]
    (hKBar : ∀ q : U × U, IsCoupling (KBar q) (KF q.1) (KC q.2)) :
    IsCoupling (fourChainLaggedInit νCheckPair KBar)
      (laggedCoupledInit νCheckF KF) (laggedCoupledInit νCheckC KC) :=
  ⟨fst_fourChainLaggedInit hν hKBar, snd_fourChainLaggedInit hν hKBar⟩

/-- Fine-level trajectory projection onto `markovChainLaw ρ.fst KCheckF`. -/
theorem markovChainLaw_fourChain_map_fst (ρ : Measure ((U × U) × (U × U))) [IsFiniteMeasure ρ]
    (KCheckPair : Kernel ((U × U) × (U × U)) ((U × U) × (U × U))) [IsMarkovKernel KCheckPair]
    (KCheckF : Kernel (U × U) (U × U)) [IsMarkovKernel KCheckF]
    (hKF : ∀ z : (U × U) × (U × U), (KCheckPair z).fst = KCheckF z.1) :
    (markovChainLaw ρ KCheckPair).map (fun ω n ↦ (ω n).1) = markovChainLaw ρ.fst KCheckF := by
  simpa [Measure.fst] using
    Measure.markovChainLaw_map_comp ρ KCheckPair KCheckF measurable_fst hKF

/-- Coarse-level trajectory projection onto `markovChainLaw ρ.snd KCheckC`. -/
theorem markovChainLaw_fourChain_map_snd (ρ : Measure ((U × U) × (U × U))) [IsFiniteMeasure ρ]
    (KCheckPair : Kernel ((U × U) × (U × U)) ((U × U) × (U × U))) [IsMarkovKernel KCheckPair]
    (KCheckC : Kernel (U × U) (U × U)) [IsMarkovKernel KCheckC]
    (hKC : ∀ z : (U × U) × (U × U), (KCheckPair z).snd = KCheckC z.2) :
    (markovChainLaw ρ KCheckPair).map (fun ω n ↦ (ω n).2) = markovChainLaw ρ.snd KCheckC := by
  simpa [Measure.snd] using
    Measure.markovChainLaw_map_comp ρ KCheckPair KCheckC measurable_snd hKC

private lemma map_coord_of_map_traj {P : Measure (ℕ → (U × U) × (U × U))}
    {Q : Measure (ℕ → U × U)} {projPair : (U × U) × (U × U) → U × U}
    {projSingle : U × U → U} (hp : Measurable projPair) (hs : Measurable projSingle)
    (htraj : P.map (fun ω m ↦ projPair (ω m)) = Q) (n : ℕ) :
    P.map (fun ω ↦ projSingle (projPair (ω n))) = Q.map (fun w ↦ projSingle (w n)) := by
  have hm1 : Measurable (fun ω : ℕ → (U × U) × (U × U) ↦ fun m ↦ projPair (ω m)) :=
    measurable_pi_iff.mpr fun m ↦ hp.comp (measurable_pi_apply m)
  have hm2 : Measurable (fun w : ℕ → U × U ↦ projSingle (w n)) := hs.comp (measurable_pi_apply n)
  rw [← htraj, Measure.map_map hm2 hm1]; rfl

/-- Primary fine coordinate `(ω n).1.1` has marginal law `(KF ^ (n + 1)) ∘ₘ νF`. -/
theorem markovChainLaw_fourChainLaggedInit_map_fst_fst
    {νCheckPair : Measure ((U × U) × (U × U))} [IsFiniteMeasure νCheckPair]
    {νCheckF νCheckC : Measure (U × U)} (hνPair : IsCoupling νCheckPair νCheckF νCheckC)
    {νF : Measure U} (hνF : IsCoupling νCheckF νF νF)
    {KBar : Kernel (U × U) (U × U)} [IsMarkovKernel KBar] {KF KC : Kernel U U} [IsMarkovKernel KF]
    (hKBar : ∀ q : U × U, IsCoupling (KBar q) (KF q.1) (KC q.2))
    {KCheckPair : Kernel ((U × U) × (U × U)) ((U × U) × (U × U))} [IsMarkovKernel KCheckPair]
    {KCheckF : Kernel (U × U) (U × U)} [IsMarkovKernel KCheckF]
    (hKCheckPairF : ∀ z : (U × U) × (U × U), (KCheckPair z).fst = KCheckF z.1)
    (hKCheckF : ∀ p : U × U, IsCoupling (KCheckF p) (KF p.1) (KF p.2)) (n : ℕ) :
    (markovChainLaw (fourChainLaggedInit νCheckPair KBar) KCheckPair).map (fun ω ↦ (ω n).1.1) =
      (KF ^ (n + 1) : Kernel U U) ∘ₘ νF := by
  rw [map_coord_of_map_traj measurable_fst measurable_fst
    (markovChainLaw_fourChain_map_fst _ KCheckPair KCheckF hKCheckPairF) n,
    fst_fourChainLaggedInit hνPair hKBar, markovChainLaw_laggedCoupledInit_map_fst hνF hKCheckF]

/-- Lagged fine coordinate `(ω n).1.2` has marginal law `(KF ^ n) ∘ₘ νF`. -/
theorem markovChainLaw_fourChainLaggedInit_map_fst_snd
    {νCheckPair : Measure ((U × U) × (U × U))} [IsFiniteMeasure νCheckPair]
    {νCheckF νCheckC : Measure (U × U)} (hνPair : IsCoupling νCheckPair νCheckF νCheckC)
    {νF : Measure U} (hνF : IsCoupling νCheckF νF νF)
    {KBar : Kernel (U × U) (U × U)} [IsMarkovKernel KBar] {KF KC : Kernel U U} [IsMarkovKernel KF]
    (hKBar : ∀ q : U × U, IsCoupling (KBar q) (KF q.1) (KC q.2))
    {KCheckPair : Kernel ((U × U) × (U × U)) ((U × U) × (U × U))} [IsMarkovKernel KCheckPair]
    {KCheckF : Kernel (U × U) (U × U)} [IsMarkovKernel KCheckF]
    (hKCheckPairF : ∀ z : (U × U) × (U × U), (KCheckPair z).fst = KCheckF z.1)
    (hKCheckF : ∀ p : U × U, IsCoupling (KCheckF p) (KF p.1) (KF p.2)) (n : ℕ) :
    (markovChainLaw (fourChainLaggedInit νCheckPair KBar) KCheckPair).map (fun ω ↦ (ω n).1.2) =
      (KF ^ n : Kernel U U) ∘ₘ νF := by
  rw [map_coord_of_map_traj measurable_fst measurable_snd
    (markovChainLaw_fourChain_map_fst _ KCheckPair KCheckF hKCheckPairF) n,
    fst_fourChainLaggedInit hνPair hKBar, markovChainLaw_laggedCoupledInit_map_snd hνF hKCheckF]

/-- Primary coarse coordinate `(ω n).2.1` has marginal law `(KC ^ (n + 1)) ∘ₘ νC`. -/
theorem markovChainLaw_fourChainLaggedInit_map_snd_fst
    {νCheckPair : Measure ((U × U) × (U × U))} [IsFiniteMeasure νCheckPair]
    {νCheckF νCheckC : Measure (U × U)} (hνPair : IsCoupling νCheckPair νCheckF νCheckC)
    {νC : Measure U} (hνC : IsCoupling νCheckC νC νC)
    {KBar : Kernel (U × U) (U × U)} [IsMarkovKernel KBar] {KF KC : Kernel U U} [IsMarkovKernel KC]
    (hKBar : ∀ q : U × U, IsCoupling (KBar q) (KF q.1) (KC q.2))
    {KCheckPair : Kernel ((U × U) × (U × U)) ((U × U) × (U × U))} [IsMarkovKernel KCheckPair]
    {KCheckC : Kernel (U × U) (U × U)} [IsMarkovKernel KCheckC]
    (hKCheckPairC : ∀ z : (U × U) × (U × U), (KCheckPair z).snd = KCheckC z.2)
    (hKCheckC : ∀ p : U × U, IsCoupling (KCheckC p) (KC p.1) (KC p.2)) (n : ℕ) :
    (markovChainLaw (fourChainLaggedInit νCheckPair KBar) KCheckPair).map (fun ω ↦ (ω n).2.1) =
      (KC ^ (n + 1) : Kernel U U) ∘ₘ νC := by
  rw [map_coord_of_map_traj measurable_snd measurable_fst
    (markovChainLaw_fourChain_map_snd _ KCheckPair KCheckC hKCheckPairC) n,
    snd_fourChainLaggedInit hνPair hKBar, markovChainLaw_laggedCoupledInit_map_fst hνC hKCheckC]

/-- Lagged coarse coordinate `(ω n).2.2` has marginal law `(KC ^ n) ∘ₘ νC`. -/
theorem markovChainLaw_fourChainLaggedInit_map_snd_snd
    {νCheckPair : Measure ((U × U) × (U × U))} [IsFiniteMeasure νCheckPair]
    {νCheckF νCheckC : Measure (U × U)} (hνPair : IsCoupling νCheckPair νCheckF νCheckC)
    {νC : Measure U} (hνC : IsCoupling νCheckC νC νC)
    {KBar : Kernel (U × U) (U × U)} [IsMarkovKernel KBar] {KF KC : Kernel U U} [IsMarkovKernel KC]
    (hKBar : ∀ q : U × U, IsCoupling (KBar q) (KF q.1) (KC q.2))
    {KCheckPair : Kernel ((U × U) × (U × U)) ((U × U) × (U × U))} [IsMarkovKernel KCheckPair]
    {KCheckC : Kernel (U × U) (U × U)} [IsMarkovKernel KCheckC]
    (hKCheckPairC : ∀ z : (U × U) × (U × U), (KCheckPair z).snd = KCheckC z.2)
    (hKCheckC : ∀ p : U × U, IsCoupling (KCheckC p) (KC p.1) (KC p.2)) (n : ℕ) :
    (markovChainLaw (fourChainLaggedInit νCheckPair KBar) KCheckPair).map (fun ω ↦ (ω n).2.2) =
      (KC ^ n : Kernel U U) ∘ₘ νC := by
  rw [map_coord_of_map_traj measurable_snd measurable_snd
    (markovChainLaw_fourChain_map_snd _ KCheckPair KCheckC hKCheckPairC) n,
    snd_fourChainLaggedInit hνPair hKBar, markovChainLaw_laggedCoupledInit_map_snd hνC hKCheckC]

end FourChainInit

/-! ### 2. Theoretical Standing Assumptions `(A1)`–`(A5)` -/

section Assumptions

variable {U : Type*} [MeasurableSpace U]

/-- Standing Foster–Lyapunov drift and $\mathscr{V}$-uniform geometric ergodicity hypothesis
across discretization levels $l \ge l_*$. -/
structure AssumptionA1 (lStar : ℕ) (K : ℕ → Kernel U U) (π_lvl : ℕ → Measure U)
    (V : U → ℝ) : Prop where
  /-- $\mathscr{V} : \mathsf{U} \to [1, \infty)$ is a measurable Lyapunov function. -/
  isLyapunov : IsLyapunovFun V
  /-- For each $l \ge l_*$, $\pi_l$ is a probability measure on $\mathsf{U}$. -/
  isProb_π_lvl : ∀ l : ℕ, lStar ≤ l → IsProbabilityMeasure (π_lvl l)
  /-- For each $l \ge l_*$, $\pi_l$ is invariant under the Markov kernel $K_l$. -/
  invariant_π_lvl : ∀ l : ℕ, lStar ≤ l → (K l).Invariant (π_lvl l)
  /-- One-step integrability of $\mathscr{V}$ against $K_l(u, \cdot)$ for $l \ge l_*$. -/
  integrable_V_step : ∀ l : ℕ, lStar ≤ l → ∀ u : U, Integrable V (K l u)
  /-- Uniform Foster–Lyapunov drift $K_l(\mathscr{V})(u) \le \lambda \mathscr{V}(u) +
  b\,\mathbb{I}_{\mathsf{C}}(u)$ across $l \ge l_*$. -/
  drift : ∃ (lam b : ℝ) (CSet : Set U), 0 < lam ∧ lam < 1 ∧ 0 < b ∧ MeasurableSet CSet ∧
    ∀ l : ℕ, lStar ≤ l → ∀ u : U,
      kernelEval (K l) V u ≤ lam * V u + b * CSet.indicator (fun _ ↦ (1 : ℝ)) u
  /-- Uniform $\mathscr{V}$-weighted geometric ergodicity
  $|K_l^n(\varphi)(u) - \pi_l(\varphi)| / \mathscr{V}(u) \le C \|\varphi\|_{\mathscr{V}} \rho^n$
  for $n \ge 1$, $l \ge l_*$, and $\varphi \in \mathcal{L}_{\mathscr{V}}$. -/
  ergodic : ∃ (ρ C : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ l : ℕ, lStar ≤ l → ∀ (u : U) (φ : U → ℝ), MemLyapunovWeighted V φ →
      |kernelEval (K l ^ n) φ u - measureEval (π_lvl l) φ| / V u ≤ C * lyapunovNorm V φ * ρ ^ n

/-- Standing uniform geometric meeting-time tail hypothesis for the base-level coupled chain law
`PStar` and conditional four-chain transition laws starting from any $z \in \mathsf{U}^4$ at
levels $l \ge l_* + 1$. -/
structure AssumptionA2 (lStar : ℕ) (PStar : Measure (ℕ → U × U))
    (KCheckPair : ℕ → Kernel ((U × U) × (U × U)) ((U × U) × (U × U)))
    [∀ l, IsMarkovKernel (KCheckPair l)] : Prop where
  /-- Uniform geometric tail bounds $\mathbb{P}(\tau_{l_*} > n) \le C\rho^n$ and
  $\mathbb{P}(\tau_l > n \mid Z_{0,l,l-1} = z) \le C\rho^n$ across $n \ge 1$, $l \ge l_* + 1$,
  and $z \in \mathsf{U}^4$. -/
  geom_tails : ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ n : ℕ, 1 ≤ n → PStar.real {ω | (n : ℕ∞) <
      coupledMeetingTime (fun m ω' ↦ (ω' m).1) (fun m ω' ↦ (ω' m).2) ω} ≤ C * ρ ^ n) ∧
    (∀ (l n : ℕ), lStar + 1 ≤ l → 1 ≤ n → ∀ z : (U × U) × (U × U),
      (markovChainLaw (Measure.dirac z) (KCheckPair l)).real
        {ω | (n : ℕ∞) < coupledMeetingTime (fun m ω' ↦ (ω' m).1.1) (fun m ω' ↦ (ω' m).1.2) ω} ≤
          C * ρ ^ n)

/-- Standing uniform bounded-Lipschitz transition regularity hypothesis for the unit-time kernels
$K_l$ ($l \ge l_*$) with respect to a metric $\tilde{\mathsf{d}}$ on $\mathsf{U}$. -/
structure AssumptionA3 (lStar : ℕ) (K : ℕ → Kernel U U) (dtilde : U → U → ℝ) : Prop where
  /-- $\tilde{\mathsf{d}}$ satisfies the metric axioms on $\mathsf{U}$. -/
  isMetric : IsMetricOn dtilde
  /-- Uniform Lipschitz estimate $|K_l(\varphi)(x) - K_l(\varphi)(y)| \le
  C (\|\varphi\| \vee \|\varphi\|_{\mathrm{Lip}})\,\tilde{\mathsf{d}}(x, y)$ across $l \ge l_*$
  and $\varphi \in \mathcal{B}_b(\mathsf{U}) \cap \mathrm{Lip}_{\tilde{\mathsf{d}}}(\mathsf{U})$.
  -/
  lip_kernelEval : ∃ C : ℝ, 0 < C ∧
    ∀ l : ℕ, lStar ≤ l → ∀ φ : U → ℝ, IsBoundedLipschitz dtilde φ → ∀ x y : U,
      |kernelEval (K l) φ x - kernelEval (K l) φ y| ≤ C * blNorm dtilde φ * dtilde x y

/-- Standing weak invariant-measure approximation and one-step cross-level kernel discrepancy
hypothesis of order $\beta_1 > 0$ in the dyadic step size $\Delta_l = 2^{-l}$. -/
structure AssumptionA4 (lStar : ℕ) (K : ℕ → Kernel U U) (π_lvl : ℕ → Measure U)
    (π : Measure U) (β₁ : ℝ) : Prop where
  /-- Positive weak discretization rate $\beta_1 > 0$. -/
  β₁_pos : 0 < β₁
  /-- Uniform invariant-measure weak bias $|[\pi_l - \pi](\varphi)| \le C \|\varphi\|
  \Delta_l^{\beta_1}$ ($l \ge l_*$) and cross-level kernel error
  $|K_l(\varphi)(x) - K_{l-1}(\varphi)(x)| \le C \|\varphi\| \Delta_l^{\beta_1}$
  ($l \ge l_* + 1$) for bounded measurable $\varphi$. -/
  weak_error : ∃ C : ℝ, 0 < C ∧
    (∀ l : ℕ, lStar ≤ l → ∀ φ : U → ℝ, IsBoundedMeasurable φ →
      |measureEval (π_lvl l) φ - measureEval π φ| ≤ C * supNorm φ * dyadicStep l ^ β₁) ∧
    (∀ l : ℕ, lStar + 1 ≤ l → ∀ φ : U → ℝ, IsBoundedMeasurable φ → ∀ x : U,
      |kernelEval (K l) φ x - kernelEval (K (l - 1)) φ x| ≤ C * supNorm φ * dyadicStep l ^ β₁)

/-- Standing four-tuple closeness-ball escape and polynomial metric growth hypothesis of exponents
$\beta_2 > 0$ and $\varepsilon > 0$ across coupled increment levels $l \ge l_* + 1$. -/
structure AssumptionA5 (lStar : ℕ) (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U)))
    (dtilde : U → U → ℝ) (V : U → ℝ) (β₂ ε : ℝ) : Prop where
  /-- Positive excess moment exponent $\varepsilon > 0$. -/
  ε_pos : 0 < ε
  /-- Positive closeness-ball scaling exponent $\beta_2 > 0$. -/
  β₂_pos : 0 < β₂
  /-- Initial and one-step exit probability bounds from
  $\mathsf{B}(C, \Delta_l^{\beta_2}, \tilde{\mathsf{d}})$ bounded by
  $C \Delta_l^{\beta_2 (2 + \varepsilon)}$ for all $l \ge l_* + 1$ and $n \ge 1$. -/
  ball_escapes : ∃ C : ℝ, 0 < C ∧
    (∀ l : ℕ, lStar + 1 ≤ l →
      (PLevel l).real {ω | ω 0 ∉ fourTupleBall C (dyadicStep l ^ β₂) dtilde} ≤
        C * dyadicStep l ^ (β₂ * (2 + ε))) ∧
    (∀ (l n : ℕ), lStar + 1 ≤ l → 1 ≤ n →
      (PLevel l).real {ω | ω n ∉ fourTupleBall C (dyadicStep l ^ β₂) dtilde ∧
        ω (n - 1) ∈ fourTupleBall C (dyadicStep l ^ β₂) dtilde} ≤
          C * dyadicStep l ^ (β₂ * (2 + ε)))
  /-- Polynomial growth $\tilde{\mathsf{d}}^{4(2 + \varepsilon)} \in
  \mathcal{L}_{\mathscr{V} \otimes \mathscr{V}}$. -/
  dtilde_memLyapunov :
    MemLyapunovWeighted (tensorLyapunov V) (fun p : U × U ↦ dtilde p.1 p.2 ^ (4 * (2 + ε)))

end Assumptions

/-! ### 3. Structural Consequences of `(A1)`–`(A5)` -/

section StructuralConsequences

variable {U : Type*} [MeasurableSpace U]

private lemma measurable_of_isLyapunovFun {V : U → ℝ} (hV : IsLyapunovFun V) : Measurable V :=
  (isLyapunovFun_iff.mp hV).1

private lemma measureReal_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : Set Ω) : μ.real S ≤ 1 := by
  calc μ.real S ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ S)
    _ = 1 := by simp [Measure.real]

private lemma kernel_comp_dirac (κ : Kernel U U) (u : U) : (κ ∘ₘ Measure.dirac u) = κ u := by
  ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' u (κ.measurable_coe hs)]

private lemma integrable_dirac_of_measurable {f : U → ℝ} (hf : Measurable f) (u : U) :
    Integrable f (Measure.dirac u) := by
  rw [← Measure.map_dirac' (f := fun _ : Unit ↦ u) measurable_const (),
    integrable_map_measure hf.aestronglyMeasurable measurable_const.aemeasurable]
  exact integrable_const (f u)

private lemma integral_dirac_of_measurable {f : U → ℝ} (hf : Measurable f) (u : U) :
    ∫ w, f w ∂(Measure.dirac u) = f u := by
  rw [← Measure.map_dirac' (f := fun _ : Unit ↦ u) measurable_const (),
    integral_map measurable_const.aemeasurable hf.aestronglyMeasurable]
  simp

/-- Joint measurability of $\tilde{\mathsf{d}}$ on $\mathsf{U} \times \mathsf{U}$ from
nonnegativity and measurability of $\tilde{\mathsf{d}}^{4(2 + \varepsilon)}$ ($\varepsilon > 0$).
-/
theorem measurable_uncurry_of_dtilde_memLyapunov {dtilde : U → U → ℝ} {V : U → ℝ} {ε : ℝ}
    (hd : IsMetricOn dtilde) (hε : 0 < ε)
    (hmem : MemLyapunovWeighted (tensorLyapunov V)
      (fun p : U × U ↦ dtilde p.1 p.2 ^ (4 * (2 + ε)))) :
    Measurable (Function.uncurry dtilde) := by
  have hq : (4 * (2 + ε) : ℝ) ≠ 0 := by positivity
  have heq : Function.uncurry dtilde =
      fun p : U × U ↦ (dtilde p.1 p.2 ^ (4 * (2 + ε))) ^ ((4 * (2 + ε))⁻¹ : ℝ) :=
    funext fun p ↦ (Real.rpow_rpow_inv (hd.nonneg p.1 p.2) hq).symm
  rw [heq]; exact (memLyapunovWeighted_iff.mp hmem).1.pow_const _

/-- Under `AssumptionA3` and `AssumptionA5`, $\tilde{\mathsf{d}}$ is jointly measurable on
$\mathsf{U} \times \mathsf{U}$. -/
theorem measurable_uncurry_of_assumptionA3_A5 {lStar : ℕ} {K : ℕ → Kernel U U}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} {dtilde : U → U → ℝ} {V : U → ℝ} {β₂ ε : ℝ}
    (hA3 : AssumptionA3 lStar K dtilde) (hA5 : AssumptionA5 lStar PLevel dtilde V β₂ ε) :
    Measurable (Function.uncurry dtilde) :=
  measurable_uncurry_of_dtilde_memLyapunov hA3.isMetric hA5.ε_pos hA5.dtilde_memLyapunov

private lemma integrable_and_integral_comp_V_le_of_drift {K : Kernel U U}
    {V : U → ℝ} (hV : IsLyapunovFun V) (hstep : ∀ u : U, Integrable V (K u))
    {lam b : ℝ} (hdrift : ∀ u : U, kernelEval K V u ≤ lam * V u + b)
    {μ : Measure U} [IsProbabilityMeasure μ] (hμ : Integrable V μ) :
    Integrable V (K ∘ₘ μ) ∧ ∫ w, V w ∂(K ∘ₘ μ) ≤ lam * (∫ u, V u ∂μ) + b := by
  have hmV : Measurable V := measurable_of_isLyapunovFun hV
  have hbind : K ∘ₘ μ = μ.bind K := rfl
  have hm_kV : Measurable (fun u : U ↦ ∫ w, V w ∂(K u)) :=
    (hmV.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hnorm_eq : (fun u : U ↦ ∫ w, ‖V w‖ ∂(K u)) = fun u : U ↦ ∫ w, V w ∂(K u) :=
    funext fun u ↦
      integral_congr_ae (Eventually.of_forall fun w ↦ Real.norm_of_nonneg (hV.nonneg w))
  have hint_kV : Integrable (fun u : U ↦ ∫ w, ‖V w‖ ∂(K u)) μ := by
    rw [hnorm_eq]
    refine ((hμ.const_mul lam).add (integrable_const b)).mono' hm_kV.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg hV.nonneg), ← kernelEval_apply]; exact hdrift u
  have hint_bind : Integrable V (μ.bind K) :=
    (Measure.integrable_bind_iff K.measurable hmV.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hstep, hint_kV⟩
  refine ⟨by rwa [hbind], ?_⟩
  rw [hbind, Measure.integral_bind K.measurable.aemeasurable hint_bind]
  have hint_inner : Integrable (fun u : U ↦ ∫ w, V w ∂(K u)) μ := by rwa [← hnorm_eq]
  calc ∫ u, (∫ w, V w ∂(K u)) ∂μ
      ≤ ∫ u, (lam * V u + b) ∂μ := integral_mono hint_inner
          ((hμ.const_mul lam).add (integrable_const b)) fun u ↦ by
            rw [← kernelEval_apply]; exact hdrift u
    _ = lam * (∫ u, V u ∂μ) + b := by
        rw [integral_add (hμ.const_mul lam) (integrable_const b), integral_const_mul]; simp

private lemma geom_sum_le_inv_one_sub {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, lam ^ j ≤ (1 - lam)⁻¹ := by
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  suffices hmul : (1 - lam) * (∑ j ∈ Finset.range n, lam ^ j) ≤ 1 by
    calc ∑ j ∈ Finset.range n, lam ^ j
        = (1 - lam)⁻¹ * ((1 - lam) * ∑ j ∈ Finset.range n, lam ^ j) := by field_simp [h1.ne']
      _ ≤ (1 - lam)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1.le)
      _ = (1 - lam)⁻¹ := mul_one _
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hdist : ∑ j ∈ Finset.range k, lam ^ (j + 1) = lam * ∑ j ∈ Finset.range k, lam ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' lam j
    rw [hdist]; nlinarith

private lemma integrable_and_integral_pow_comp_V_le_of_drift {K : Kernel U U} [IsMarkovKernel K]
    {V : U → ℝ} (hV : IsLyapunovFun V) (hstep : ∀ u : U, Integrable V (K u))
    {lam b : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hb0 : 0 ≤ b)
    (hdrift : ∀ u : U, kernelEval K V u ≤ lam * V u + b)
    {μ : Measure U} [IsProbabilityMeasure μ] (hμ : Integrable V μ) (n : ℕ) :
    Integrable V ((K ^ n : Kernel U U) ∘ₘ μ) ∧
      ∫ w, V w ∂((K ^ n : Kernel U U) ∘ₘ μ) ≤ lam ^ n * (∫ u, V u ∂μ) + b / (1 - lam) := by
  suffices hsum : Integrable V ((K ^ n : Kernel U U) ∘ₘ μ) ∧
      ∫ w, V w ∂((K ^ n : Kernel U U) ∘ₘ μ) ≤
        lam ^ n * (∫ u, V u ∂μ) + b * (∑ j ∈ Finset.range n, lam ^ j) by
    refine ⟨hsum.1, hsum.2.trans ?_⟩
    have hmul : b * (∑ j ∈ Finset.range n, lam ^ j) ≤ b / (1 - lam) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hlam0 hlam1 n) hb0
    linarith
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp]; exact ⟨hμ, by simp⟩
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
    have hnext := integrable_and_integral_comp_V_le_of_drift hV hstep hdrift ih.1
    refine ⟨hnext.1, ?_⟩
    have hdist : lam * (∑ j ∈ Finset.range n, lam ^ j) = ∑ j ∈ Finset.range n, lam ^ (j + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' lam j).symm
    calc ∫ w, V w ∂(K ∘ₘ ((K ^ n : Kernel U U) ∘ₘ μ))
        ≤ lam * (∫ w, V w ∂((K ^ n : Kernel U U) ∘ₘ μ)) + b := hnext.2
      _ ≤ lam * (lam ^ n * (∫ u, V u ∂μ) + b * (∑ j ∈ Finset.range n, lam ^ j)) + b := by
          nlinarith
      _ = lam ^ (1 + n) * (∫ u, V u ∂μ) + b * (∑ j ∈ Finset.range (1 + n), lam ^ j) := by
          rw [Nat.add_comm 1 n, Finset.sum_range_succ', pow_zero, pow_succ', ← hdist]; ring

/-- Iterated Foster–Lyapunov moment bound for any initial probability measure $\mu$ with
$\mu(\mathscr{V}) < \infty$ under `AssumptionA1`. -/
theorem AssumptionA1.integrable_and_integral_pow_comp_V_le {lStar : ℕ} {K : ℕ → Kernel U U}
    [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U} {V : U → ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) :
    ∃ (lam b : ℝ), 0 < lam ∧ lam < 1 ∧ 0 < b ∧
      ∀ l : ℕ, lStar ≤ l → ∀ (μ : Measure U) [IsProbabilityMeasure μ], Integrable V μ →
        ∀ n : ℕ, Integrable V ((K l ^ n : Kernel U U) ∘ₘ μ) ∧
          ∫ w, V w ∂((K l ^ n : Kernel U U) ∘ₘ μ) ≤ lam ^ n * (∫ u, V u ∂μ) + b / (1 - lam) ∧
          lam ^ n * (∫ u, V u ∂μ) + b / (1 - lam) ≤ (∫ u, V u ∂μ) + b / (1 - lam) := by
  rcases hA1.drift with ⟨lam, b, CSet, hlam0, hlam1, hb0, _, hdrift⟩
  refine ⟨lam, b, hlam0, hlam1, hb0, fun l hl μ _ hμ n ↦ ?_⟩
  have hdrift' : ∀ u : U, kernelEval (K l) V u ≤ lam * V u + b := fun u ↦ by
    refine (hdrift l hl u).trans ?_
    have hind : CSet.indicator (fun _ ↦ (1 : ℝ)) u ≤ 1 := by by_cases hu : u ∈ CSet <;> simp [hu]
    nlinarith
  have hmain := integrable_and_integral_pow_comp_V_le_of_drift hA1.isLyapunov
    (hA1.integrable_V_step l hl) hlam0.le hlam1 hb0.le hdrift' hμ n
  have hV_nn : 0 ≤ ∫ u, V u ∂μ := integral_nonneg hA1.isLyapunov.nonneg
  have hpow_le : lam ^ n ≤ 1 := pow_le_one₀ hlam0.le hlam1.le
  exact ⟨hmain.1, hmain.2, by nlinarith⟩

/-- Pointwise iterated Foster–Lyapunov drift bound under `AssumptionA1`: for all $l \ge l_*$,
$n \in \mathbb{N}$, and $u \in \mathsf{U}$, $\mathscr{V}$ is integrable under $(K_l^n)(u, \cdot)$
and $K_l^n(\mathscr{V})(u) \le \lambda^n \mathscr{V}(u) + b / (1 - \lambda) \le
\mathscr{V}(u) + b / (1 - \lambda)$. -/
theorem AssumptionA1.integrable_and_kernelEval_pow_V_le {lStar : ℕ} {K : ℕ → Kernel U U}
    [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U} {V : U → ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) :
    ∃ (lam b : ℝ), 0 < lam ∧ lam < 1 ∧ 0 < b ∧
      ∀ l : ℕ, lStar ≤ l → ∀ (n : ℕ) (u : U),
        Integrable V ((K l ^ n) u) ∧
          kernelEval (K l ^ n) V u ≤ lam ^ n * V u + b / (1 - lam) ∧
          lam ^ n * V u + b / (1 - lam) ≤ V u + b / (1 - lam) := by
  obtain ⟨lam, b, hlam0, hlam1, hb0, hcomp⟩ := hA1.integrable_and_integral_pow_comp_V_le
  have hmV : Measurable V := measurable_of_isLyapunovFun hA1.isLyapunov
  refine ⟨lam, b, hlam0, hlam1, hb0, fun l hl n u ↦ ?_⟩
  have h := hcomp l hl (Measure.dirac u) (integrable_dirac_of_measurable hmV u) n
  rw [kernel_comp_dirac (K l ^ n) u, integral_dirac_of_measurable hmV u] at h
  simpa [kernelEval_apply] using h

/-- Under `AssumptionA1`, $\mathscr{V}$ is integrable under every $\pi_l$ ($l \ge l_*$). -/
theorem AssumptionA1.integrable_V_π_lvl {lStar : ℕ} {K : ℕ → Kernel U U}
    [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U} {V : U → ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) {l : ℕ} (hl : lStar ≤ l) :
    Integrable V (π_lvl l) := by
  have hmV : Measurable V := measurable_of_isLyapunovFun hA1.isLyapunov
  have _ : IsProbabilityMeasure (π_lvl l) := hA1.isProb_π_lvl l hl
  have hne : Nonempty U := nonempty_of_isProbabilityMeasure (π_lvl l)
  let u₀ : U := Classical.choice hne
  rcases hA1.ergodic with ⟨ρ, C, hρ0, _, hC0, herg⟩
  let φ_trunc : ℕ → U → ℝ := fun M w ↦ min (V w) (M : ℝ)
  have hφ_nn : ∀ M w, 0 ≤ φ_trunc M w := fun M w ↦ le_min (hA1.isLyapunov.nonneg w) M.cast_nonneg
  have hφ_bdd : ∀ M, IsBoundedMeasurable (φ_trunc M) := fun M ↦
    isBoundedMeasurable_iff.mpr ⟨hmV.min measurable_const, M, fun w ↦ by
      rw [abs_of_nonneg (hφ_nn M w)]; exact min_le_right _ _⟩
  have hφ_lyap : ∀ M, MemLyapunovWeighted V (φ_trunc M) ∧ lyapunovNorm V (φ_trunc M) ≤ 1 := by
    intro M
    refine ⟨memLyapunovWeighted_iff.mpr ⟨(hφ_bdd M).measurable, 1, zero_le_one, fun w ↦ ?_⟩, ?_⟩
    · rw [abs_of_nonneg (hφ_nn M w), one_mul]; exact min_le_left _ _
    · rw [lyapunovNorm_def]; refine ciSup_le fun w ↦ (div_le_iff₀ (hA1.isLyapunov.pos w)).mpr ?_
      rw [abs_of_nonneg (hφ_nn M w), one_mul]; exact min_le_left _ _
  let B : ℝ := kernelEval (K l) V u₀ + C * ρ * V u₀
  have hB_le : ∀ M : ℕ, ∫ w, φ_trunc M w ∂(π_lvl l) ≤ B := by
    intro M
    have h1 := herg 1 le_rfl l hl u₀ (φ_trunc M) (hφ_lyap M).1
    rw [div_le_iff₀ (hA1.isLyapunov.pos u₀), pow_one, pow_one] at h1
    have hV0 : 0 ≤ V u₀ := hA1.isLyapunov.nonneg u₀
    have hnorm_le : C * lyapunovNorm V (φ_trunc M) * ρ * V u₀ ≤ C * ρ * V u₀ := by
      calc C * lyapunovNorm V (φ_trunc M) * ρ * V u₀
          = lyapunovNorm V (φ_trunc M) * (C * ρ * V u₀) := by ring
        _ ≤ 1 * (C * ρ * V u₀) := mul_le_mul_of_nonneg_right (hφ_lyap M).2 (by positivity)
        _ = C * ρ * V u₀ := one_mul _
    have hk_le : kernelEval (K l) (φ_trunc M) u₀ ≤ kernelEval (K l) V u₀ := by
      rw [kernelEval_apply, kernelEval_apply]
      exact integral_mono ((hφ_bdd M).integrable (K l u₀)) (hA1.integrable_V_step l hl u₀)
        fun w ↦ min_le_left _ _
    have habs := neg_le_of_abs_le h1
    rw [measureEval_apply] at habs; linarith
  have hmono : Monotone (fun M : ℕ ↦ fun w : U ↦ ENNReal.ofReal (φ_trunc M w)) :=
    fun _ _ hle _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hle))
  have hsup : (fun w : U ↦ ENNReal.ofReal (V w)) =
      fun w : U ↦ ⨆ M : ℕ, ENNReal.ofReal (φ_trunc M w) := by
    ext w; refine le_antisymm ?_ (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨M, hM⟩ := exists_nat_ge (V w)
    exact le_iSup_of_le M (by simp [φ_trunc, min_eq_left hM])
  have hlint : ∫⁻ w, ENNReal.ofReal (V w) ∂(π_lvl l) < ⊤ := by
    rw [hsup, lintegral_iSup (fun M ↦ (hφ_bdd M).measurable.ennreal_ofReal) hmono]
    refine lt_of_le_of_lt (b := ENNReal.ofReal B) (iSup_le fun M ↦ ?_) ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal ((hφ_bdd M).integrable (π_lvl l))
      (Eventually.of_forall (hφ_nn M))]
    exact ENNReal.ofReal_le_ofReal (hB_le M)
  refine ⟨hmV.aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hA1.isLyapunov.nonneg _)] using hlint

private lemma markovChainLaw_real_le_of_dirac_le {α : Type*} [MeasurableSpace α]
    (ρ_init : Measure α) [IsProbabilityMeasure ρ_init] (κ : Kernel α α) [IsMarkovKernel κ]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) {B : ℝ}
    (hdirac : ∀ z : α, (markovChainLaw (Measure.dirac z) κ).real A ≤ B) :
    (markovChainLaw ρ_init κ).real A ≤ B := by
  rw [Measure.markovChainLaw_eq_comp ρ_init κ,
    Measure.bind_apply_real κ.markovChainKernel.measurable.aemeasurable hA
      (Eventually.of_forall fun z ↦ measure_ne_top _ A)]
  have hm_real : Measurable (fun z : α ↦ (κ.markovChainKernel z).real A) :=
    ENNReal.measurable_toReal.comp (κ.markovChainKernel.measurable_coe hA)
  have hint : Integrable (fun z : α ↦ (κ.markovChainKernel z).real A) ρ_init :=
    Integrable.of_bound hm_real.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one A)
  calc ∫ z, (κ.markovChainKernel z).real A ∂ρ_init
      ≤ ∫ _, B ∂ρ_init := integral_mono hint (integrable_const B) fun z ↦ by
          rw [Kernel.markovChainKernel_apply]; exact hdirac z
    _ = B := by simp

/-- Propagation of `AssumptionA2` to unconditional geometric tail bounds for the fine meeting time
$\tau_l$, coarse meeting time $\tau_{l-1}$, and joint meeting time $\tau_l \vee \tau_{l-1}$ under
`PLevel l` across all coupled increment levels $l \ge l_* + 1$. -/
theorem AssumptionA2.unconditional_fine_and_coarse_tails [MeasurableEq U] {lStar : ℕ}
    {PStar : Measure (ℕ → U × U)} {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))}
    {νCheck : ℕ → Measure (U × U)} [∀ s, IsProbabilityMeasure (νCheck s)]
    {K : ℕ → Kernel U U} [∀ s, IsMarkovKernel (K s)]
    {KCheck : ℕ → Kernel (U × U) (U × U)} [∀ s, IsMarkovKernel (KCheck s)]
    {νCheckPair : ℕ → Measure ((U × U) × (U × U))} [∀ l, IsProbabilityMeasure (νCheckPair l)]
    {KBar : ℕ → Kernel (U × U) (U × U)} [∀ l, IsMarkovKernel (KBar l)]
    {KCheckPair : ℕ → Kernel ((U × U) × (U × U)) ((U × U) × (U × U))}
    [∀ l, IsMarkovKernel (KCheckPair l)]
    (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l : ℕ, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hνPair : ∀ l : ℕ, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l : ℕ, lStar + 1 ≤ l → ∀ q : U × U,
      IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheckPair : ∀ l : ℕ, lStar + 1 ≤ l → ∀ z : (U × U) × (U × U),
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2)) :
    ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (l n : ℕ), lStar + 1 ≤ l → 1 ≤ n →
        (PLevel l).real {ω | (n : ℕ∞) <
          coupledMeetingTime (fun m ω' ↦ (ω' m).1.1) (fun m ω' ↦ (ω' m).1.2) ω} ≤ C * ρ ^ n ∧
        (PLevel l).real {ω | (n : ℕ∞) <
          coupledMeetingTime (fun m ω' ↦ (ω' m).2.1) (fun m ω' ↦ (ω' m).2.2) ω} ≤ C * ρ ^ n ∧
        (PLevel l).real {ω | (n : ℕ∞) <
          max (coupledMeetingTime (fun m ω' ↦ (ω' m).1.1) (fun m ω' ↦ (ω' m).1.2) ω)
            (coupledMeetingTime (fun m ω' ↦ (ω' m).2.1) (fun m ω' ↦ (ω' m).2.2) ω)} ≤
            2 * C * ρ ^ n := by
  rcases hA2.geom_tails with ⟨C, ρ, hC, hρ0, hρ1, hStar, hCond⟩
  refine ⟨C, ρ, hC, hρ0, hρ1, fun l n hl hn ↦ ?_⟩
  let AF : Set (ℕ → (U × U) × (U × U)) :=
    {ω | (n : ℕ∞) < coupledMeetingTime (fun m ω' ↦ (ω' m).1.1) (fun m ω' ↦ (ω' m).1.2) ω}
  let AC : Set (ℕ → (U × U) × (U × U)) :=
    {ω | (n : ℕ∞) < coupledMeetingTime (fun m ω' ↦ (ω' m).2.1) (fun m ω' ↦ (ω' m).2.2) ω}
  have hAF_meas : MeasurableSet AF :=
    measurableSet_natCast_lt_coupledMeetingTime (measurable_coupledMeetingTime
      (fun m ↦ measurable_fst.comp (measurable_fst.comp (measurable_pi_apply m)))
      (fun m ↦ measurable_snd.comp (measurable_fst.comp (measurable_pi_apply m)))) n
  have hfine : (PLevel l).real AF ≤ C * ρ ^ n := by
    rw [hPLevel l hl]
    exact markovChainLaw_real_le_of_dirac_le _ (KCheckPair l) hAF_meas (hCond l n hl hn)
  let Apair : Set (ℕ → U × U) :=
    {w | (n : ℕ∞) < coupledMeetingTime (fun m w' ↦ (w' m).1) (fun m w' ↦ (w' m).2) w}
  have hApair_meas : MeasurableSet Apair :=
    measurableSet_natCast_lt_coupledMeetingTime (measurable_coupledMeetingTime
      (fun m ↦ measurable_fst.comp (measurable_pi_apply m))
      (fun m ↦ measurable_snd.comp (measurable_pi_apply m))) n
  have hm_snd : Measurable (fun ω : ℕ → (U × U) × (U × U) ↦ fun m ↦ (ω m).2) :=
    measurable_pi_iff.mpr fun m ↦ measurable_snd.comp (measurable_pi_apply m)
  have hcoarse : (PLevel l).real AC ≤ C * ρ ^ n := by
    change (PLevel l).real ((fun ω m ↦ (ω m).2) ⁻¹' Apair) ≤ C * ρ ^ n
    rw [hPLevel l hl, ← map_measureReal_apply hm_snd hApair_meas,
      markovChainLaw_fourChain_map_snd _ (KCheckPair l) (KCheck (l - 1))
        (fun z ↦ (hKCheckPair l hl z).snd_eq), snd_fourChainLaggedInit (hνPair l hl) (hKBar l hl)]
    by_cases hbase : l = lStar + 1
    · subst hbase; simpa [← hPStar] using hStar n hn
    · have hl2 : lStar + 1 ≤ l - 1 := by omega
      refine markovChainLaw_real_le_of_dirac_le _ (KCheck (l - 1)) hApair_meas fun p ↦ ?_
      have hm_fst : Measurable (fun ω : ℕ → (U × U) × (U × U) ↦ fun m ↦ (ω m).1) :=
        measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m)
      have hproj1 : (markovChainLaw (Measure.dirac (p, p)) (KCheckPair (l - 1))).map
          (fun ω m ↦ (ω m).1) = markovChainLaw (Measure.dirac p) (KCheck (l - 1)) := by
        rw [markovChainLaw_fourChain_map_fst _ (KCheckPair (l - 1)) (KCheck (l - 1))
          (fun z ↦ (hKCheckPair (l - 1) hl2 z).fst_eq), Measure.fst,
          Measure.map_dirac' measurable_fst (p, p)]
      rw [← hproj1, map_measureReal_apply hm_fst hApair_meas]
      exact hCond (l - 1) n hl2 hn (p, p)
  refine ⟨hfine, hcoarse, ?_⟩
  have _ : IsProbabilityMeasure (PLevel l) := by rw [hPLevel l hl]; infer_instance
  have hunion : {ω : ℕ → (U × U) × (U × U) | (n : ℕ∞) <
      max (coupledMeetingTime (fun m ω' ↦ (ω' m).1.1) (fun m ω' ↦ (ω' m).1.2) ω)
        (coupledMeetingTime (fun m ω' ↦ (ω' m).2.1) (fun m ω' ↦ (ω' m).2.2) ω)} = AF ∪ AC := by
    ext ω; simp [AF, AC, lt_max_iff]
  rw [hunion]; linarith [measureReal_union_le (μ := PLevel l) AF AC]

/-- Combined cross-level Lipschitz–discretization estimate under `AssumptionA3` and
`AssumptionA4`. -/
theorem kernelEval_cross_level_lip_sub_le {lStar : ℕ} {K : ℕ → Kernel U U}
    {π_lvl : ℕ → Measure U} {π : Measure U} {dtilde : U → U → ℝ} {β₁ : ℝ}
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁) :
    ∃ (C₃ C₄ : ℝ), 0 < C₃ ∧ 0 < C₄ ∧
      ∀ l : ℕ, lStar + 1 ≤ l → ∀ φ : U → ℝ, IsBoundedLipschitz dtilde φ → ∀ x y : U,
        |kernelEval (K l) φ x - kernelEval (K (l - 1)) φ y| ≤
          C₃ * blNorm dtilde φ * dtilde x y + C₄ * supNorm φ * dyadicStep l ^ β₁ := by
  rcases hA3.lip_kernelEval with ⟨C₃, hC₃, hlip⟩
  rcases hA4.weak_error with ⟨C₄, hC₄, _, hdisc⟩
  refine ⟨C₃, C₄, hC₃, hC₄, fun l hl φ hφ x y ↦ ?_⟩
  have h1 := hlip l (by omega) φ hφ x y
  have h2 := hdisc l hl φ (isBoundedLipschitz_iff.mp hφ).1 y
  calc |kernelEval (K l) φ x - kernelEval (K (l - 1)) φ y|
      = |(kernelEval (K l) φ x - kernelEval (K l) φ y) +
          (kernelEval (K l) φ y - kernelEval (K (l - 1)) φ y)| := by ring_nf
    _ ≤ |kernelEval (K l) φ x - kernelEval (K l) φ y| +
          |kernelEval (K l) φ y - kernelEval (K (l - 1)) φ y| := abs_add_le _ _
    _ ≤ C₃ * blNorm dtilde φ * dtilde x y + C₄ * supNorm φ * dyadicStep l ^ β₁ := add_le_add h1 h2

end StructuralConsequences

/-! ### 4. Closeness-Ball Complement and Cross-Level $(2 + \varepsilon)$-Moment Bounds -/

section AppendixLemma

variable {U : Type*} [MeasurableSpace U]

private lemma setIntegral_le_sqrt_integral_sq_mul_sqrt_measureReal {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf_int : Integrable f μ) (hf2_int : Integrable (fun ω ↦ f ω ^ 2) μ) {S : Set Ω} :
    ∫ ω in S, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (μ.real S) := by
  let a : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  let b : ℝ := Real.sqrt (μ.real S)
  change ∫ ω in S, f ω ∂μ ≤ a * b
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))
  have hb_sq : b ^ 2 = μ.real S := Real.sq_sqrt measureReal_nonneg
  rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
  · have hμS0 : μ S = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ S)).mp (by nlinarith)
    rw [Measure.restrict_eq_zero.mpr hμS0, integral_zero_measure, ← hb0, mul_zero]
  · rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have hae0 : (fun ω ↦ f ω ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg (f ω))
          hf2_int).mp (by nlinarith)
      have hf_ae0 : f =ᵐ[μ.restrict S] (fun _ ↦ (0 : ℝ)) :=
        ae_restrict_of_ae (hae0.mono fun _ hω ↦ sq_eq_zero_iff.mp hω)
      rw [integral_congr_ae hf_ae0, ← ha0]; simp
    · have hpt : ∀ ω : Ω, f ω ≤ (b / (2 * a)) * f ω ^ 2 + a / (2 * b) := fun ω ↦ by
        rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * a * b)]
        have hcalc : (2 * a * b) * ((b / (2 * a)) * f ω ^ 2 + a / (2 * b)) -
            (2 * a * b) * f ω = (b * f ω - a) ^ 2 := by field_simp [ha_pos.ne', hb_pos.ne']; ring
        linarith [sq_nonneg (b * f ω - a)]
      calc ∫ ω in S, f ω ∂μ
          ≤ ∫ ω in S, ((b / (2 * a)) * f ω ^ 2 + a / (2 * b)) ∂μ := integral_mono
              hf_int.integrableOn ((hf2_int.integrableOn.const_mul _).add integrableOn_const) hpt
        _ = (b / (2 * a)) * (∫ ω in S, f ω ^ 2 ∂μ) + (a / (2 * b)) * μ.real S := by
            rw [integral_add (hf2_int.integrableOn.const_mul _) integrableOn_const,
              integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real S)]
        _ ≤ (b / (2 * a)) * (∫ ω, f ω ^ 2 ∂μ) + (a / (2 * b)) * μ.real S := by
            have hle_int := setIntegral_le_integral (s := S) hf2_int
              (Eventually.of_forall fun ω ↦ sq_nonneg (f ω))
            have hcoef_nn : 0 ≤ b / (2 * a) := by positivity
            nlinarith
        _ = a * b := by rw [← ha_sq, ← hb_sq]; field_simp [ha_pos.ne', hb_pos.ne']; ring

private lemma ball_compl_linear_bound {lStar : ℕ}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} [∀ l, IsFiniteMeasure (PLevel l)]
    {dtilde : U → U → ℝ} {β₂ ε C₀ : ℝ}
    (hinit : ∀ l : ℕ, lStar + 1 ≤ l →
      (PLevel l).real {ω | ω 0 ∉ fourTupleBall C₀ (dyadicStep l ^ β₂) dtilde} ≤
        C₀ * dyadicStep l ^ (β₂ * (2 + ε)))
    (hstep : ∀ (l n : ℕ), lStar + 1 ≤ l → 1 ≤ n →
      (PLevel l).real {ω | ω n ∉ fourTupleBall C₀ (dyadicStep l ^ β₂) dtilde ∧
        ω (n - 1) ∈ fourTupleBall C₀ (dyadicStep l ^ β₂) dtilde} ≤
          C₀ * dyadicStep l ^ (β₂ * (2 + ε)))
    {l : ℕ} (hl : lStar + 1 ≤ l) (n : ℕ) :
    (PLevel l).real {ω | ω n ∉ fourTupleBall C₀ (dyadicStep l ^ β₂) dtilde} ≤
      C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) := by
  let B₀ := fourTupleBall C₀ (dyadicStep l ^ β₂) dtilde
  induction n with
  | zero => simpa [B₀] using hinit l hl
  | succ n ih =>
    have hsub : {ω : ℕ → (U × U) × (U × U) | ω (n + 1) ∉ B₀} ⊆
        {ω | ω (n + 1) ∉ B₀ ∧ ω ((n + 1) - 1) ∈ B₀} ∪ {ω | ω n ∉ B₀} := by
      intro ω hω; by_cases hprev : ω n ∈ B₀
      · exact Or.inl ⟨hω, hprev⟩
      · exact Or.inr hprev
    calc (PLevel l).real {ω | ω (n + 1) ∉ B₀}
        ≤ (PLevel l).real {ω | ω (n + 1) ∉ B₀ ∧ ω ((n + 1) - 1) ∈ B₀} +
            (PLevel l).real {ω | ω n ∉ B₀} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ C₀ * dyadicStep l ^ (β₂ * (2 + ε)) + C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) :=
          add_le_add (hstep l (n + 1) hl (by omega)) ih
      _ = C₀ * ((n + 1 : ℕ) + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) := by push_cast; ring

private lemma pair_rpow_integrable_and_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {dtilde : U → U → ℝ} (hd : IsMetricOn dtilde)
    {V : U → ℝ} (hV : IsLyapunovFun V) {β₂ ε M_d1 M_V C₀ : ℝ}
    (hε : 0 < ε) (hβ₂ : 0 < β₂) (hMd1 : 0 < M_d1) (hC₀ : 0 < C₀)
    (hd_lyap : ∀ p : U × U, dtilde p.1 p.2 ^ (4 * (2 + ε)) ≤ M_d1 * (V p.1 * V p.2))
    (hd_meas : Measurable (Function.uncurry dtilde))
    {X Y : Ω → U} (hX : Measurable X) (hY : Measurable Y)
    (hXV : Integrable (fun ω ↦ V (X ω)) μ) (hYV : Integrable (fun ω ↦ V (Y ω)) μ)
    (hXV_le : ∫ ω, V (X ω) ∂μ ≤ M_V) (hYV_le : ∫ ω, V (Y ω) ∂μ ≤ M_V)
    {S : Set Ω} (hS_meas : MeasurableSet S) {l n : ℕ}
    (hS_on : ∀ ω ∈ S, dtilde (X ω) (Y ω) ≤ C₀ * dyadicStep l ^ β₂)
    (hSc_prob : μ.real Sᶜ ≤ C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε))) :
    Integrable (fun ω ↦ dtilde (X ω) (Y ω) ^ (2 + ε)) μ ∧
      ∫ ω, dtilde (X ω) (Y ω) ^ (2 + ε) ∂μ ≤
        (C₀ ^ (2 + ε) + Real.sqrt (Real.sqrt M_d1 * M_V) * Real.sqrt C₀) *
          (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
  let g : Ω → ℝ := fun ω ↦ dtilde (X ω) (Y ω) ^ (2 + ε)
  have hg_meas : Measurable g := (hd_meas.comp (hX.prodMk hY)).pow_const (2 + ε)
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ Real.rpow_nonneg (hd.nonneg _ _) _
  have hg2_dom : ∀ ω, g ω ^ 2 ≤ Real.sqrt M_d1 * ((V (X ω) + V (Y ω)) / 2) := fun ω ↦ by
    have hd_nn : 0 ≤ dtilde (X ω) (Y ω) := hd.nonneg (X ω) (Y ω)
    have hsq_eq : g ω ^ 2 = Real.sqrt (dtilde (X ω) (Y ω) ^ (4 * (2 + ε))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_nn,
        show 4 * (2 + ε) * (1 / 2 : ℝ) = (2 + ε) * 2 by ring, Real.rpow_mul hd_nn (2 + ε) 2]
      exact (Real.rpow_natCast (g ω) 2).symm
    rw [hsq_eq]
    calc Real.sqrt (dtilde (X ω) (Y ω) ^ (4 * (2 + ε)))
        ≤ Real.sqrt (M_d1 * (V (X ω) * V (Y ω))) := Real.sqrt_le_sqrt (hd_lyap (X ω, Y ω))
      _ = Real.sqrt M_d1 * (Real.sqrt (V (X ω)) * Real.sqrt (V (Y ω))) := by
          rw [Real.sqrt_mul hMd1.le, Real.sqrt_mul (hV.nonneg (X ω))]
      _ ≤ Real.sqrt M_d1 * ((V (X ω) + V (Y ω)) / 2) :=
          mul_le_mul_of_nonneg_left (by
            linarith [sq_nonneg (Real.sqrt (V (X ω)) - Real.sqrt (V (Y ω))),
              Real.sq_sqrt (hV.nonneg (X ω)), Real.sq_sqrt (hV.nonneg (Y ω))])
            (Real.sqrt_nonneg M_d1)
  have hdom_int : Integrable (fun ω ↦ Real.sqrt M_d1 * ((V (X ω) + V (Y ω)) / 2)) μ :=
    ((hXV.add hYV).div_const 2).const_mul (Real.sqrt M_d1)
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) μ :=
    hdom_int.mono' (hg_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg (g ω))]; exact hg2_dom ω)
  have hg_int : Integrable g μ :=
    (hg2_int.add (integrable_const 1)).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hg_nn ω)]; change g ω ≤ g ω ^ 2 + 1
        nlinarith [sq_nonneg (g ω - 1 / 2)])
  refine ⟨hg_int, ?_⟩
  have hg2_int_le : ∫ ω, g ω ^ 2 ∂μ ≤ Real.sqrt M_d1 * M_V := by
    calc ∫ ω, g ω ^ 2 ∂μ
        ≤ ∫ ω, Real.sqrt M_d1 * ((V (X ω) + V (Y ω)) / 2) ∂μ :=
          integral_mono hg2_int hdom_int hg2_dom
      _ = Real.sqrt M_d1 * (((∫ ω, V (X ω) ∂μ) + (∫ ω, V (Y ω) ∂μ)) / 2) := by
          rw [integral_const_mul, integral_div, integral_add hXV hYV]
      _ ≤ Real.sqrt M_d1 * M_V := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg M_d1)
  have h1_le_n1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hΔ_pos : 0 < dyadicStep l := dyadicStep_pos l
  have hΔ_pow_le : dyadicStep l ^ (β₂ * (2 + ε)) ≤ dyadicStep l ^ (β₂ * (1 + ε / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hΔ_pos (dyadicStep_le_one l) (by nlinarith)
  let K_on : ℝ := C₀ ^ (2 + ε) * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2))
  have hon_S : ∫ ω in S, g ω ∂μ ≤ K_on := by
    have hpt_S : ∀ ω ∈ S, g ω ≤ K_on := fun ω hω ↦ by
      calc g ω ≤ (C₀ * dyadicStep l ^ β₂) ^ (2 + ε) :=
            Real.rpow_le_rpow (hd.nonneg _ _) (hS_on ω hω) (by linarith)
        _ = C₀ ^ (2 + ε) * dyadicStep l ^ (β₂ * (2 + ε)) := by
            rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hΔ_pos.le _), ← Real.rpow_mul hΔ_pos.le]
        _ ≤ C₀ ^ (2 + ε) * dyadicStep l ^ (β₂ * (1 + ε / 2)) :=
            mul_le_mul_of_nonneg_left hΔ_pow_le (Real.rpow_nonneg hC₀.le _)
        _ ≤ K_on := by
            have := mul_le_mul_of_nonneg_left h1_le_n1 (Real.rpow_nonneg hC₀.le (2 + ε))
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hΔ_pos.le _)
    calc ∫ ω in S, g ω ∂μ ≤ ∫ _ in S, K_on ∂μ :=
          setIntegral_mono_on hg_int.integrableOn integrableOn_const hS_meas hpt_S
      _ = μ.real S * K_on := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ K_on := by simpa using mul_le_mul_of_nonneg_right (measureReal_le_one S) (by positivity)
  have hsqrt_n1 : Real.sqrt (n + 1 : ℝ) ≤ (n + 1 : ℝ) := by
    calc Real.sqrt (n + 1 : ℝ) = Real.sqrt (n + 1 : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr h1_le_n1) (Real.sqrt_nonneg _)
      _ = (n + 1 : ℝ) := Real.mul_self_sqrt (by positivity)
  have hsqrt_Δ : Real.sqrt (dyadicStep l ^ (β₂ * (2 + ε))) =
      dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hΔ_pos.le,
      show β₂ * (2 + ε) * (1 / 2 : ℝ) = β₂ * (1 + ε / 2) by ring]
  have hsqrt2 : Real.sqrt (μ.real Sᶜ) ≤
      Real.sqrt C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
    calc Real.sqrt (μ.real Sᶜ)
        ≤ Real.sqrt (C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε))) :=
          Real.sqrt_le_sqrt hSc_prob
      _ = Real.sqrt C₀ * Real.sqrt (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₀.le, hsqrt_Δ]
      _ ≤ Real.sqrt C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_n1 (Real.sqrt_nonneg C₀))
            (Real.rpow_nonneg hΔ_pos.le _)
  have hon_Sc : ∫ ω in Sᶜ, g ω ∂μ ≤ Real.sqrt (Real.sqrt M_d1 * M_V) * Real.sqrt C₀ *
      (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
    calc ∫ ω in Sᶜ, g ω ∂μ
        ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂μ) * Real.sqrt (μ.real Sᶜ) :=
          setIntegral_le_sqrt_integral_sq_mul_sqrt_measureReal hg_int hg2_int
      _ ≤ Real.sqrt (Real.sqrt M_d1 * M_V) *
            (Real.sqrt C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2))) :=
          mul_le_mul (Real.sqrt_le_sqrt hg2_int_le) hsqrt2 (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (Real.sqrt M_d1 * M_V) * Real.sqrt C₀ *
            (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by ring
  rw [← integral_add_compl hS_meas hg_int]; linarith

private lemma appendix_lemma_core {lStar : ℕ}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} [∀ l, IsProbabilityMeasure (PLevel l)]
    {dtilde : U → U → ℝ} {V : U → ℝ} {β₂ ε M_V : ℝ}
    (hV : IsLyapunovFun V) (hd : IsMetricOn dtilde)
    (hA5 : AssumptionA5 lStar PLevel dtilde V β₂ ε)
    (hmom_V : ∀ (l n : ℕ), lStar + 1 ≤ l →
      (Integrable (fun ω ↦ V (ω n).1.1) (PLevel l) ∧ ∫ ω, V (ω n).1.1 ∂(PLevel l) ≤ M_V) ∧
      (Integrable (fun ω ↦ V (ω n).1.2) (PLevel l) ∧ ∫ ω, V (ω n).1.2 ∂(PLevel l) ≤ M_V) ∧
      (Integrable (fun ω ↦ V (ω n).2.1) (PLevel l) ∧ ∫ ω, V (ω n).2.1 ∂(PLevel l) ≤ M_V) ∧
      (Integrable (fun ω ↦ V (ω n).2.2) (PLevel l) ∧ ∫ ω, V (ω n).2.2 ∂(PLevel l) ≤ M_V)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).real {ω | ω n ∉ fourTupleBall C (dyadicStep l ^ β₂) dtilde} ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε)) (PLevel l) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε)) (PLevel l) ∧
      max (∫ ω, dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε) ∂(PLevel l))
          (∫ ω, dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε) ∂(PLevel l)) ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
  rcases hA5.ball_escapes with ⟨C₀, hC₀, hinit, hstep⟩
  rcases (memLyapunovWeighted_iff.mp hA5.dtilde_memLyapunov).2 with ⟨M_d, _, hMd⟩
  let M_d1 : ℝ := max M_d 1
  have hMd1_pos : 0 < M_d1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd_lyap : ∀ p : U × U, dtilde p.1 p.2 ^ (4 * (2 + ε)) ≤ M_d1 * (V p.1 * V p.2) :=
    fun p ↦ by
      have h1 := hMd p
      rw [abs_of_nonneg (Real.rpow_nonneg (hd.nonneg p.1 p.2) _), tensorLyapunov_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (hV.nonneg p.1) (hV.nonneg p.2)))
  have hd_meas := measurable_uncurry_of_dtilde_memLyapunov hd hA5.ε_pos hA5.dtilde_memLyapunov
  let C_mom : ℝ := C₀ ^ (2 + ε) + Real.sqrt (Real.sqrt M_d1 * M_V) * Real.sqrt C₀
  let C : ℝ := max C₀ C_mom
  refine ⟨C, lt_of_lt_of_le hC₀ (le_max_left _ _), fun l n hl ↦ ?_⟩
  let S : Set (ℕ → (U × U) × (U × U)) := {ω | ω n ∈ fourTupleBall C₀ (dyadicStep l ^ β₂) dtilde}
  have hS_meas : MeasurableSet S :=
    (measurableSet_fourTupleBall C₀ (dyadicStep l ^ β₂) hd_meas).preimage (measurable_pi_apply n)
  have hSc_C₀ : (PLevel l).real Sᶜ ≤ C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) :=
    ball_compl_linear_bound hinit hstep hl n
  have hball_C : (PLevel l).real {ω | ω n ∉ fourTupleBall C (dyadicStep l ^ β₂) dtilde} ≤
      C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) := by
    have hsub : {ω : ℕ → (U × U) × (U × U) | ω n ∉ fourTupleBall C (dyadicStep l ^ β₂) dtilde} ⊆
        Sᶜ := fun ω hω hω0 ↦ hω <| mem_fourTupleBall_iff.mpr fun i j ↦
          ((mem_fourTupleBall_iff.mp hω0) i j).trans (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (Real.rpow_nonneg (dyadicStep_pos l).le _))
    exact (measureReal_mono hsub).trans (hSc_C₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.rpow_nonneg (dyadicStep_pos l).le _)))
  rcases hmom_V l n hl with ⟨⟨h11_i, h11_b⟩, ⟨h12_i, h12_b⟩, ⟨h21_i, h21_b⟩, ⟨h22_i, h22_b⟩⟩
  have hprim := pair_rpow_integrable_and_bound hd hV hA5.ε_pos hA5.β₂_pos hMd1_pos hC₀
    hd_lyap hd_meas (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n)))
    (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n))) h11_i h21_i h11_b h21_b
    hS_meas (fun _ hω ↦ d_primary_le_of_mem_fourTupleBall hω) hSc_C₀
  have hlag := pair_rpow_integrable_and_bound hd hV hA5.ε_pos hA5.β₂_pos hMd1_pos hC₀
    hd_lyap hd_meas (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply n)))
    (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))) h12_i h22_i h12_b h22_b
    hS_meas (fun _ hω ↦ d_lagged_le_of_mem_fourTupleBall hω) hSc_C₀
  have hCmom_le : C_mom * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) ≤
      C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (Real.rpow_nonneg (dyadicStep_pos l).le _)
  exact ⟨hball_C, hprim.1, hlag.1, max_le (hprim.2.trans hCmom_le) (hlag.2.trans hCmom_le)⟩

/-- Cumulative closeness-ball complement bound and cross-level $(2 + \varepsilon)$-moment bound
under `AssumptionA1`, `IsMetricOn dtilde`, `AssumptionA5`, and step-$n$ single-coordinate marginal
laws with uniformly bounded initial $\mathscr{V}$-moments across levels $s \ge l_*$. -/
theorem appendix_lemma_ball_compl_and_cross_level_moment {lStar : ℕ}
    {K : ℕ → Kernel U U} [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} [∀ l, IsProbabilityMeasure (PLevel l)]
    {ν : ℕ → Measure U} [∀ s, IsProbabilityMeasure (ν s)]
    {dtilde : U → U → ℝ} {V : U → ℝ} {β₂ ε : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hd : IsMetricOn dtilde)
    (hA5 : AssumptionA5 lStar PLevel dtilde V β₂ ε)
    (hmarg : ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).map (fun ω ↦ (ω n).1.1) = (K l ^ (n + 1) : Kernel U U) ∘ₘ (ν l) ∧
      (PLevel l).map (fun ω ↦ (ω n).1.2) = (K l ^ n : Kernel U U) ∘ₘ (ν l) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.1) = (K (l - 1) ^ (n + 1) : Kernel U U) ∘ₘ (ν (l - 1)) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.2) = (K (l - 1) ^ n : Kernel U U) ∘ₘ (ν (l - 1)))
    (hν_mom : ∃ M₀ : ℝ, ∀ s : ℕ, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).real {ω | ω n ∉ fourTupleBall C (dyadicStep l ^ β₂) dtilde} ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε)) (PLevel l) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε)) (PLevel l) ∧
      max (∫ ω, dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε) ∂(PLevel l))
          (∫ ω, dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε) ∂(PLevel l)) ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
  rcases hν_mom with ⟨M₀, hM₀⟩
  obtain ⟨lam, b, _, _, _, hpow⟩ := hA1.integrable_and_integral_pow_comp_V_le
  have hmV : Measurable V := measurable_of_isLyapunovFun hA1.isLyapunov
  let M_V : ℝ := max M₀ 0 + b / (1 - lam)
  have hpull : ∀ {P : Measure (ℕ → (U × U) × (U × U))} {π_coord : (ℕ → (U × U) × (U × U)) → U}
      {s m : ℕ}, Measurable π_coord → lStar ≤ s →
      P.map π_coord = (K s ^ m : Kernel U U) ∘ₘ (ν s) →
      Integrable (fun ω ↦ V (π_coord ω)) P ∧ ∫ ω, V (π_coord ω) ∂P ≤ M_V := by
    intro P π_coord s m hm hs hmap
    obtain ⟨hν_int, hν_le⟩ := hM₀ s hs
    obtain ⟨hint_m, hle1, hle2⟩ := hpow s hs (ν s) hν_int m
    have hint_pull : Integrable (V ∘ π_coord) P := by
      rw [← integrable_map_measure hmV.aestronglyMeasurable hm.aemeasurable, hmap]; exact hint_m
    refine ⟨hint_pull, ?_⟩
    rw [← integral_map hm.aemeasurable hmV.aestronglyMeasurable, hmap]
    have hM₀_max : ∫ u, V u ∂(ν s) ≤ max M₀ 0 := hν_le.trans (le_max_left _ _)
    linarith
  refine appendix_lemma_core (M_V := M_V) hA1.isLyapunov hd hA5 fun l n hl ↦ ?_
  rcases hmarg l n hl with ⟨hm11, hm12, hm21, hm22⟩
  exact ⟨hpull (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n)))
      (by omega) hm11,
    hpull (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply n))) (by omega) hm12,
    hpull (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n))) (by omega) hm21,
    hpull (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))) (by omega) hm22⟩

/-- Specialization of `appendix_lemma_ball_compl_and_cross_level_moment` to
`PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l)`. -/
theorem appendix_lemma_of_fourChainLaggedInit {lStar : ℕ}
    {K : ℕ → Kernel U U} [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))}
    {ν : ℕ → Measure U} [∀ s, IsProbabilityMeasure (ν s)] {νCheck : ℕ → Measure (U × U)}
    {νCheckPair : ℕ → Measure ((U × U) × (U × U))} [∀ l, IsProbabilityMeasure (νCheckPair l)]
    {KBar : ℕ → Kernel (U × U) (U × U)} [∀ l, IsMarkovKernel (KBar l)]
    {KCheck : ℕ → Kernel (U × U) (U × U)} [∀ s, IsMarkovKernel (KCheck s)]
    {KCheckPair : ℕ → Kernel ((U × U) × (U × U)) ((U × U) × (U × U))}
    [∀ l, IsMarkovKernel (KCheckPair l)] {dtilde : U → U → ℝ} {V : U → ℝ} {β₂ ε : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hd : IsMetricOn dtilde)
    (hA5 : AssumptionA5 lStar PLevel dtilde V β₂ ε)
    (hPLevel : ∀ l : ℕ,
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s : ℕ, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l : ℕ, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l : ℕ, lStar + 1 ≤ l → ∀ q : U × U,
      IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s : ℕ, lStar ≤ s → ∀ p : U × U, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheckPair : ∀ l : ℕ, lStar + 1 ≤ l → ∀ z : (U × U) × (U × U),
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s : ℕ, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).real {ω | ω n ∉ fourTupleBall C (dyadicStep l ^ β₂) dtilde} ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε)) (PLevel l) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε)) (PLevel l) ∧
      max (∫ ω, dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε) ∂(PLevel l))
          (∫ ω, dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε) ∂(PLevel l)) ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
  have _ : ∀ l, IsProbabilityMeasure (PLevel l) := fun l ↦ by rw [hPLevel l]; infer_instance
  refine appendix_lemma_ball_compl_and_cross_level_moment hA1 hd hA5 (fun l n hl ↦ ?_) hν_mom
  rw [hPLevel l]
  exact ⟨markovChainLaw_fourChainLaggedInit_map_fst_fst (hνPair l hl) (hν l (by omega))
      (hKBar l hl) (fun z ↦ (hKCheckPair l hl z).fst_eq) (hKCheck l (by omega)) n,
    markovChainLaw_fourChainLaggedInit_map_fst_snd (hνPair l hl) (hν l (by omega)) (hKBar l hl)
      (fun z ↦ (hKCheckPair l hl z).fst_eq) (hKCheck l (by omega)) n,
    markovChainLaw_fourChainLaggedInit_map_snd_fst (hνPair l hl) (hν (l - 1) (by omega))
      (hKBar l hl) (fun z ↦ (hKCheckPair l hl z).snd_eq) (hKCheck (l - 1) (by omega)) n,
    markovChainLaw_fourChainLaggedInit_map_snd_snd (hνPair l hl) (hν (l - 1) (by omega))
      (hKBar l hl) (fun z ↦ (hKCheckPair l hl z).snd_eq) (hKCheck (l - 1) (by omega)) n⟩

end AppendixLemma

end Papers.arxiv_2206_07202
