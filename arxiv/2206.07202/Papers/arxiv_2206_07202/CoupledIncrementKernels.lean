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

public import Papers.arxiv_2206_07202.SingleLevelKernels
public import Papers.arxiv_2206_07202.Assumptions

import Mathlib.Probability.Independence.InfinitePi

/-!
# Four-Chain Coupled Increment Kernels and Both-Levels Faithfulness for `arXiv:2206.07202`

Formalizes dyadic Brownian and position-regularization noise concatenation, the cross-level
initialization kernel $\overline{K}_{l,l-1}$, the four-chain synchronous common-noise kernel
$\check{Q}_{l,l-1}$, the four-chain synchronous pairwise reflection-maximal kernel
$\check{P}_{l,l-1}$, the state-dependent mixture kernel $\check{K}_{l,l-1}$ on $\mathsf{U}^4$,
four-chain lagged path laws, both-levels faithfulness, and $L^2$ unbiasedness of coupled
level-increment estimators from Ruzayqat, Chada, and Jasra, *Unbiased Estimation Using Underdamped
Langevin Dynamics* (`arXiv:2206.07202v2`,
`ub_under_damped_06_10.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_07202.concatCoarseNoiseSeq`,
  `Papers.arxiv_2206_07202.map_concatCoarseNoiseSeq_infinitePi`: dyadic noise concatenation.
* `Papers.arxiv_2206_07202.uldCrossInitKernel`,
  `Papers.arxiv_2206_07202.isCoupling_uldCrossInitKernel`: initialization kernel
  $\overline{K}_{l,l-1}$ coupling $K_l$ and $K_{l-1}$.
* `Papers.arxiv_2206_07202.uldFourSyncKernel`, `Papers.arxiv_2206_07202.uldFourSyncPreKernel`,
  `Papers.arxiv_2206_07202.isCoupling_uldFourSyncKernel`: synchronous kernels
  $\check{Q}_{l,l-1}$.
* `Papers.arxiv_2206_07202.uldFourStepReflectionKernel`,
  `Papers.arxiv_2206_07202.uldFourMaximalKernel`,
  `Papers.arxiv_2206_07202.isCoupling_uldFourMaximalKernel`: reflection-maximal kernel
  $\check{P}_{l,l-1}$ with positive meeting probability on both levels.
* `Papers.arxiv_2206_07202.uldFourCoupledKernel`,
  `Papers.arxiv_2206_07202.isCoupling_uldFourCoupledKernel`,
  `Papers.arxiv_2206_07202.uldFourChainLaw`,
  `Papers.arxiv_2206_07202.isFaithfulPair_both_uldFourChainLaw`,
  `Papers.arxiv_2206_07202.levelIncrement_unbiased_and_memLp`,
  `Papers.arxiv_2206_07202.levelIncrement_timeAvg_unbiased_and_memLp`: mixture kernel
  $\check{K}_{l,l-1}$, four-chain law, faithfulness, and increment unbiasedness.

## Source correspondence

* `ub_under_damped_06_10.tex:426-480` (Section 2.4.3):
  Sections 2–5.
* `ub_under_damped_06_10.tex:915-920, 958-1022` (Appendix B, Algorithms 4–6): Sections 1–4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

/-- Four-chain product phase space $\mathsf{Z} = \mathsf{U}^2 \times \mathsf{U}^2$. -/
abbrev FourPhaseSpace (ι : Type*) : Type _ :=
  (PhaseSpace ι × PhaseSpace ι) × (PhaseSpace ι × PhaseSpace ι)

/-- Infinite i.i.d. product law of centered isotropic Gaussian phase-space increments. -/
noncomputable abbrev uldStepNoiseMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] (Δ : ℝ) :
    Measure (ℕ → PhaseSpace ι) :=
  Measure.infinitePi fun _ : ℕ ↦
    (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))

/-! ### 1. Dyadic Noise Concatenation Across Consecutive Levels -/

section DyadicConcatenation
private lemma measurable_add_eucl {ι : Type*} :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp measurable_fst)).add
      ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd)))
private lemma measurable_add_phaseSpace {ι : Type*} :
    Measurable (fun p : PhaseSpace ι × PhaseSpace ι ↦ p.1 + p.2) :=
  (measurable_add_eucl.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (measurable_add_eucl.comp (measurable_fst.snd.prodMk measurable_snd.snd))
/-- Pairwise concatenation $\omega \mapsto (j \mapsto \omega(2j) + \omega(2j + 1))$ of fine-grid
phase-space increments into coarse-grid increments. -/
def concatCoarseNoiseSeq {ι : Type*} (ω : ℕ → PhaseSpace ι) (j : ℕ) : PhaseSpace ι :=
  ω (2 * j) + ω (2 * j + 1)
lemma concatCoarseNoiseSeq_def {ι : Type*} :
    concatCoarseNoiseSeq (ι := ι) = fun ω j ↦ ω (2 * j) + ω (2 * j + 1) := by rfl
@[simp] theorem concatCoarseNoiseSeq_apply {ι : Type*} (ω : ℕ → PhaseSpace ι) (j : ℕ) :
    concatCoarseNoiseSeq ω j = ω (2 * j) + ω (2 * j + 1) := by rfl
/-- Measurability of the pairwise dyadic noise concatenation map. -/
theorem measurable_concatCoarseNoiseSeq {ι : Type*} :
    Measurable (concatCoarseNoiseSeq (ι := ι)) := by
  rw [concatCoarseNoiseSeq_def]; refine measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable ((fun p : PhaseSpace ι × PhaseSpace ι ↦ p.1 + p.2) ∘
    fun ω : ℕ → PhaseSpace ι ↦ (ω (2 * j), ω (2 * j + 1)))
  exact measurable_add_phaseSpace.comp
    ((measurable_pi_apply (2 * j)).prodMk (measurable_pi_apply (2 * j + 1)))
/-- Agreement on $< 2N$ fine steps implies agreement of concatenated coarse steps on $< N$. -/
theorem concatCoarseNoiseSeq_eq_of_lt {ι : Type*} {ω₁ ω₂ : ℕ → PhaseSpace ι} {N : ℕ}
    (h : ∀ k < 2 * N, ω₁ k = ω₂ k) :
    ∀ j < N, concatCoarseNoiseSeq ω₁ j = concatCoarseNoiseSeq ω₂ j := fun j _ ↦ by
  rw [concatCoarseNoiseSeq_apply, concatCoarseNoiseSeq_apply, h (2 * j) (by omega),
    h (2 * j + 1) (by omega)]
/-- Coarse Euler–Maruyama trajectory up to step $N$ depends only on the first $2N$ fine steps. -/
theorem uldEulerTraj_concatCoarseNoiseSeq_eq_of_lt {ι : Type*}
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ σPos σ : ℝ) (u₀ : PhaseSpace ι)
    {ω₁ ω₂ : ℕ → PhaseSpace ι} {N : ℕ} (h : ∀ k < 2 * N, ω₁ k = ω₂ k) :
    uldEulerTraj b κ Δ σPos σ u₀ (concatCoarseNoiseSeq ω₁) N =
      uldEulerTraj b κ Δ σPos σ u₀ (concatCoarseNoiseSeq ω₂) N :=
  uldEulerTraj_eq_of_lt b κ Δ σPos σ u₀ (concatCoarseNoiseSeq_eq_of_lt h)
private lemma map_pairwise_infinitePi {X : Type*} [MeasurableSpace X] [Add X]
    (hadd : Measurable (fun p : X × X ↦ p.1 + p.2)) (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω j ↦ ω (2 * j) + ω (2 * j + 1)) =
      Measure.infinitePi fun _ : ℕ ↦ (μ.prod μ).map (fun p : X × X ↦ p.1 + p.2) := by
  let idx : ℕ × Fin 2 → ℕ := fun p ↦ 2 * p.1 + p.2.1
  have hidx : Function.Injective idx := by
    rintro ⟨j₁, ⟨r₁, hr₁⟩⟩ ⟨j₂, ⟨r₂, hr₂⟩⟩ h; change 2 * j₁ + r₁ = 2 * j₂ + r₂ at h
    exact Prod.ext (by omega) (Fin.ext (by dsimp; omega))
  let pairAdd : (Fin 2 → X) → X := fun v ↦ v 0 + v 1
  have hpair : Measurable pairAdd := by
    change Measurable ((fun p : X × X ↦ p.1 + p.2) ∘ fun v : Fin 2 → X ↦ (v 0, v 1))
    exact hadd.comp ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2)))
  have hm1 : Measurable (fun (ω : ℕ → X) p ↦ ω (idx p)) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (idx p)
  have hm2 : Measurable (MeasurableEquiv.curry ℕ (Fin 2) X) :=
    (MeasurableEquiv.curry ℕ (Fin 2) X).measurable
  have hm3 : Measurable (fun (w : ℕ → Fin 2 → X) j ↦ pairAdd (w j)) :=
    measurable_pi_iff.mpr fun j ↦ hpair.comp (measurable_pi_apply j)
  have heval : (Measure.infinitePi fun _ : Fin 2 ↦ μ).map pairAdd =
      (μ.prod μ).map (fun p : X × X ↦ p.1 + p.2) := by
    rw [show pairAdd = (fun p : X × X ↦ p.1 + p.2) ∘ fun v : Fin 2 → X ↦ (v 0, v 1) from rfl,
      ← Measure.map_map hadd
        ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))),
      Measure.infinitePi_map_eval_prod (by decide : (0 : Fin 2) ≠ 1)]
  rw [show (fun ω : ℕ → X ↦ fun j : ℕ ↦ ω (2 * j) + ω (2 * j + 1)) =
      (fun w j ↦ pairAdd (w j)) ∘ MeasurableEquiv.curry ℕ (Fin 2) X ∘ (fun ω p ↦ ω (idx p)) by
      ext ω j; simp [pairAdd, idx],
    ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
    Measure.map_infinitePi_infinitePi_of_inj hidx, Measure.infinitePi_map_curry (fun _ _ ↦ μ),
    Measure.infinitePi_map_pi _ (fun _ ↦ hpair)]
  simp_rw [heval]
private lemma map_prodProdProdComm_prod_self {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SFinite ν] :
    ((ν.prod ν).prod (ν.prod ν)).map (Equiv.prodProdProdComm E E E E) =
      (ν.prod ν).prod (ν.prod ν) := by
  have mp := (((((measurePreserving_prodAssoc ν ν (ν.prod ν)).symm.comp
    ((MeasurePreserving.id ν).prod (measurePreserving_prodAssoc ν ν ν))).comp
    ((MeasurePreserving.id ν).prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id ν)))).comp
    ((MeasurePreserving.id ν).prod (measurePreserving_prodAssoc ν ν ν).symm)).comp
    (measurePreserving_prodAssoc ν ν (ν.prod ν)))
  exact (show (Equiv.prodProdProdComm E E E E : (E × E) × (E × E) → (E × E) × (E × E)) = _ by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl) ▸ mp.map_eq
/-- Dyadic Brownian and regularization concatenation law: for $l \ge 1$, pushing the fine-level
i.i.d. Gaussian noise law forward along `concatCoarseNoiseSeq` yields the coarse-level law. -/
theorem map_concatCoarseNoiseSeq_infinitePi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : ℕ} (hl : 1 ≤ l) :
    (uldStepNoiseMeasure ι (dyadicStep l)).map concatCoarseNoiseSeq =
      uldStepNoiseMeasure ι (dyadicStep (l - 1)) := by
  set ν := multivariateGaussian 0 (dyadicStep l • (1 : Matrix ι ι ℝ))
  set νC := multivariateGaussian 0 (dyadicStep (l - 1) • (1 : Matrix ι ι ℝ))
  rw [concatCoarseNoiseSeq_def, map_pairwise_infinitePi measurable_add_phaseSpace (ν.prod ν)]
  suffices hstep : ((ν.prod ν).prod (ν.prod ν)).map
      (fun p : PhaseSpace ι × PhaseSpace ι ↦ p.1 + p.2) = νC.prod νC by simp_rw [hstep]; rfl
  have hm_comm : Measurable (Equiv.prodProdProdComm (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
  rw [show (fun p : PhaseSpace ι × PhaseSpace ι ↦ p.1 + p.2) =
      Prod.map (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.1 + q.2)
        (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.1 + q.2) ∘
        Equiv.prodProdProdComm _ _ _ _ by ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl,
    ← Measure.map_map (measurable_add_eucl.prodMap measurable_add_eucl) hm_comm,
    map_prodProdProdComm_prod_self ν,
    ← Measure.map_prod_map _ _ measurable_add_eucl measurable_add_eucl]
  have hadd_ν : (ν.prod ν).map (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.1 + q.2) =
      νC := by
    dsimp only [ν, νC]; have hΔ := (dyadicStep_pos l).le
    rw [map_add_prod_multivariateGaussian hΔ hΔ, ← two_mul,
      show 2 * dyadicStep l = dyadicStep (l - 1) by
        rw [← Nat.sub_add_cancel hl]; exact two_mul_dyadicStep_succ (l - 1)]
  rw [hadd_ν]
end DyadicConcatenation

/-! ### 2. Cross-Level Initialization Kernel $\overline{K}_{l,l-1}$ -/

section CrossInitKernel
private lemma measurable_uldEulerTraj_pair {ι : Type*}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : Measurable b) (κ Δ σPos σ : ℝ) (N : ℕ) :
    Measurable (fun q : PhaseSpace ι × (ℕ → PhaseSpace ι) ↦
      uldEulerTraj b κ Δ σPos σ q.1 q.2 N) := by
  induction N with
  | zero =>
    exact (funext fun q ↦ uldEulerTraj_zero b κ Δ σPos σ q.1 q.2 :
      (fun q : PhaseSpace ι × (ℕ → PhaseSpace ι) ↦ uldEulerTraj b κ Δ σPos σ q.1 q.2 0) =
        Prod.fst) ▸ measurable_fst
  | succ k ih =>
    exact (funext fun q ↦ uldEulerTraj_succ b κ Δ σPos σ q.1 q.2 k :
      (fun q : PhaseSpace ι × (ℕ → PhaseSpace ι) ↦ uldEulerTraj b κ Δ σPos σ q.1 q.2 (k + 1)) =
        fun q ↦ uldEulerStep b κ Δ σPos σ (uldEulerTraj b κ Δ σPos σ q.1 q.2 k) (q.2 k)) ▸
      (measurable_uldEulerStep_uncurry hb κ Δ σPos σ).comp
        (ih.prodMk ((measurable_pi_apply k).comp measurable_snd))
private lemma measurable_syncPairTraj {ι : Type*} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : Measurable b) (κ Δ σPos σ : ℝ) (N : ℕ) :
    Measurable (fun q : (PhaseSpace ι × PhaseSpace ι) × (ℕ → PhaseSpace ι) ↦
      (uldEulerTraj b κ Δ σPos σ q.1.1 q.2 N, uldEulerTraj b κ Δ σPos σ q.1.2 q.2 N)) :=
  ((measurable_uldEulerTraj_pair hb κ Δ σPos σ N).comp (measurable_fst.fst.prodMk measurable_snd)
    ).prodMk ((measurable_uldEulerTraj_pair hb κ Δ σPos σ N).comp
      (measurable_fst.snd.prodMk measurable_snd))
private lemma measurable_crossInitMap {ι : Type*} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : Measurable b) (κ ΔF σPosF ΔC σPosC σ : ℝ) (NF NC : ℕ) :
    Measurable (fun q : (PhaseSpace ι × PhaseSpace ι) × (ℕ → PhaseSpace ι) ↦
      (uldEulerTraj b κ ΔF σPosF σ q.1.1 q.2 NF,
        uldEulerTraj b κ ΔC σPosC σ q.1.2 (concatCoarseNoiseSeq q.2) NC)) :=
  ((measurable_uldEulerTraj_pair hb κ ΔF σPosF σ NF).comp
    (measurable_fst.fst.prodMk measurable_snd)).prodMk
    ((measurable_uldEulerTraj_pair hb κ ΔC σPosC σ NC).comp
      (measurable_fst.snd.prodMk (measurable_concatCoarseNoiseSeq.comp measurable_snd)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Cross-level unit-time initialization kernel $\overline{K}_{l,l-1}$ on $\mathsf{U}^2$. -/
noncomputable def uldCrossInitKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι) :=
  if l = 0 then uldRegUnitKernel b hb κ σ σSeq 0 ∥ₖ uldRegUnitKernel b hb κ σ σSeq 0
  else (((Kernel.id : Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι)) ×ₖ
    Kernel.const _ (uldStepNoiseMeasure ι (dyadicStep l))).map fun q ↦
      (uldEulerTraj b κ (dyadicStep l) (σSeq l) σ q.1.1 q.2 (2 ^ l),
        uldEulerTraj b κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ q.1.2
          (concatCoarseNoiseSeq q.2) (2 ^ (l - 1))))

section CrossInitAPI
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldCrossInitKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldCrossInitKernel b hb κ σ σSeq l =
      if l = 0 then uldRegUnitKernel b hb κ σ σSeq 0 ∥ₖ uldRegUnitKernel b hb κ σ σSeq 0
      else (((Kernel.id : Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι)) ×ₖ
        Kernel.const _ (uldStepNoiseMeasure ι (dyadicStep l))).map fun q ↦
          (uldEulerTraj b κ (dyadicStep l) (σSeq l) σ q.1.1 q.2 (2 ^ l),
            uldEulerTraj b κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ q.1.2
              (concatCoarseNoiseSeq q.2) (2 ^ (l - 1)))) := by rfl
@[simp] theorem uldCrossInitKernel_zero (κ σ : ℝ) (σSeq : ℕ → ℝ) :
    uldCrossInitKernel b hb κ σ σSeq 0 =
      uldRegUnitKernel b hb κ σ σSeq 0 ∥ₖ uldRegUnitKernel b hb κ σ σSeq 0 := by
  rw [uldCrossInitKernel_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
/-- Explicit pushforward formula for $\overline{K}_{l,l-1}(q, \cdot)$ when $l \ge 1$. -/
theorem uldCrossInitKernel_apply_of_one_le (κ σ : ℝ) (σSeq : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l)
    (q : PhaseSpace ι × PhaseSpace ι) :
    uldCrossInitKernel b hb κ σ σSeq l q =
      (uldStepNoiseMeasure ι (dyadicStep l)).map fun ω ↦
        (uldEulerTraj b κ (dyadicStep l) (σSeq l) σ q.1 ω (2 ^ l),
          uldEulerTraj b κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ q.2
            (concatCoarseNoiseSeq ω) (2 ^ (l - 1))) := by
  have hne : l ≠ 0 := by omega
  have hm := measurable_crossInitMap hb κ (dyadicStep l) (σSeq l)
    (dyadicStep (l - 1)) (σSeq (l - 1)) σ (2 ^ l) (2 ^ (l - 1))
  rw [uldCrossInitKernel_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
    Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]; rfl
instance instIsMarkovKernelUldCrossInitKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldCrossInitKernel b hb κ σ σSeq l) := by
  rw [uldCrossInitKernel_def]; split_ifs
  · infer_instance
  · exact Kernel.IsMarkovKernel.map _ (measurable_crossInitMap hb κ (dyadicStep l) (σSeq l)
      (dyadicStep (l - 1)) (σSeq (l - 1)) σ (2 ^ l) (2 ^ (l - 1)))
/-- Marginal coupling property of $\overline{K}_{l,l-1}$ with respect to $K_l$ and $K_{l-1}$. -/
theorem isCoupling_uldCrossInitKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (q : PhaseSpace ι × PhaseSpace ι) :
    IsCoupling (uldCrossInitKernel b hb κ σ σSeq l q)
      (uldRegUnitKernel b hb κ σ σSeq l q.1) (uldRegUnitKernel b hb κ σ σSeq (l - 1) q.2) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [uldCrossInitKernel_zero, Kernel.parallelComp_apply]
    exact ⟨Measure.fst_prod, Measure.snd_prod⟩
  · rw [uldCrossInitKernel_apply_of_one_le b hb κ σ σSeq hl q]
    have hmF := measurable_uldEulerTraj hb κ (dyadicStep l) (σSeq l) σ q.1 (2 ^ l)
    have hmC := measurable_uldEulerTraj hb κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ q.2
      (2 ^ (l - 1))
    refine isCoupling_map_prodMk_of_aemeasurable hmF.aemeasurable
      (hmC.comp measurable_concatCoarseNoiseSeq).aemeasurable
      (by rw [uldRegUnitKernel_def, map_uldEulerTraj_infinitePi_two_pow_eq_uldUnitKernel]) ?_
    change (_ : Measure _).map ((fun ω' ↦ uldEulerTraj b κ (dyadicStep (l - 1)) (σSeq (l - 1))
        σ q.2 ω' (2 ^ (l - 1))) ∘ concatCoarseNoiseSeq) = _
    rw [← Measure.map_map hmC measurable_concatCoarseNoiseSeq,
      map_concatCoarseNoiseSeq_infinitePi hl, uldRegUnitKernel_def,
      map_uldEulerTraj_infinitePi_two_pow_eq_uldUnitKernel]
end CrossInitAPI
end CrossInitKernel

/-! ### 3. Four-Chain Synchronous Common-Noise Kernels $\check{Q}_{l,l-1}$ -/

section FourSyncKernels
private lemma measurable_fourSyncMap {ι : Type*} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : Measurable b) (κ ΔF σPosF ΔC σPosC σ : ℝ) (NF NC : ℕ) :
    Measurable (fun q : FourPhaseSpace ι × (ℕ → PhaseSpace ι) ↦
      ((uldEulerTraj b κ ΔF σPosF σ q.1.1.1 q.2 NF, uldEulerTraj b κ ΔF σPosF σ q.1.1.2 q.2 NF),
        (uldEulerTraj b κ ΔC σPosC σ q.1.2.1 (concatCoarseNoiseSeq q.2) NC,
          uldEulerTraj b κ ΔC σPosC σ q.1.2.2 (concatCoarseNoiseSeq q.2) NC))) :=
  ((measurable_syncPairTraj hb κ ΔF σPosF σ NF).comp
    (f := fun q : FourPhaseSpace ι × (ℕ → PhaseSpace ι) ↦ (q.1.1, q.2))
    (measurable_fst.fst.prodMk measurable_snd)).prodMk
    ((measurable_syncPairTraj hb κ ΔC σPosC σ NC).comp
      (f := fun q : FourPhaseSpace ι × (ℕ → PhaseSpace ι) ↦ (q.1.2, concatCoarseNoiseSeq q.2))
      (measurable_fst.snd.prodMk (measurable_concatCoarseNoiseSeq.comp measurable_snd)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Multi-step four-chain synchronous Euler–Maruyama coupling kernel on $\mathsf{U}^4$. -/
noncomputable def uldFourSyncStepsKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (_hb : Measurable b) (κ ΔF σPosF ΔC σPosC σ : ℝ) (NF NC : ℕ) :
    Kernel (FourPhaseSpace ι) (FourPhaseSpace ι) :=
  (((Kernel.id : Kernel (FourPhaseSpace ι) (FourPhaseSpace ι)) ×ₖ
    Kernel.const _ (uldStepNoiseMeasure ι ΔF)).map fun q ↦
      ((uldEulerTraj b κ ΔF σPosF σ q.1.1.1 q.2 NF, uldEulerTraj b κ ΔF σPosF σ q.1.1.2 q.2 NF),
        (uldEulerTraj b κ ΔC σPosC σ q.1.2.1 (concatCoarseNoiseSeq q.2) NC,
          uldEulerTraj b κ ΔC σPosC σ q.1.2.2 (concatCoarseNoiseSeq q.2) NC)))
/-- Unit-time four-chain synchronous common-noise kernel $\check{Q}_{l,l-1}$ on $\mathsf{U}^4$. -/
noncomputable def uldFourSyncKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (FourPhaseSpace ι) (FourPhaseSpace ι) :=
  if l = 0 then uldSyncKernel b hb κ σ σSeq 0 ∥ₖ uldSyncKernel b hb κ σ σSeq 0
  else uldFourSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) (dyadicStep (l - 1)) (σSeq (l - 1)) σ
    (2 ^ l) (2 ^ (l - 1))
/-- Pre-final four-chain synchronous common-noise kernel up to $(1 - \Delta_l, 1 - \Delta_{l-1})$.
-/
noncomputable def uldFourSyncPreKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (FourPhaseSpace ι) (FourPhaseSpace ι) :=
  if l = 0 then uldSyncPreKernel b hb κ σ σSeq 0 ∥ₖ uldSyncPreKernel b hb κ σ σSeq 0
  else uldFourSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) (dyadicStep (l - 1)) (σSeq (l - 1)) σ
    (2 ^ l - 1) (2 ^ (l - 1) - 1)

section FourSyncAPI
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldFourSyncStepsKernel_def (κ ΔF σPosF ΔC σPosC σ : ℝ) (NF NC : ℕ) :
    uldFourSyncStepsKernel b hb κ ΔF σPosF ΔC σPosC σ NF NC =
      (((Kernel.id : Kernel (FourPhaseSpace ι) (FourPhaseSpace ι)) ×ₖ
        Kernel.const _ (uldStepNoiseMeasure ι ΔF)).map fun q ↦
          ((uldEulerTraj b κ ΔF σPosF σ q.1.1.1 q.2 NF,
              uldEulerTraj b κ ΔF σPosF σ q.1.1.2 q.2 NF),
            (uldEulerTraj b κ ΔC σPosC σ q.1.2.1 (concatCoarseNoiseSeq q.2) NC,
              uldEulerTraj b κ ΔC σPosC σ q.1.2.2 (concatCoarseNoiseSeq q.2) NC))) := by rfl
@[simp] theorem uldFourSyncStepsKernel_apply (κ ΔF σPosF ΔC σPosC σ : ℝ) (NF NC : ℕ)
    (z : FourPhaseSpace ι) :
    uldFourSyncStepsKernel b hb κ ΔF σPosF ΔC σPosC σ NF NC z =
      (uldStepNoiseMeasure ι ΔF).map fun ω ↦
        ((uldEulerTraj b κ ΔF σPosF σ z.1.1 ω NF, uldEulerTraj b κ ΔF σPosF σ z.1.2 ω NF),
          (uldEulerTraj b κ ΔC σPosC σ z.2.1 (concatCoarseNoiseSeq ω) NC,
            uldEulerTraj b κ ΔC σPosC σ z.2.2 (concatCoarseNoiseSeq ω) NC)) := by
  have hm := measurable_fourSyncMap hb κ ΔF σPosF ΔC σPosC σ NF NC
  rw [uldFourSyncStepsKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]; rfl
instance instIsMarkovKernelUldFourSyncStepsKernel (κ ΔF σPosF ΔC σPosC σ : ℝ) (NF NC : ℕ) :
    IsMarkovKernel (uldFourSyncStepsKernel b hb κ ΔF σPosF ΔC σPosC σ NF NC) :=
  uldFourSyncStepsKernel_def b hb κ ΔF σPosF ΔC σPosC σ NF NC ▸
    Kernel.IsMarkovKernel.map _ (measurable_fourSyncMap hb κ ΔF σPosF ΔC σPosC σ NF NC)
lemma uldFourSyncKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldFourSyncKernel b hb κ σ σSeq l =
      if l = 0 then uldSyncKernel b hb κ σ σSeq 0 ∥ₖ uldSyncKernel b hb κ σ σSeq 0
      else uldFourSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) (dyadicStep (l - 1))
        (σSeq (l - 1)) σ (2 ^ l) (2 ^ (l - 1)) := by rfl
lemma uldFourSyncPreKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldFourSyncPreKernel b hb κ σ σSeq l =
      if l = 0 then uldSyncPreKernel b hb κ σ σSeq 0 ∥ₖ uldSyncPreKernel b hb κ σ σSeq 0
      else uldFourSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) (dyadicStep (l - 1))
        (σSeq (l - 1)) σ (2 ^ l - 1) (2 ^ (l - 1) - 1) := by rfl
theorem uldFourSyncKernel_apply_of_one_le (κ σ : ℝ) (σSeq : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l)
    (z : FourPhaseSpace ι) :
    uldFourSyncKernel b hb κ σ σSeq l z =
      uldFourSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) (dyadicStep (l - 1)) (σSeq (l - 1)) σ
        (2 ^ l) (2 ^ (l - 1)) z := by
  have hne : l ≠ 0 := by omega
  rw [uldFourSyncKernel_def]; simp [hne]
theorem uldFourSyncPreKernel_apply_of_one_le (κ σ : ℝ) (σSeq : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l)
    (z : FourPhaseSpace ι) :
    uldFourSyncPreKernel b hb κ σ σSeq l z =
      uldFourSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) (dyadicStep (l - 1)) (σSeq (l - 1)) σ
        (2 ^ l - 1) (2 ^ (l - 1) - 1) z := by
  have hne : l ≠ 0 := by omega
  rw [uldFourSyncPreKernel_def]; simp [hne]
instance instIsMarkovKernelUldFourSyncKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldFourSyncKernel b hb κ σ σSeq l) := by
  rw [uldFourSyncKernel_def]; split_ifs <;> infer_instance
instance instIsMarkovKernelUldFourSyncPreKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldFourSyncPreKernel b hb κ σ σSeq l) := by
  rw [uldFourSyncPreKernel_def]; split_ifs <;> infer_instance
private lemma isCoupling_uldFourSyncStepsKernel_of_one_le (κ σ : ℝ) (σSeq : ℕ → ℝ)
    {l : ℕ} (hl : 1 ≤ l) (NF NC : ℕ) (z : FourPhaseSpace ι) :
    IsCoupling
      (uldFourSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) (dyadicStep (l - 1)) (σSeq (l - 1)) σ
        NF NC z)
      (uldSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) σ NF z.1)
      (uldSyncStepsKernel b hb κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ NC z.2) := by
  rw [uldFourSyncStepsKernel_apply]
  have hmF := (measurable_uldEulerTraj hb κ (dyadicStep l) (σSeq l) σ z.1.1 NF).prodMk
    (measurable_uldEulerTraj hb κ (dyadicStep l) (σSeq l) σ z.1.2 NF)
  have hmC := (measurable_uldEulerTraj hb κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ z.2.1 NC).prodMk
    (measurable_uldEulerTraj hb κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ z.2.2 NC)
  refine isCoupling_map_prodMk_of_aemeasurable hmF.aemeasurable
    (hmC.comp measurable_concatCoarseNoiseSeq).aemeasurable (by rw [uldSyncStepsKernel_apply]) ?_
  change (_ : Measure _).map ((fun ω' ↦ (uldEulerTraj b κ (dyadicStep (l - 1)) (σSeq (l - 1))
      σ z.2.1 ω' NC, uldEulerTraj b κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ z.2.2 ω' NC)) ∘
      concatCoarseNoiseSeq) = _
  rw [← Measure.map_map hmC measurable_concatCoarseNoiseSeq,
    map_concatCoarseNoiseSeq_infinitePi hl, uldSyncStepsKernel_apply]
/-- Marginal coupling property of $\check{Q}_{l,l-1}$ with respect to $\check{Q}_l$ and
$\check{Q}_{l-1}$. -/
theorem isCoupling_uldFourSyncKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) (z : FourPhaseSpace ι) :
    IsCoupling (uldFourSyncKernel b hb κ σ σSeq l z)
      (uldSyncKernel b hb κ σ σSeq l z.1) (uldSyncKernel b hb κ σ σSeq (l - 1) z.2) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [uldFourSyncKernel_def]; simp only [↓reduceIte, Kernel.parallelComp_apply]
    exact ⟨Measure.fst_prod, Measure.snd_prod⟩
  · rw [uldFourSyncKernel_apply_of_one_le b hb κ σ σSeq hl, uldSyncKernel_def, uldSyncKernel_def]
    exact isCoupling_uldFourSyncStepsKernel_of_one_le b hb κ σ σSeq hl (2 ^ l) (2 ^ (l - 1)) z
/-- Marginal coupling property of `uldFourSyncPreKernel` with respect to `uldSyncPreKernel`. -/
theorem isCoupling_uldFourSyncPreKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) (z : FourPhaseSpace ι) :
    IsCoupling (uldFourSyncPreKernel b hb κ σ σSeq l z)
      (uldSyncPreKernel b hb κ σ σSeq l z.1) (uldSyncPreKernel b hb κ σ σSeq (l - 1) z.2) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [uldFourSyncPreKernel_def]; simp only [↓reduceIte, Kernel.parallelComp_apply]
    exact ⟨Measure.fst_prod, Measure.snd_prod⟩
  · rw [uldFourSyncPreKernel_apply_of_one_le b hb κ σ σSeq hl, uldSyncPreKernel_def,
      uldSyncPreKernel_def]
    exact isCoupling_uldFourSyncStepsKernel_of_one_le b hb κ σ σSeq hl
      (2 ^ l - 1) (2 ^ (l - 1) - 1) z
/-- Projecting $\check{Q}_{l,l-1}(z, \cdot)$ onto primary coordinates recovers
$\overline{K}_{l,l-1}((z_{1,1}, z_{2,1}), \cdot)$. -/
theorem map_primary_uldFourSyncKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) (z : FourPhaseSpace ι) :
    (uldFourSyncKernel b hb κ σ σSeq l z).map (fun w ↦ (w.1.1, w.2.1)) =
      uldCrossInitKernel b hb κ σ σSeq l (z.1.1, z.2.1) := by
  have hm_proj : Measurable (fun w : FourPhaseSpace ι ↦ (w.1.1, w.2.1)) :=
    measurable_fst.prodMap measurable_fst
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [uldFourSyncKernel_def]; simp only [↓reduceIte, Kernel.parallelComp_apply]
    rw [show (fun w : FourPhaseSpace ι ↦ (w.1.1, w.2.1)) = Prod.map Prod.fst Prod.fst from rfl,
      ← Measure.map_prod_map _ _ measurable_fst measurable_fst, ← Measure.fst, ← Measure.fst,
      (isCoupling_uldSyncKernel b hb κ σ σSeq 0 z.1).fst_eq,
      (isCoupling_uldSyncKernel b hb κ σ σSeq 0 z.2).fst_eq,
      uldCrossInitKernel_zero, Kernel.parallelComp_apply]
  · rw [uldFourSyncKernel_apply_of_one_le b hb κ σ σSeq hl, uldFourSyncStepsKernel_apply,
      uldCrossInitKernel_apply_of_one_le b hb κ σ σSeq hl]
    have hm_four : Measurable (fun ω : ℕ → PhaseSpace ι ↦
        ((uldEulerTraj b κ (dyadicStep l) (σSeq l) σ z.1.1 ω (2 ^ l),
            uldEulerTraj b κ (dyadicStep l) (σSeq l) σ z.1.2 ω (2 ^ l)),
          (uldEulerTraj b κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ z.2.1
              (concatCoarseNoiseSeq ω) (2 ^ (l - 1)),
            uldEulerTraj b κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ z.2.2
              (concatCoarseNoiseSeq ω) (2 ^ (l - 1))))) :=
      ((measurable_uldEulerTraj hb κ _ _ _ z.1.1 _).prodMk
        (measurable_uldEulerTraj hb κ _ _ _ z.1.2 _)).prodMk
        (((measurable_uldEulerTraj hb κ _ _ _ z.2.1 _).comp
            measurable_concatCoarseNoiseSeq).prodMk
          ((measurable_uldEulerTraj hb κ _ _ _ z.2.2 _).comp measurable_concatCoarseNoiseSeq))
    rw [Measure.map_map hm_proj hm_four]; rfl
/-- Zero fine-level meeting probability of $\check{Q}_{l,l-1}$ when $z_{1,1} \ne z_{1,2}$ and the
level-$l$ drift is injective. -/
theorem uldFourSyncKernel_fine_meeting_eq_zero (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (hinj : Function.Injective (uldEulerDrift b κ (dyadicStep l)))
    {z : FourPhaseSpace ι} (hne : z.1.1 ≠ z.1.2) :
    uldFourSyncKernel b hb κ σ σSeq l z {w | w.1.1 = w.1.2} = 0 := by
  change uldFourSyncKernel b hb κ σ σSeq l z (Prod.fst ⁻¹' diagonal (PhaseSpace ι)) = 0
  rw [← Measure.fst_apply measurableSet_diagonal,
    (isCoupling_uldFourSyncKernel b hb κ σ σSeq l z).fst_eq]
  exact uldSyncKernel_diagonal_eq_zero_of_injective_drift b hb κ σ σSeq l hinj hne
/-- Zero coarse-level meeting probability of $\check{Q}_{l,l-1}$ when $z_{2,1} \ne z_{2,2}$ and
the level-$(l-1)$ drift is injective. -/
theorem uldFourSyncKernel_coarse_meeting_eq_zero (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (hinj : Function.Injective (uldEulerDrift b κ (dyadicStep (l - 1))))
    {z : FourPhaseSpace ι} (hne : z.2.1 ≠ z.2.2) :
    uldFourSyncKernel b hb κ σ σSeq l z {w | w.2.1 = w.2.2} = 0 := by
  change uldFourSyncKernel b hb κ σ σSeq l z (Prod.snd ⁻¹' diagonal (PhaseSpace ι)) = 0
  rw [← Measure.snd_apply measurableSet_diagonal,
    (isCoupling_uldFourSyncKernel b hb κ σ σSeq l z).snd_eq]
  exact uldSyncKernel_diagonal_eq_zero_of_injective_drift b hb κ σ σSeq (l - 1) hinj hne
end FourSyncAPI
end FourSyncKernels

/-! ### 4. Four-Chain Synchronous Pairwise Reflection Kernel $\check{P}_{l,l-1}$ -/

section FourMaximalKernel
variable {ι : Type*} [Fintype ι]
/-- One-step four-chain synchronous pairwise reflection Gaussian coupling kernel on
$\mathsf{U}^4$. -/
noncomputable def uldFourStepReflectionKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ ΔF σPosF ΔC σPosC σ : ℝ) :
    Kernel (FourPhaseSpace ι) (FourPhaseSpace ι) :=
  let mF := (phaseEquivSum ι).continuous.measurable.comp (measurable_uldEulerDrift hb κ ΔF)
  let mC := (phaseEquivSum ι).continuous.measurable.comp (measurable_uldEulerDrift hb κ ΔC)
  ((syncPairwiseReflectionKernel (uldNoiseScaleCLE ι ΔF σPosF σ)
      (uldNoiseScaleCLE ι ΔC σPosC σ)).comap
    (Prod.map (Prod.map (phaseEquivSum ι ∘ uldEulerDrift b κ ΔF)
        (phaseEquivSum ι ∘ uldEulerDrift b κ ΔF))
      (Prod.map (phaseEquivSum ι ∘ uldEulerDrift b κ ΔC)
        (phaseEquivSum ι ∘ uldEulerDrift b κ ΔC)))
    ((mF.prodMap mF).prodMap (mC.prodMap mC))).map
    (Prod.map (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm)
      (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm))

section FourStepReflectionAPI
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldFourStepReflectionKernel_def (κ ΔF σPosF ΔC σPosC σ : ℝ) :
    uldFourStepReflectionKernel b hb κ ΔF σPosF ΔC σPosC σ =
      let mF := (phaseEquivSum ι).continuous.measurable.comp (measurable_uldEulerDrift hb κ ΔF)
      let mC := (phaseEquivSum ι).continuous.measurable.comp (measurable_uldEulerDrift hb κ ΔC)
      ((syncPairwiseReflectionKernel (uldNoiseScaleCLE ι ΔF σPosF σ)
          (uldNoiseScaleCLE ι ΔC σPosC σ)).comap
        (Prod.map (Prod.map (phaseEquivSum ι ∘ uldEulerDrift b κ ΔF)
            (phaseEquivSum ι ∘ uldEulerDrift b κ ΔF))
          (Prod.map (phaseEquivSum ι ∘ uldEulerDrift b κ ΔC)
            (phaseEquivSum ι ∘ uldEulerDrift b κ ΔC)))
        ((mF.prodMap mF).prodMap (mC.prodMap mC))).map
        (Prod.map (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm)
          (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm)) := by rfl
@[simp] theorem uldFourStepReflectionKernel_apply (κ ΔF σPosF ΔC σPosC σ : ℝ)
    (z : FourPhaseSpace ι) :
    uldFourStepReflectionKernel b hb κ ΔF σPosF ΔC σPosC σ z =
      (syncPairwiseReflectionKernel (uldNoiseScaleCLE ι ΔF σPosF σ)
          (uldNoiseScaleCLE ι ΔC σPosC σ)
        ((phaseEquivSum ι (uldEulerDrift b κ ΔF z.1.1),
            phaseEquivSum ι (uldEulerDrift b κ ΔF z.1.2)),
          (phaseEquivSum ι (uldEulerDrift b κ ΔC z.2.1),
            phaseEquivSum ι (uldEulerDrift b κ ΔC z.2.2)))).map
        (Prod.map (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm)
          (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm)) := by
  have hm := (phaseEquivSum ι).symm.continuous.measurable
  rw [uldFourStepReflectionKernel_def,
    Kernel.map_apply _ ((hm.prodMap hm).prodMap (hm.prodMap hm)), Kernel.comap_apply]; rfl
instance instIsMarkovKernelUldFourStepReflectionKernel (κ ΔF σPosF ΔC σPosC σ : ℝ) :
    IsMarkovKernel (uldFourStepReflectionKernel b hb κ ΔF σPosF ΔC σPosC σ) := by
  refine ⟨fun z ↦ ?_⟩; have hm := (phaseEquivSum ι).symm.continuous.measurable
  rw [uldFourStepReflectionKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    ((hm.prodMap hm).prodMap (hm.prodMap hm)).aemeasurable).mpr inferInstance
/-- `uldFourStepReflectionKernel` couples fine and coarse one-step reflection-maximal kernels. -/
theorem isCoupling_uldFourStepReflectionKernel (κ ΔF σPosF ΔC σPosC σ : ℝ)
    (z : FourPhaseSpace ι) :
    IsCoupling (uldFourStepReflectionKernel b hb κ ΔF σPosF ΔC σPosC σ z)
      (uldStepReflectionKernel b hb κ ΔF σPosF σ z.1)
      (uldStepReflectionKernel b hb κ ΔC σPosC σ z.2) := by
  have hm := (phaseEquivSum ι).symm.continuous.measurable
  rw [uldFourStepReflectionKernel_apply, uldStepReflectionKernel_apply,
    uldStepReflectionKernel_apply]
  exact (isCoupling_syncPairwiseReflectionKernel (uldNoiseScaleCLE ι ΔF σPosF σ)
    (uldNoiseScaleCLE ι ΔC σPosC σ) _).map (hm.prodMap hm) (hm.prodMap hm)
end FourStepReflectionAPI

variable [DecidableEq ι]
/-- Unit-time four-chain reflection-maximal coupling kernel $\check{P}_{l,l-1}$ on $\mathsf{U}^4$.
-/
noncomputable def uldFourMaximalKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (FourPhaseSpace ι) (FourPhaseSpace ι) :=
  uldFourStepReflectionKernel b hb κ (dyadicStep l) (σSeq l) (dyadicStep (l - 1)) (σSeq (l - 1)) σ
    ∘ₖ uldFourSyncPreKernel b hb κ σ σSeq l

section FourMaximalAPI
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldFourMaximalKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldFourMaximalKernel b hb κ σ σSeq l =
      uldFourStepReflectionKernel b hb κ (dyadicStep l) (σSeq l)
          (dyadicStep (l - 1)) (σSeq (l - 1)) σ ∘ₖ
        uldFourSyncPreKernel b hb κ σ σSeq l := by rfl
theorem uldFourMaximalKernel_apply (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) (z : FourPhaseSpace ι) :
    uldFourMaximalKernel b hb κ σ σSeq l z =
      uldFourStepReflectionKernel b hb κ (dyadicStep l) (σSeq l)
          (dyadicStep (l - 1)) (σSeq (l - 1)) σ ∘ₘ
        uldFourSyncPreKernel b hb κ σ σSeq l z := by
  rw [uldFourMaximalKernel_def, Kernel.comp_apply]
instance instIsMarkovKernelUldFourMaximalKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldFourMaximalKernel b hb κ σ σSeq l) := by
  rw [uldFourMaximalKernel_def]; infer_instance
/-- `condPairwiseCouplingMeasure` of `uldFourSyncPreKernel` and `uldFourStepReflectionKernel`
couples the fine and coarse two-target conditional couplings. -/
theorem isCoupling_condPairwiseCouplingMeasure_uldFour (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (z : FourPhaseSpace ι) :
    IsCoupling
      (condPairwiseCouplingMeasure (uldFourSyncPreKernel b hb κ σ σSeq l z)
        (uldFourStepReflectionKernel b hb κ (dyadicStep l) (σSeq l)
          (dyadicStep (l - 1)) (σSeq (l - 1)) σ))
      (condCouplingMeasure (uldSyncPreKernel b hb κ σ σSeq l z.1)
        (uldStepReflectionKernel b hb κ (dyadicStep l) (σSeq l) σ))
      (condCouplingMeasure (uldSyncPreKernel b hb κ σ σSeq (l - 1) z.2)
        (uldStepReflectionKernel b hb κ (dyadicStep (l - 1)) (σSeq (l - 1)) σ)) :=
  isCoupling_condPairwiseCouplingMeasure (isCoupling_uldFourSyncPreKernel b hb κ σ σSeq l z)
    (isCoupling_uldFourStepReflectionKernel b hb κ (dyadicStep l) (σSeq l)
      (dyadicStep (l - 1)) (σSeq (l - 1)) σ)
/-- Marginal coupling property of $\check{P}_{l,l-1}$ with respect to $\check{P}_l$ and
$\check{P}_{l-1}$. -/
theorem isCoupling_uldFourMaximalKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) (z : FourPhaseSpace ι) :
    IsCoupling (uldFourMaximalKernel b hb κ σ σSeq l z)
      (uldMaximalKernel b hb κ σ σSeq l z.1) (uldMaximalKernel b hb κ σ σSeq (l - 1) z.2) := by
  rw [uldFourMaximalKernel_apply, uldMaximalKernel_apply, uldMaximalKernel_apply]
  exact isCoupling_comp_of_forall_isCoupling (isCoupling_uldFourSyncPreKernel b hb κ σ σSeq l z)
    (isCoupling_uldFourStepReflectionKernel b hb κ (dyadicStep l) (σSeq l)
      (dyadicStep (l - 1)) (σSeq (l - 1)) σ)
/-- State-independent positive fine-level meeting probability under $\check{P}_{l,l-1}(z, \cdot)$.
-/
theorem uldFourMaximalKernel_fine_meeting_pos (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (z : FourPhaseSpace ι) :
    0 < uldFourMaximalKernel b hb κ σ σSeq l z {w | w.1.1 = w.1.2} := by
  change 0 < uldFourMaximalKernel b hb κ σ σSeq l z (Prod.fst ⁻¹' diagonal (PhaseSpace ι))
  rw [← Measure.fst_apply measurableSet_diagonal,
    (isCoupling_uldFourMaximalKernel b hb κ σ σSeq l z).fst_eq]
  exact uldMaximalKernel_diagonal_pos b hb κ σ σSeq l z.1
/-- State-independent positive coarse-level meeting probability under
$\check{P}_{l,l-1}(z, \cdot)$. -/
theorem uldFourMaximalKernel_coarse_meeting_pos (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (z : FourPhaseSpace ι) :
    0 < uldFourMaximalKernel b hb κ σ σSeq l z {w | w.2.1 = w.2.2} := by
  change 0 < uldFourMaximalKernel b hb κ σ σSeq l z (Prod.snd ⁻¹' diagonal (PhaseSpace ι))
  rw [← Measure.snd_apply measurableSet_diagonal,
    (isCoupling_uldFourMaximalKernel b hb κ σ σSeq l z).snd_eq]
  exact uldMaximalKernel_diagonal_pos b hb κ σ σSeq (l - 1) z.2
end FourMaximalAPI
end FourMaximalKernel

/-! ### 5. State-Dependent Mixture Kernel $\check{K}_{l,l-1}$, Faithfulness, and Estimators -/

section FourCoupledAndFaithfulness
/-- Clamped convex-combination weight $\max(0, \min(1, \alpha)) \in [0, 1]$. -/
def clampedMixWeight (α : ℝ) : ℝ := max 0 (min 1 α)
lemma clampedMixWeight_def (α : ℝ) : clampedMixWeight α = max 0 (min 1 α) := by rfl
theorem clampedMixWeight_nonneg (α : ℝ) : 0 ≤ clampedMixWeight α := le_max_left 0 (min 1 α)
theorem clampedMixWeight_le_one (α : ℝ) : clampedMixWeight α ≤ 1 :=
  max_le zero_le_one (min_le_left 1 α)
@[simp] theorem clampedMixWeight_of_mem_Icc {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    clampedMixWeight α = α := by rw [clampedMixWeight_def, min_eq_right h1, max_eq_right h0]
private lemma ofReal_clampedMixWeight_add_sub (α : ℝ) :
    ENNReal.ofReal (clampedMixWeight α) + ENNReal.ofReal (1 - clampedMixWeight α) = 1 := by
  rw [← ENNReal.ofReal_add (clampedMixWeight_nonneg α)
    (sub_nonneg.mpr (clampedMixWeight_le_one α)), add_sub_cancel, ENNReal.ofReal_one]
/-- Double diagonal $D^2 = \{z : z_{1,1} = z_{1,2} \wedge z_{2,1} = z_{2,2}\}$ on $U^4$. -/
def doubleDiag (U : Type*) : Set ((U × U) × (U × U)) :=
  {z : (U × U) × (U × U) | z.1.1 = z.1.2 ∧ z.2.1 = z.2.2}
lemma doubleDiag_def (U : Type*) :
    doubleDiag U = {z : (U × U) × (U × U) | z.1.1 = z.1.2 ∧ z.2.1 = z.2.2} := by rfl
@[simp] theorem mem_doubleDiag_iff {U : Type*} {z : (U × U) × (U × U)} :
    z ∈ doubleDiag U ↔ z.1.1 = z.1.2 ∧ z.2.1 = z.2.2 := by rfl
theorem measurableSet_doubleDiag {U : Type*} [MeasurableSpace U] [MeasurableEq U] :
    MeasurableSet (doubleDiag U) :=
  (measurableSet_diagonal.preimage measurable_fst).inter
    (measurableSet_diagonal.preimage measurable_snd)

section FourCoupledDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Clamped single-level coupled kernel agreeing with `uldCoupledKernel` on $\alpha \in [0, 1]$
and carrying an unconditional `IsMarkovKernel` instance. -/
noncomputable def uldClampedCoupledKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ) :
    Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι) :=
  uldCoupledKernel b hb κ σ σSeq (clampedMixWeight α) l
/-- State-dependent four-chain coupled kernel $\check{K}_{l,l-1}$ equal to $\check{Q}_{l,l-1}$ on
$D^2$ and $\alpha\,\check{Q}_{l,l-1} + (1 - \alpha)\,\check{P}_{l,l-1}$ on $(D^2)^c$. -/
noncomputable def uldFourCoupledKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ) :
    Kernel (FourPhaseSpace ι) (FourPhaseSpace ι) :=
  @Kernel.piecewise _ _ _ _ (doubleDiag (PhaseSpace ι))
    (fun _ ↦ Classical.propDecidable _) (measurableSet_doubleDiag (U := PhaseSpace ι))
    (uldFourSyncKernel b hb κ σ σSeq l)
    (kernelSMul (ENNReal.ofReal (clampedMixWeight α)) (uldFourSyncKernel b hb κ σ σSeq l) +
      kernelSMul (ENNReal.ofReal (1 - clampedMixWeight α)) (uldFourMaximalKernel b hb κ σ σSeq l))
/-- Four-chain lagged initial coupling measure $\overline{\nu}_{l,l-1}$. -/
noncomputable def uldFourChainInit (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheckPair : Measure (FourPhaseSpace ι)) : Measure (FourPhaseSpace ι) :=
  fourChainLaggedInit νCheckPair (uldCrossInitKernel b hb κ σ σSeq l)

section FourCoupledKernelAPI
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldClampedCoupledKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ) :
    uldClampedCoupledKernel b hb κ σ σSeq α l =
      uldCoupledKernel b hb κ σ σSeq (clampedMixWeight α) l := by rfl
@[simp] theorem uldClampedCoupledKernel_eq_uldCoupledKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (l : ℕ) :
    uldClampedCoupledKernel b hb κ σ σSeq α l = uldCoupledKernel b hb κ σ σSeq α l := by
  rw [uldClampedCoupledKernel_def, clampedMixWeight_of_mem_Icc h0 h1]
instance instIsMarkovKernelUldClampedCoupledKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ) :
    IsMarkovKernel (uldClampedCoupledKernel b hb κ σ σSeq α l) :=
  isMarkovKernel_uldCoupledKernel b hb κ σ σSeq (clampedMixWeight_nonneg α)
    (clampedMixWeight_le_one α) l
lemma uldFourCoupledKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ) :
    uldFourCoupledKernel b hb κ σ σSeq α l =
      @Kernel.piecewise _ _ _ _ (doubleDiag (PhaseSpace ι))
        (fun _ ↦ Classical.propDecidable _) (measurableSet_doubleDiag (U := PhaseSpace ι))
        (uldFourSyncKernel b hb κ σ σSeq l)
        (kernelSMul (ENNReal.ofReal (clampedMixWeight α)) (uldFourSyncKernel b hb κ σ σSeq l) +
          kernelSMul (ENNReal.ofReal (1 - clampedMixWeight α))
            (uldFourMaximalKernel b hb κ σ σSeq l)) := by rfl
/-- On $D^2$, $\check{K}_{l,l-1}(z, \cdot) = \check{Q}_{l,l-1}(z, \cdot)$. -/
theorem uldFourCoupledKernel_apply_of_mem (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ)
    {z : FourPhaseSpace ι} (hz : z ∈ doubleDiag (PhaseSpace ι)) :
    uldFourCoupledKernel b hb κ σ σSeq α l z = uldFourSyncKernel b hb κ σ σSeq l z := by
  classical
  rw [uldFourCoupledKernel_def, Kernel.piecewise_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
/-- Outside $D^2$ for $\alpha \in [0, 1]$, $\check{K}_{l,l-1}(z, \cdot) =
\alpha\,\check{Q}_{l,l-1}(z, \cdot) + (1 - \alpha)\,\check{P}_{l,l-1}(z, \cdot)$. -/
theorem uldFourCoupledKernel_apply_of_not_mem (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l : ℕ) {z : FourPhaseSpace ι}
    (hz : z ∉ doubleDiag (PhaseSpace ι)) :
    uldFourCoupledKernel b hb κ σ σSeq α l z =
      ENNReal.ofReal α • uldFourSyncKernel b hb κ σ σSeq l z +
        ENNReal.ofReal (1 - α) • uldFourMaximalKernel b hb κ σ σSeq l z := by
  classical
  rw [uldFourCoupledKernel_def, Kernel.piecewise_apply, ite_eq_right_iff.mpr fun h ↦ (hz h).elim,
    FunLike.coe_add, Pi.add_apply, kernelSMul_apply, kernelSMul_apply,
    clampedMixWeight_of_mem_Icc hα0 hα1]
instance instIsMarkovKernelUldFourCoupledKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ) :
    IsMarkovKernel (uldFourCoupledKernel b hb κ σ σSeq α l) := by
  classical
  refine ⟨fun z ↦ ?_⟩; rw [uldFourCoupledKernel_def, Kernel.piecewise_apply]; split_ifs
  · infer_instance
  · exact ⟨by simp only [FunLike.coe_add, Pi.add_apply, kernelSMul_apply, FunLike.coe_smul,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, ofReal_clampedMixWeight_add_sub]⟩
/-- Master marginal coupling theorem: for every $z \in \mathsf{U}^4$,
$\check{K}_{l,l-1}(z, \cdot)$ couples $\check{K}_l(z_1, \cdot)$ and
$\check{K}_{l-1}(z_2, \cdot)$. -/
theorem isCoupling_uldFourCoupledKernel (κ : ℝ) {σ : ℝ} (hσ : 0 < σ) {σSeq : ℕ → ℝ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l) (hσl1 : 0 < σSeq (l - 1))
    (z : FourPhaseSpace ι) :
    IsCoupling (uldFourCoupledKernel b hb κ σ σSeq α l z)
      (uldCoupledKernel b hb κ σ σSeq α l z.1)
      (uldCoupledKernel b hb κ σ σSeq α (l - 1) z.2) := by
  by_cases hz : z ∈ doubleDiag (PhaseSpace ι)
  · rw [uldFourCoupledKernel_apply_of_mem b hb κ σ σSeq α l hz]
    rcases z with ⟨⟨uF, uTildeF⟩, ⟨uC, uTildeC⟩⟩
    obtain ⟨h1, h2⟩ := mem_doubleDiag_iff.mp hz; dsimp only at h1 h2; subst h1 h2
    have hc := isCoupling_uldFourSyncKernel b hb κ σ σSeq l ((uF, uF), (uC, uC))
    rwa [uldSyncKernel_self, uldSyncKernel_self,
      ← uldCoupledKernel_self b hb κ hσ hα0 hα1 hσl uF,
      ← uldCoupledKernel_self b hb κ hσ hα0 hα1 hσl1 uC] at hc
  · rw [uldFourCoupledKernel_apply_of_not_mem b hb κ σ σSeq hα0 hα1 l hz,
      uldCoupledKernel_apply, uldCoupledKernel_apply]
    exact ((isCoupling_uldFourSyncKernel b hb κ σ σSeq l z).smul (ENNReal.ofReal α)).add
      ((isCoupling_uldFourMaximalKernel b hb κ σ σSeq l z).smul (ENNReal.ofReal (1 - α)))
/-- Master marginal coupling corollary under `IsPosRegNoiseSeq σSeq`. -/
theorem isCoupling_uldFourCoupledKernel_of_posReg (κ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {σSeq : ℕ → ℝ} (hσSeq : IsPosRegNoiseSeq σSeq) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (l : ℕ) (z : FourPhaseSpace ι) :
    IsCoupling (uldFourCoupledKernel b hb κ σ σSeq α l z)
      (uldCoupledKernel b hb κ σ σSeq α l z.1)
      (uldCoupledKernel b hb κ σ σSeq α (l - 1) z.2) :=
  isCoupling_uldFourCoupledKernel b hb κ hσ hα0 hα1
    ((isPosRegNoiseSeq_iff.mp hσSeq).2 l) ((isPosRegNoiseSeq_iff.mp hσSeq).2 (l - 1)) z
/-- Outside $D^2$ with $\alpha \in [0, 1)$, $\check{K}_{l,l-1}(z, \cdot)$ has positive meeting
probability on both levels $l$ and $l - 1$. -/
theorem uldFourCoupledKernel_meeting_pos_of_not_mem (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (l : ℕ) {z : FourPhaseSpace ι}
    (hz : z ∉ doubleDiag (PhaseSpace ι)) :
    0 < uldFourCoupledKernel b hb κ σ σSeq α l z {w | w.1.1 = w.1.2} ∧
      0 < uldFourCoupledKernel b hb κ σ σSeq α l z {w | w.2.1 = w.2.2} := by
  rw [uldFourCoupledKernel_apply_of_not_mem b hb κ σ σSeq hα0 hα1.le l hz]
  have hc_pos : 0 < ENNReal.ofReal (1 - α) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hα1)
  refine ⟨?_, ?_⟩ <;> simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  · exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne'
      (uldFourMaximalKernel_fine_meeting_pos b hb κ σ σSeq l z).ne') le_add_self
  · exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne'
      (uldFourMaximalKernel_coarse_meeting_pos b hb κ σ σSeq l z).ne') le_add_self
lemma uldFourChainInit_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheckPair : Measure (FourPhaseSpace ι)) :
    uldFourChainInit b hb κ σ σSeq l νCheckPair =
      fourChainLaggedInit νCheckPair (uldCrossInitKernel b hb κ σ σSeq l) := by rfl
instance instSFiniteUldFourChainInit (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheckPair : Measure (FourPhaseSpace ι)) [SFinite νCheckPair] :
    SFinite (uldFourChainInit b hb κ σ σSeq l νCheckPair) := by
  rw [uldFourChainInit_def]; infer_instance
instance instIsFiniteMeasureUldFourChainInit (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheckPair : Measure (FourPhaseSpace ι)) [IsFiniteMeasure νCheckPair] :
    IsFiniteMeasure (uldFourChainInit b hb κ σ σSeq l νCheckPair) := by
  rw [uldFourChainInit_def]; infer_instance
instance instIsProbabilityMeasureUldFourChainInit (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheckPair : Measure (FourPhaseSpace ι)) [IsProbabilityMeasure νCheckPair] :
    IsProbabilityMeasure (uldFourChainInit b hb κ σ σSeq l νCheckPair) := by
  rw [uldFourChainInit_def]; infer_instance
/-- $\overline{\nu}_{l,l-1}$ couples $\overline{\nu}_l$ and $\overline{\nu}_{l-1}$. -/
theorem isCoupling_uldFourChainInit (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    {νCheckPair : Measure (FourPhaseSpace ι)}
    {νCheckF νCheckC : Measure (PhaseSpace ι × PhaseSpace ι)}
    (hν : IsCoupling νCheckPair νCheckF νCheckC) :
    IsCoupling (uldFourChainInit b hb κ σ σSeq l νCheckPair)
      (uldSingleLevelInit b hb κ σ σSeq l νCheckF)
      (uldSingleLevelInit b hb κ σ σSeq (l - 1) νCheckC) := by
  rw [uldFourChainInit_def, uldSingleLevelInit_def, uldSingleLevelInit_def]
  exact isCoupling_fourChainLaggedInit hν (isCoupling_uldCrossInitKernel b hb κ σ σSeq l)
end FourCoupledKernelAPI
end FourCoupledDefs

/-- Path-space law of the four-chain coupled Markov process $(Z_{n,l,l-1})_{n \ge 0}$. -/
noncomputable def uldFourChainLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ)
    (α : ℝ) (l : ℕ) (νCheckPair : Measure (FourPhaseSpace ι)) :
    Measure (ℕ → FourPhaseSpace ι) :=
  markovChainLaw (uldFourChainInit b hb κ σ σSeq l νCheckPair)
    (uldFourCoupledKernel b hb κ σ σSeq α l)

section FourChainLawAndEstimators
private lemma isFaithfulPair_of_map_traj {U Ω : Type*} [MeasurableSpace U] [MeasurableEq U]
    [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure (ℕ → U × U)} {proj : Ω → ℕ → U × U}
    (hproj : Measurable proj) (hmap : P.map proj = Q)
    (hQ : IsFaithfulPair (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) Q) :
    IsFaithfulPair (fun n ω ↦ (proj ω n).1) (fun n ω ↦ (proj ω n).2) P := by
  rw [isFaithfulPair_iff] at hQ ⊢
  let S : Set (ℕ → U × U) :=
    {w | ∀ n : ℕ, coupledMeetingTime (fun m w' ↦ (w' m).1) (fun m w' ↦ (w' m).2) w ≤ (n : ℕ∞) →
      (w n).1 = (w n).2}
  have hS_meas : MeasurableSet S :=
    (show S = ⋂ n : ℕ,
        {w | coupledMeetingTime (fun m w' ↦ (w' m).1) (fun m w' ↦ (w' m).2) w ≤ (n : ℕ∞)}ᶜ ∪
          {w | (w n).1 = (w n).2} by ext w; simp [S, imp_iff_not_or]) ▸
      MeasurableSet.iInter fun n ↦
        (measurableSet_coupledMeetingTime_le_natCast (U := U)
          (fun m ↦ measurable_fst.comp (measurable_pi_apply m))
          (fun m ↦ measurable_snd.comp (measurable_pi_apply m)) n).compl.union
          (measurableSet_diagonal.preimage (measurable_pi_apply n))
  have hQ0 : Q Sᶜ = 0 := mem_ae_iff.mp hQ
  rw [← hmap, Measure.map_apply hproj hS_meas.compl] at hQ0
  exact mem_ae_iff.mpr (by convert hQ0 using 2; ext ω; simp [S]; rfl)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)

lemma uldFourChainLaw_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ)
    (νCheckPair : Measure (FourPhaseSpace ι)) :
    uldFourChainLaw b hb κ σ σSeq α l νCheckPair =
      markovChainLaw (uldFourChainInit b hb κ σ σSeq l νCheckPair)
        (uldFourCoupledKernel b hb κ σ σSeq α l) := by rfl
instance instIsProbabilityMeasureUldFourChainLaw (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ)
    (νCheckPair : Measure (FourPhaseSpace ι)) [IsProbabilityMeasure νCheckPair] :
    IsProbabilityMeasure (uldFourChainLaw b hb κ σ σSeq α l νCheckPair) := by
  rw [uldFourChainLaw_def]; infer_instance

variable (κ : ℝ) {σ : ℝ} {σSeq : ℕ → ℝ} {α : ℝ} {l : ℕ}
/-- Both-levels faithfulness for any four-chain Markov process evolving under $\check{K}_{l,l-1}$
from a finite initial measure. -/
theorem isFaithfulPair_both_markovChainLaw_uldFourCoupledKernel (hσ : 0 < σ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hσl : 0 < σSeq l) (hσl1 : 0 < σSeq (l - 1))
    (ρ : Measure (FourPhaseSpace ι)) [IsFiniteMeasure ρ] :
    IsFaithfulPair (fun n ω ↦ (ω n).1.1) (fun n ω ↦ (ω n).1.2)
        (markovChainLaw ρ (uldFourCoupledKernel b hb κ σ σSeq α l)) ∧
      IsFaithfulPair (fun n ω ↦ (ω n).2.1) (fun n ω ↦ (ω n).2.2)
        (markovChainLaw ρ (uldFourCoupledKernel b hb κ σ σSeq α l)) := by
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 (l - 1)
  have hK := isCoupling_uldFourCoupledKernel b hb κ hσ hα0 hα1 hσl hσl1
  exact ⟨isFaithfulPair_of_map_traj
      (measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m))
      (markovChainLaw_fourChain_map_fst ρ _ _ fun z ↦ (hK z).fst_eq)
      (isFaithfulPair_markovChainLaw_uldCoupledKernel b hb κ hσ hα0 hα1 hσl ρ.fst),
    isFaithfulPair_of_map_traj
      (measurable_pi_iff.mpr fun m ↦ measurable_snd.comp (measurable_pi_apply m))
      (markovChainLaw_fourChain_map_snd ρ _ _ fun z ↦ (hK z).snd_eq)
      (isFaithfulPair_markovChainLaw_uldCoupledKernel b hb κ hσ hα0 hα1 hσl1 ρ.snd)⟩
/-- Both-levels faithfulness for `uldFourChainLaw` initialized at $\overline{\nu}_{l,l-1}$. -/
theorem isFaithfulPair_both_uldFourChainLaw (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hσl : 0 < σSeq l) (hσl1 : 0 < σSeq (l - 1)) (νCheckPair : Measure (FourPhaseSpace ι))
    [IsFiniteMeasure νCheckPair] :
    IsFaithfulPair (fun n ω ↦ (ω n).1.1) (fun n ω ↦ (ω n).1.2)
        (uldFourChainLaw b hb κ σ σSeq α l νCheckPair) ∧
      IsFaithfulPair (fun n ω ↦ (ω n).2.1) (fun n ω ↦ (ω n).2.2)
        (uldFourChainLaw b hb κ σ σSeq α l νCheckPair) :=
  uldFourChainLaw_def b hb κ σ σSeq α l νCheckPair ▸
    isFaithfulPair_both_markovChainLaw_uldFourCoupledKernel b hb κ hσ hα0 hα1 hσl hσl1 _
/-- Fine-level trajectory projection of `uldFourChainLaw` equals `uldSingleLevelChainLaw` at $l$.
-/
theorem map_fst_uldFourChainLaw (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hσl : 0 < σSeq l)
    (hσl1 : 0 < σSeq (l - 1)) {νCheckPair : Measure (FourPhaseSpace ι)}
    [IsFiniteMeasure νCheckPair] {νCheckF νCheckC : Measure (PhaseSpace ι × PhaseSpace ι)}
    (hν : IsCoupling νCheckPair νCheckF νCheckC) :
    (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).map (fun ω n ↦ (ω n).1) =
      uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheckF := by
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
  rw [uldFourChainLaw_def, uldSingleLevelChainLaw_def,
    markovChainLaw_fourChain_map_fst _ _ _
      (fun z ↦ (isCoupling_uldFourCoupledKernel b hb κ hσ hα0 hα1 hσl hσl1 z).fst_eq),
    (isCoupling_uldFourChainInit b hb κ σ σSeq l hν).fst_eq]
/-- Coarse-level trajectory projection of `uldFourChainLaw` equals `uldSingleLevelChainLaw` at
$l - 1$. -/
theorem map_snd_uldFourChainLaw (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hσl : 0 < σSeq l)
    (hσl1 : 0 < σSeq (l - 1)) {νCheckPair : Measure (FourPhaseSpace ι)}
    [IsFiniteMeasure νCheckPair] {νCheckF νCheckC : Measure (PhaseSpace ι × PhaseSpace ι)}
    (hν : IsCoupling νCheckPair νCheckF νCheckC) :
    (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).map (fun ω n ↦ (ω n).2) =
      uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 (l - 1) νCheckC := by
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 (l - 1)
  rw [uldFourChainLaw_def, uldSingleLevelChainLaw_def,
    markovChainLaw_fourChain_map_snd _ _ _
      (fun z ↦ (isCoupling_uldFourCoupledKernel b hb κ hσ hα0 hα1 hσl hσl1 z).snd_eq),
    (isCoupling_uldFourChainInit b hb κ σ σSeq l hν).snd_eq]
/-- Exact step-$n$ marginals for all four coordinates of `uldFourChainLaw`. -/
theorem uldFourChainLaw_marginals (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hσl : 0 < σSeq l)
    (hσl1 : 0 < σSeq (l - 1)) {νCheckPair : Measure (FourPhaseSpace ι)}
    [IsFiniteMeasure νCheckPair] {νCheckF νCheckC : Measure (PhaseSpace ι × PhaseSpace ι)}
    (hνPair : IsCoupling νCheckPair νCheckF νCheckC) {νF νC : Measure (PhaseSpace ι)}
    (hνF : IsCoupling νCheckF νF νF) (hνC : IsCoupling νCheckC νC νC) (n : ℕ) :
    (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).map (fun ω ↦ (ω n).1.1) =
        (uldRegUnitKernel b hb κ σ σSeq l ^ (n + 1)) ∘ₘ νF ∧
      (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).map (fun ω ↦ (ω n).1.2) =
        (uldRegUnitKernel b hb κ σ σSeq l ^ n) ∘ₘ νF ∧
      (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).map (fun ω ↦ (ω n).2.1) =
        (uldRegUnitKernel b hb κ σ σSeq (l - 1) ^ (n + 1)) ∘ₘ νC ∧
      (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).map (fun ω ↦ (ω n).2.2) =
        (uldRegUnitKernel b hb κ σ σSeq (l - 1) ^ n) ∘ₘ νC := by
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 (l - 1)
  have hKBar := isCoupling_uldCrossInitKernel b hb κ σ σSeq l
  have hKPair := isCoupling_uldFourCoupledKernel b hb κ hσ hα0 hα1 hσl hσl1
  have hKF := isCoupling_uldCoupledKernel b hb κ hσ hα0 hα1 hσl
  have hKC := isCoupling_uldCoupledKernel b hb κ hσ hα0 hα1 hσl1
  rw [uldFourChainLaw_def, uldFourChainInit_def]
  exact ⟨markovChainLaw_fourChainLaggedInit_map_fst_fst hνPair hνF hKBar
      (fun z ↦ (hKPair z).fst_eq) hKF n,
    markovChainLaw_fourChainLaggedInit_map_fst_snd hνPair hνF hKBar
      (fun z ↦ (hKPair z).fst_eq) hKF n,
    markovChainLaw_fourChainLaggedInit_map_snd_fst hνPair hνC hKBar
      (fun z ↦ (hKPair z).snd_eq) hKC n,
    markovChainLaw_fourChainLaggedInit_map_snd_snd hνPair hνC hKBar
      (fun z ↦ (hKPair z).snd_eq) hKC n⟩
private lemma singleLevel_pullback {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {proj : Ω → ℕ → PhaseSpace ι × PhaseSpace ι} (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {s : ℕ} (hσs : 0 < σSeq s) {νCheck : Measure (PhaseSpace ι × PhaseSpace ι)}
    {ν π_s : Measure (PhaseSpace ι)} [IsProbabilityMeasure ν] (hν : IsCoupling νCheck ν ν)
    (mp : MeasurePreserving proj P (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 s νCheck))
    {φ : PhaseSpace ι → ℝ} (hφ : IsBoundedMeasurable φ) {k m : ℕ} (hk : k ≤ m)
    (hconv : Tendsto (fun n ↦ ∫ ω, φ ((proj ω n).1) ∂P) atTop (𝓝 (measureEval π_s φ)))
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → P.real
      {ω | (n : ℕ∞) < coupledMeetingTime (fun j w ↦ (proj w j).1) (fun j w ↦ (proj w j).2) ω} ≤
        C * ρ ^ n) :
    MemLp (fun ω ↦ glynnRheeTimeAvgEstimator φ k m (fun j u ↦ (u j).1) (fun j u ↦ (u j).2)
        (proj ω)) 2 P ∧
      ∫ ω, glynnRheeTimeAvgEstimator φ k m (fun j u ↦ (u j).1) (fun j u ↦ (u j).2) (proj ω) ∂P =
        measureEval π_s φ := by
  have hconv' : Tendsto (fun n ↦ ∫ w, φ ((w n).1)
      ∂uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 s νCheck) atTop (𝓝 (measureEval π_s φ)) := by
    refine hconv.congr fun n ↦ ?_; rw [← mp.map_eq]
    have hsm : AEStronglyMeasurable (fun w : ℕ → PhaseSpace ι × PhaseSpace ι ↦ φ ((w n).1))
        (P.map proj) :=
      (hφ.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
    exact (integral_map mp.measurable.aemeasurable hsm).symm
  have hτ_meas : Measurable (coupledMeetingTime (U := PhaseSpace ι)
      (fun j (w' : ℕ → PhaseSpace ι × PhaseSpace ι) ↦ (w' j).1) (fun j w' ↦ (w' j).2)) :=
    measurable_coupledMeetingTime (U := PhaseSpace ι)
      (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
      (fun j ↦ measurable_snd.comp (measurable_pi_apply j))
  have htail' : ∀ n : ℕ, 1 ≤ n →
      (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 s νCheck).real
        {w | (n : ℕ∞) < coupledMeetingTime (fun j w' ↦ (w' j).1) (fun j w' ↦ (w' j).2) w} ≤
        C * ρ ^ n := fun n hn ↦ by
    rw [← mp.map_eq, measureReal_def, Measure.map_apply mp.measurable
      (measurableSet_natCast_lt_coupledMeetingTime hτ_meas n), ← measureReal_def]
    exact htail n hn
  obtain ⟨hLp, hint, -⟩ := singleLevel_timeAvg_unbiased_and_secondMoment b hb κ hσ hα0 hα1 hσs hν
    hφ hk hconv' hC hρ0 hρ1 htail'
  have hLp_map : MemLp (glynnRheeTimeAvgEstimator φ k m (fun j u ↦ (u j).1) (fun j u ↦ (u j).2)) 2
      (P.map proj) := mp.map_eq.symm ▸ hLp
  refine ⟨hLp.comp_measurePreserving mp, ?_⟩
  rw [← integral_map mp.measurable.aemeasurable hLp_map.aestronglyMeasurable, mp.map_eq, hint]
/-- Time-averaged level-increment estimator unbiasedness and $L^2$ integrability ($k \le m$). -/
theorem levelIncrement_timeAvg_unbiased_and_memLp (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hσl : 0 < σSeq l) (hσl1 : 0 < σSeq (l - 1)) {νCheckPair : Measure (FourPhaseSpace ι)}
    [IsProbabilityMeasure νCheckPair] {νCheckF νCheckC : Measure (PhaseSpace ι × PhaseSpace ι)}
    (hνPair : IsCoupling νCheckPair νCheckF νCheckC)
    {νF νC πF πC : Measure (PhaseSpace ι)} [IsProbabilityMeasure νF] [IsProbabilityMeasure νC]
    (hνF : IsCoupling νCheckF νF νF) (hνC : IsCoupling νCheckC νC νC)
    {φ : PhaseSpace ι → ℝ} (hφ : IsBoundedMeasurable φ) {k m : ℕ} (hk : k ≤ m)
    (hconvF : Tendsto (fun n ↦ ∫ ω, φ ((ω n).1.1)
      ∂uldFourChainLaw b hb κ σ σSeq α l νCheckPair) atTop (𝓝 (measureEval πF φ)))
    (hconvC : Tendsto (fun n ↦ ∫ ω, φ ((ω n).2.1)
      ∂uldFourChainLaw b hb κ σ σSeq α l νCheckPair) atTop (𝓝 (measureEval πC φ)))
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htailF : ∀ n : ℕ, 1 ≤ n → (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).real
      {ω | (n : ℕ∞) < coupledMeetingTime (fun j w ↦ (w j).1.1) (fun j w ↦ (w j).1.2) ω} ≤
        C * ρ ^ n)
    (htailC : ∀ n : ℕ, 1 ≤ n → (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).real
      {ω | (n : ℕ∞) < coupledMeetingTime (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2) ω} ≤
        C * ρ ^ n) :
    MemLp (glynnRheeTimeAvgIncrementEstimator φ k m (fun j w ↦ (w j).1.1) (fun j w ↦ (w j).1.2)
        (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2)) 2
        (uldFourChainLaw b hb κ σ σSeq α l νCheckPair) ∧
      ∫ ω, glynnRheeTimeAvgIncrementEstimator φ k m (fun j w ↦ (w j).1.1) (fun j w ↦ (w j).1.2)
          (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2) ω
          ∂uldFourChainLaw b hb κ σ σSeq α l νCheckPair =
        measureEval πF φ - measureEval πC φ := by
  have mpF : MeasurePreserving (fun ω n ↦ (ω n).1) (uldFourChainLaw b hb κ σ σSeq α l νCheckPair)
      (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheckF) :=
    ⟨measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_pi_apply n),
      map_fst_uldFourChainLaw b hb κ hσ hα0 hα1 hσl hσl1 hνPair⟩
  have mpC : MeasurePreserving (fun ω n ↦ (ω n).2) (uldFourChainLaw b hb κ σ σSeq α l νCheckPair)
      (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 (l - 1) νCheckC) :=
    ⟨measurable_pi_iff.mpr fun n ↦ measurable_snd.comp (measurable_pi_apply n),
      map_snd_uldFourChainLaw b hb κ hσ hα0 hα1 hσl hσl1 hνPair⟩
  obtain ⟨hLpF, hintF⟩ := singleLevel_pullback b hb κ hσ hα0 hα1 hσl hνF mpF hφ hk hconvF hC
    hρ0 hρ1 htailF
  obtain ⟨hLpC, hintC⟩ := singleLevel_pullback b hb κ hσ hα0 hα1 hσl1 hνC mpC hφ hk hconvC hC
    hρ0 hρ1 htailC
  have heq_inc : glynnRheeTimeAvgIncrementEstimator φ k m
      (fun j (w : ℕ → FourPhaseSpace ι) ↦ (w j).1.1)
      (fun j w ↦ (w j).1.2) (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2) =
      (fun ω ↦ glynnRheeTimeAvgEstimator φ k m (fun j u ↦ (u j).1) (fun j u ↦ (u j).2)
        (fun n ↦ (ω n).1)) -
      (fun ω ↦ glynnRheeTimeAvgEstimator φ k m (fun j u ↦ (u j).1) (fun j u ↦ (u j).2)
        (fun n ↦ (ω n).2)) :=
    funext fun ω ↦ glynnRheeTimeAvgIncrementEstimator_def _ _ _ _ _ _ _ ω
  rw [heq_inc]; refine ⟨hLpF.sub hLpC, ?_⟩
  rw [Pi.sub_def, integral_sub (hLpF.integrable one_le_two) (hLpC.integrable one_le_two),
    hintF, hintC]
/-- Standard level-increment estimator unbiasedness and $L^2$ integrability ($m = k$). -/
theorem levelIncrement_unbiased_and_memLp (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hσl : 0 < σSeq l) (hσl1 : 0 < σSeq (l - 1)) {νCheckPair : Measure (FourPhaseSpace ι)}
    [IsProbabilityMeasure νCheckPair] {νCheckF νCheckC : Measure (PhaseSpace ι × PhaseSpace ι)}
    (hνPair : IsCoupling νCheckPair νCheckF νCheckC)
    {νF νC πF πC : Measure (PhaseSpace ι)} [IsProbabilityMeasure νF] [IsProbabilityMeasure νC]
    (hνF : IsCoupling νCheckF νF νF) (hνC : IsCoupling νCheckC νC νC)
    {φ : PhaseSpace ι → ℝ} (hφ : IsBoundedMeasurable φ) (k : ℕ)
    (hconvF : Tendsto (fun n ↦ ∫ ω, φ ((ω n).1.1)
      ∂uldFourChainLaw b hb κ σ σSeq α l νCheckPair) atTop (𝓝 (measureEval πF φ)))
    (hconvC : Tendsto (fun n ↦ ∫ ω, φ ((ω n).2.1)
      ∂uldFourChainLaw b hb κ σ σSeq α l νCheckPair) atTop (𝓝 (measureEval πC φ)))
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htailF : ∀ n : ℕ, 1 ≤ n → (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).real
      {ω | (n : ℕ∞) < coupledMeetingTime (fun j w ↦ (w j).1.1) (fun j w ↦ (w j).1.2) ω} ≤
        C * ρ ^ n)
    (htailC : ∀ n : ℕ, 1 ≤ n → (uldFourChainLaw b hb κ σ σSeq α l νCheckPair).real
      {ω | (n : ℕ∞) < coupledMeetingTime (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2) ω} ≤
        C * ρ ^ n) :
    MemLp (glynnRheeIncrementEstimator φ k (fun j w ↦ (w j).1.1) (fun j w ↦ (w j).1.2)
        (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2)) 2
        (uldFourChainLaw b hb κ σ σSeq α l νCheckPair) ∧
      ∫ ω, glynnRheeIncrementEstimator φ k (fun j w ↦ (w j).1.1) (fun j w ↦ (w j).1.2)
          (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2) ω
          ∂uldFourChainLaw b hb κ σ σSeq α l νCheckPair =
        measureEval πF φ - measureEval πC φ := by
  have heq : glynnRheeTimeAvgIncrementEstimator φ k k
      (fun j (w : ℕ → FourPhaseSpace ι) ↦ (w j).1.1)
      (fun j w ↦ (w j).1.2) (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2) =
      glynnRheeIncrementEstimator φ k (fun j w ↦ (w j).1.1) (fun j w ↦ (w j).1.2)
        (fun j w ↦ (w j).2.1) (fun j w ↦ (w j).2.2) :=
    funext (glynnRheeTimeAvgIncrementEstimator_self φ k _ _ _ _)
  simpa only [heq] using levelIncrement_timeAvg_unbiased_and_memLp b hb κ hσ hα0 hα1 hσl hσl1
    hνPair hνF hνC hφ (le_rfl : k ≤ k) hconvF hconvC hC hρ0 hρ1 htailF htailC
end FourChainLawAndEstimators
end FourCoupledAndFaithfulness
end Papers.arxiv_2206_07202
