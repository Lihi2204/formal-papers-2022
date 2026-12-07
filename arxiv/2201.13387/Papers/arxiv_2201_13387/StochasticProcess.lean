module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxin Zhao, Boxiang Lyu, Mladen Kolar,
   "L-SVRG and L-Katyusha with Adaptive Sampling", arXiv:2201.13387 (v3),
   https://arxiv.org/abs/2201.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.TreeMeasure
public import Papers.arxiv_2201_13387.AdaOSMD
public import Papers.arxiv_2201_13387.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Filtered Stochastic Processes for AS-LSVRG, AS-LKatyusha, and Coupled `AdaOSMD`

Canonical discrete-time probability space, prefix filtration, adapted iterate trajectories,
conditional unbiasedness and variance identities, control-variate recursion, and coupled
`AdaOSMD` adaptive-sampling policies for `arXiv:2201.13387v3` (*L-SVRG and L-Katyusha with
Adaptive Sampling* by Boxin Zhao, Boxiang Lyu, and Mladen Kolar), proved under standard Lean
axioms.

At each iteration `t : ℕ`, a single stochastic draw consists of a component index `i_t : Fin n`
sampled from the history-adapted distribution `pPol (prefixList t ω)` together with an independent
loopless coin flip `b_t : Bool` of parameter `ρ ∈ [0, 1]`. The Ionescu–Tulcea path measure
`ProbabilityTheory.treePathMeasure` on `ℕ → Fin n × Bool` equipped with
`ProbabilityTheory.prefixFiltration (Fin n × Bool)` models both arbitrary adapted sampling
policies and the concrete `AdaOSMD`-driven policies of Algorithms 1–3.

## Main declarations

* `Papers.arxiv_2201_13387.stepTransProb`, `Papers.arxiv_2201_13387.samplingPathMeasure`:
  history-adapted joint transition kernel on `Fin n × Bool` and induced path probability measure
  on `ℕ → Fin n × Bool`.
* `Papers.arxiv_2201_13387.condExp_eval_succ`, `Papers.arxiv_2201_13387.condExp_vec_eval_succ`,
  `Papers.arxiv_2201_13387.integral_eval_succ`: one-step conditional and full expectation
  identities for history-and-draw observables in `ℝ` and in complete normed spaces.
* `Papers.arxiv_2201_13387.asLsvrgIterX`, `Papers.arxiv_2201_13387.asLsvrgIterW`,
  `Papers.arxiv_2201_13387.asLsvrgIterGrad`: adapted trajectory and stochastic gradient
  estimator of AS-LSVRG, with conditional unbiasedness (`condExp_asLsvrgIterGrad`,
  `condExp_inner_asLsvrgIterGrad`), conditional variance (`condExp_norm_asLsvrgIterGrad_sub_sq`),
  variance bounds (`condExp_norm_asLsvrgIterGrad_sub_sq_le`,
  `condExp_norm_asLsvrgIterGrad_sub_sq_le_controlVariate`), and control-variate recursion
  (`condExp_asLsvrg_controlVariateDist_succ_le`).
* `Papers.arxiv_2201_13387.asLkatyushaIterZ`, `Papers.arxiv_2201_13387.asLkatyushaIterV`,
  `Papers.arxiv_2201_13387.asLkatyushaIterW`, `Papers.arxiv_2201_13387.asLkatyushaIterX`,
  `Papers.arxiv_2201_13387.asLkatyushaIterGrad`: adapted trajectory and stochastic gradient
  estimator of AS-LKatyusha, with conditional unbiasedness, conditional variance, and snapshot
  potential recursion (`condExp_asLkatyusha_suboptimality_w_succ`).
* `Papers.arxiv_2201_13387.asLsvrgAdaOsmdPolicy`,
  `Papers.arxiv_2201_13387.asLkatyushaAdaOsmdPolicy`,
  `Papers.arxiv_2201_13387.cumVarianceBenefit`: coupled primal-`AdaOSMD` policies preserving
  `truncatedSimplex n α` membership at every history, and cumulative variance-reduction benefit
  $\Delta V$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2201.13387v3`):
* , : `asLsvrgIterX`, `asLsvrgIterW`,
  `asLsvrgIterGrad`, `asLsvrgAdaOsmdPolicy`.
* , : `asLkatyushaIterZ`,
  `asLkatyushaIterV`, `asLkatyushaIterW`, `asLkatyushaIterX`, `asLkatyushaIterGrad`,
  `asLkatyushaAdaOsmdPolicy`.
* : `cumVarianceBenefit`, `cumVarianceBenefit_oracle_nonneg`.
* : `condExp_norm_asLsvrgIterGrad_sub_sq`,
  `condExp_norm_asLsvrgIterGrad_sub_sq_le_controlVariate`,
  `condExp_norm_asLsvrgIterGrad_sub_sq_le`.
* : `condExp_asLsvrg_controlVariateDist_succ_le`.

## Formalization Notes

None in this module (both the stated suboptimality form and the sharper control-variate form of
 hold unconditionally under convexity and component smoothness).
-/

public section

noncomputable section

open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2201_13387

/-! ### 1. Adapted joint transition kernel and Ionescu–Tulcea path measure -/

section PathMeasure

/-- Joint one-step transition weight on `Fin n × Bool`: given history `hist`, draw index `ab.1`
with probability `pPol hist ab.1` and independent coin flip `ab.2` with `true`-probability `ρ`. -/
def stepTransProb {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ) (ρ : ℝ)
    (hist : List (Fin n × Bool)) (ab : Fin n × Bool) : ℝ :=
  pPol hist ab.1 * if ab.2 then ρ else 1 - ρ

theorem stepTransProb_def {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ) (ρ : ℝ)
    (hist : List (Fin n × Bool)) :
    stepTransProb pPol ρ hist = fun ab ↦ pPol hist ab.1 * if ab.2 then ρ else 1 - ρ := by rfl

@[simp, grind =]
theorem stepTransProb_apply {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ) (ρ : ℝ)
    (hist : List (Fin n × Bool)) (ab : Fin n × Bool) :
    stepTransProb pPol ρ hist ab = pPol hist ab.1 * if ab.2 then ρ else 1 - ρ := by rfl

/-- Nonnegativity of `stepTransProb` when `pPol hist` is a probability distribution and
`ρ ∈ [0, 1]`. -/
theorem stepTransProb_nonneg {n : ℕ} {pPol : List (Fin n × Bool) → Fin n → ℝ}
    (hpPol : ∀ hist, IsProbDist (pPol hist)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hist : List (Fin n × Bool)) (ab : Fin n × Bool) :
    0 ≤ stepTransProb pPol ρ hist ab := by
  rw [stepTransProb_apply]
  refine mul_nonneg ((hpPol hist).nonneg ab.1) ?_
  cases ab.2 <;> simp [hρ0, sub_nonneg.mpr hρ1]

/-- First-marginal summation: summing `stepTransProb` against an observable depending only on the
sampled index `ab.1` recovers the `pPol hist`-weighted sum. -/
theorem sum_stepTransProb_fst {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ) (ρ : ℝ)
    (hist : List (Fin n × Bool)) (φ : Fin n → ℝ) :
    ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab * φ ab.1 =
      ∑ i : Fin n, pPol hist i * φ i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [stepTransProb_apply]
  ring

/-- Vector-valued first-marginal summation over `Fin n × Bool`. -/
theorem sum_stepTransProb_fst_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (ρ : ℝ) (hist : List (Fin n × Bool))
    (φ : Fin n → E) :
    ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab • φ ab.1 =
      ∑ i : Fin n, pPol hist i • φ i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_bool, stepTransProb_apply, ↓reduceIte, Bool.false_eq_true, ← add_smul]
  congr 1
  ring

/-- Second-marginal summation: summing `stepTransProb` against an observable depending only on the
coin flip `ab.2` yields `ρ * ψ true + (1 - ρ) * ψ false`. -/
theorem sum_stepTransProb_snd {n : ℕ} {pPol : List (Fin n × Bool) → Fin n → ℝ}
    (hpPol : ∀ hist, IsProbDist (pPol hist)) (ρ : ℝ) (hist : List (Fin n × Bool))
    (ψ : Bool → ℝ) :
    ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab * ψ ab.2 =
      ρ * ψ true + (1 - ρ) * ψ false := by
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, stepTransProb_apply, ↓reduceIte, Bool.false_eq_true]
  have h1 : ∑ i : Fin n, pPol hist i * ρ * ψ true = ρ * ψ true := by
    simp only [mul_assoc, ← sum_mul, (hpPol hist).sum_eq_one, one_mul]
  have h2 : ∑ i : Fin n, pPol hist i * (1 - ρ) * ψ false = (1 - ρ) * ψ false := by
    simp only [mul_assoc, ← sum_mul, (hpPol hist).sum_eq_one, one_mul]
  rw [h1, h2]

/-- Total mass of `stepTransProb` over `Fin n × Bool` equals `1`. -/
theorem sum_stepTransProb {n : ℕ} {pPol : List (Fin n × Bool) → Fin n → ℝ}
    (hpPol : ∀ hist, IsProbDist (pPol hist)) (ρ : ℝ) (hist : List (Fin n × Bool)) :
    ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab = 1 := by
  simpa using sum_stepTransProb_snd hpPol ρ hist (fun _ ↦ 1)

/-- Canonical Ionescu–Tulcea path probability measure on `ℕ → Fin n × Bool` generated by adapted
sampling policy `pPol` and coin-flip parameter `ρ ∈ [0, 1]`. -/
def samplingPathMeasure {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ)
    (hpPol : ∀ hist, IsProbDist (pPol hist)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Measure (ℕ → Fin n × Bool) :=
  treePathMeasure (stepTransProb pPol ρ) (stepTransProb_nonneg hpPol hρ0 hρ1)
    (sum_stepTransProb hpPol ρ)

theorem samplingPathMeasure_def {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ)
    (hpPol : ∀ hist, IsProbDist (pPol hist)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    samplingPathMeasure pPol hpPol hρ0 hρ1 =
      treePathMeasure (stepTransProb pPol ρ) (stepTransProb_nonneg hpPol hρ0 hρ1)
        (sum_stepTransProb hpPol ρ) := by rfl

/-- `samplingPathMeasure` is a probability measure on `ℕ → Fin n × Bool`. -/
instance instIsProbabilityMeasure_samplingPathMeasure {n : ℕ}
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (hpPol : ∀ hist, IsProbDist (pPol hist))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (samplingPathMeasure pPol hpPol hρ0 hρ1) := by
  rw [samplingPathMeasure_def]
  infer_instance

private def evalLast {α β : Type*} (d : β) (G : List α → α → β) (u : List α) : β :=
  match u.reverse with
  | a :: rev => G rev.reverse a
  | [] => d

private lemma evalLast_append_singleton {α β : Type*} (d : β) (G : List α → α → β)
    (w : List α) (a : α) : evalLast d G (w ++ [a]) = G w a := by
  simp [evalLast]

private lemma evalLast_prefixList_succ {α β : Type*} (d : β) (G : List α → α → β)
    (t : ℕ) (ω : ℕ → α) :
    evalLast d G (prefixList (t + 1) ω) = G (prefixList t ω) (ω t) := by
  rw [prefixList_succ, evalLast_append_singleton]

/-- Every observable factoring through `prefixList t` into a normed space is Bochner integrable
under any finite measure when `0 < n`. -/
theorem integrable_comp_prefixList_normed {F : Type*} [NormedAddCommGroup F] {n : ℕ}
    (hn : 0 < n) (μ : Measure (ℕ → Fin n × Bool)) [IsFiniteMeasure μ] (t : ℕ)
    (φ : List (Fin n × Bool) → F) :
    Integrable (fun ω ↦ φ (prefixList t ω)) μ := by
  have hsm : StronglyMeasurable (fun ω ↦ φ (prefixList t ω)) :=
    (stronglyMeasurable_comp_prefixList t φ).mono ((prefixFiltration (Fin n × Bool)).le t)
  let ω₀ : ℕ → Fin n × Bool := fun _ ↦ (⟨0, hn⟩, false)
  let M : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨prefixList t ω₀, length_prefixList t ω₀⟩⟩)
    (fun w : {w : List (Fin n × Bool) // w.length = t} ↦ ‖φ w.1‖)
  have hbdd : ∀ ω : ℕ → Fin n × Bool, ‖φ (prefixList t ω)‖ ≤ M := fun ω ↦
    Finset.le_sup' (fun w : {w : List (Fin n × Bool) // w.length = t} ↦ ‖φ w.1‖)
      (Finset.mem_univ ⟨prefixList t ω, length_prefixList t ω⟩)
  exact Integrable.of_bound hsm.aestronglyMeasurable M (Eventually.of_forall hbdd)

/-- Every history-and-current-draw observable `G (prefixList t ω) (ω t)` is Bochner integrable
when `0 < n`. -/
theorem integrable_eval_succ {F : Type*} [NormedAddCommGroup F] {n : ℕ} (hn : 0 < n)
    (μ : Measure (ℕ → Fin n × Bool)) [IsFiniteMeasure μ] (t : ℕ)
    (G : List (Fin n × Bool) → Fin n × Bool → F) :
    Integrable (fun ω ↦ G (prefixList t ω) (ω t)) μ := by
  have heq : (fun ω ↦ G (prefixList t ω) (ω t)) =
      fun ω ↦ evalLast 0 G (prefixList (t + 1) ω) := by
    funext ω; exact (evalLast_prefixList_succ 0 G t ω).symm
  rw [heq]
  exact integrable_comp_prefixList_normed hn μ (t + 1) (evalLast 0 G)

/-- Scalar one-step conditional expectation of `G (prefixList t ω) (ω t)` given
`prefixFiltration (Fin n × Bool) t`. -/
theorem condExp_eval_succ {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ)
    (hpPol : ∀ hist, IsProbDist (pPol hist)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (t : ℕ)
    (G : List (Fin n × Bool) → Fin n × Bool → ℝ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[fun ω ↦ G (prefixList t ω) (ω t) | prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ ∑ ab : Fin n × Bool,
        stepTransProb pPol ρ (prefixList t ω) ab * G (prefixList t ω) ab := by
  dsimp only
  have heq : (fun ω ↦ G (prefixList t ω) (ω t)) =
      fun ω ↦ evalLast 0 G (prefixList (t + 1) ω) := by
    funext ω; exact (evalLast_prefixList_succ 0 G t ω).symm
  rw [heq, samplingPathMeasure_def]
  refine (condExp_comp_prefixList_succ (stepTransProb pPol ρ) (stepTransProb_nonneg hpPol hρ0 hρ1)
    (sum_stepTransProb hpPol ρ) t (evalLast 0 G)).trans (Eventually.of_forall fun ω ↦ ?_)
  exact sum_congr rfl fun ab _ ↦ by rw [evalLast_append_singleton]

/-- Vector-valued one-step conditional expectation of `G (prefixList t ω) (ω t)` in a complete
normed space given `prefixFiltration (Fin n × Bool) t`. -/
theorem condExp_vec_eval_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {n : ℕ} (hn : 0 < n) (pPol : List (Fin n × Bool) → Fin n → ℝ)
    (hpPol : ∀ hist, IsProbDist (pPol hist)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (t : ℕ)
    (G : List (Fin n × Bool) → Fin n × Bool → F) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[fun ω ↦ G (prefixList t ω) (ω t) | prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ ∑ ab : Fin n × Bool,
        stepTransProb pPol ρ (prefixList t ω) ab • G (prefixList t ω) ab := by
  dsimp only
  let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
  let h : List (Fin n × Bool) → F := fun w ↦
    ∑ ab : Fin n × Bool, stepTransProb pPol ρ w ab • G w ab
  let condFun : (ℕ → Fin n × Bool) → F := fun ω ↦ h (prefixList t ω)
  have hint_f : Integrable (fun ω ↦ G (prefixList t ω) (ω t)) μ :=
    integrable_eval_succ hn μ t G
  have hsm_c : StronglyMeasurable[prefixFiltration (Fin n × Bool) t] condFun :=
    stronglyMeasurable_comp_prefixList t h
  have hint_c : Integrable condFun μ := integrable_comp_prefixList_normed hn μ t h
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq
    ((prefixFiltration (Fin n × Bool)).le t) hint_f (fun _ _ _ ↦ hint_c.integrableOn)
    (fun s hs _ ↦ ?_) hsm_c.aestronglyMeasurable).symm
  obtain ⟨S, rfl⟩ := measurableSet_prefixFiltration_eq_biUnion hs
  rw [integral_biUnion_finset S (fun w _ ↦ measurableSet_wordCylinder w.1)
      (fun w₁ _ w₂ _ hne ↦ pairwise_disjoint_wordCylinder_of_length t hne)
      (fun _ _ ↦ hint_c.integrableOn),
    integral_biUnion_finset S (fun w _ ↦ measurableSet_wordCylinder w.1)
      (fun w₁ _ w₂ _ hne ↦ pairwise_disjoint_wordCylinder_of_length t hne)
      (fun _ _ ↦ hint_f.integrableOn)]
  refine sum_congr rfl fun w _ ↦ ?_
  have hcongr_c : EqOn condFun (fun _ ↦ h w.1) (wordCylinder w.1) := fun ω hω ↦ by
    rw [mem_wordCylinder_iff] at hω
    have hpre : prefixList t ω = w.1 := by simpa [w.2] using hω
    simp [condFun, hpre]
  have hleft : ∫ ω in wordCylinder w.1, condFun ω ∂μ =
      wordWeight (stepTransProb pPol ρ) w.1 • h w.1 := by
    rw [setIntegral_congr_fun (measurableSet_wordCylinder w.1) hcongr_c, setIntegral_const]
    dsimp only [μ]
    rw [samplingPathMeasure_def, treePathMeasure_real_wordCylinder]
  rw [hleft, wordCylinder_eq_biUnion_append_singleton w.1,
    integral_biUnion_finset Finset.univ (fun ab _ ↦ measurableSet_wordCylinder (w.1 ++ [ab]))
      (fun a _ b _ hab ↦ disjoint_wordCylinder_of_length_eq (by simp) fun heq ↦
        hab (by simpa using heq))
      (fun _ _ ↦ hint_f.integrableOn)]
  simp only [h, smul_sum]
  refine sum_congr rfl fun ab _ ↦ ?_
  have hcongr_f : EqOn (fun ω ↦ G (prefixList t ω) (ω t)) (fun _ ↦ G w.1 ab)
      (wordCylinder (w.1 ++ [ab])) := fun ω hω ↦ by
    rw [mem_wordCylinder_append_singleton_iff] at hω
    have hpre : prefixList t ω = w.1 := by
      have hw := mem_wordCylinder_iff.mp hω.1
      simpa [w.2] using hw
    have hat : ω t = ab := by simpa [w.2] using hω.2
    dsimp only
    rw [hpre, hat]
  rw [setIntegral_congr_fun (measurableSet_wordCylinder (w.1 ++ [ab])) hcongr_f,
    setIntegral_const]
  dsimp only [μ]
  rw [samplingPathMeasure_def, treePathMeasure_real_wordCylinder, wordWeight_append_singleton,
    mul_smul]

/-- Tower property for expectations of `G (prefixList t ω) (ω t)` under `samplingPathMeasure`. -/
theorem integral_eval_succ {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ)
    (hpPol : ∀ hist, IsProbDist (pPol hist)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (t : ℕ)
    (G : List (Fin n × Bool) → Fin n × Bool → ℝ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    ∫ ω, G (prefixList t ω) (ω t) ∂μ =
      ∫ ω, (∑ ab : Fin n × Bool,
        stepTransProb pPol ρ (prefixList t ω) ab * G (prefixList t ω) ab) ∂μ := by
  dsimp only
  let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
  have hm := (prefixFiltration (Fin n × Bool)).le t
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_eval_succ pPol hpPol hρ0 hρ1 t G)

/-- Passing from an almost-everywhere conditional expectation upper bound at horizon `t` to a full
expectation upper bound. -/
theorem integral_le_of_condExp_le {n : ℕ} (hn : 0 < n)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (hpPol : ∀ hist, IsProbDist (pPol hist))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (t : ℕ)
    (G : List (Fin n × Bool) → Fin n × Bool → ℝ) (H : List (Fin n × Bool) → ℝ)
    (hle :
      let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
      μ[fun ω ↦ G (prefixList t ω) (ω t) | prefixFiltration (Fin n × Bool) t] ≤ᵐ[μ]
        fun ω ↦ H (prefixList t ω)) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    ∫ ω, G (prefixList t ω) (ω t) ∂μ ≤ ∫ ω, H (prefixList t ω) ∂μ := by
  dsimp only at hle ⊢
  let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
  have hm := (prefixFiltration (Fin n × Bool)).le t
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  rw [← integral_condExp hm]
  exact integral_mono_ae integrable_condExp (integrable_comp_prefixList_normed hn μ t H) hle

/-- Expectation at horizon `0` of any prefix observable `φ (prefixList 0 ω)` in a complete normed
space equals `φ []`. -/
theorem integral_comp_prefixList_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {n : ℕ} (pPol : List (Fin n × Bool) → Fin n → ℝ)
    (hpPol : ∀ hist, IsProbDist (pPol hist)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (φ : List (Fin n × Bool) → F) :
    ∫ ω, φ (prefixList 0 ω) ∂(samplingPathMeasure pPol hpPol hρ0 hρ1) = φ [] := by
  simp

/-- Unrolling a one-step affine contraction `A (t + 1) ≤ α * A t + B t` with `0 ≤ α` over `T`
iterations. -/
theorem linear_rec_le_pow_add_sum {A B : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hstep : ∀ t : ℕ, A (t + 1) ≤ α * A t + B t) (T : ℕ) :
    A T ≤ α ^ T * A 0 + ∑ t ∈ Finset.range T, α ^ (T - 1 - t) * B t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hmul := mul_le_mul_of_nonneg_left ih hα
    have hsum : ∑ t ∈ Finset.range (T + 1), α ^ (T - t) * B t =
        α * (∑ t ∈ Finset.range T, α ^ (T - 1 - t) * B t) + B T := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hsub : T - t = (T - 1 - t) + 1 := by
        have ht_lt : t < T := Finset.mem_range.mp ht
        omega
      rw [hsub, pow_succ']
      ring
    calc
      A (T + 1) ≤ α * A T + B T := hstep T
      _ ≤ α * (α ^ T * A 0 + ∑ t ∈ Finset.range T, α ^ (T - 1 - t) * B t) + B T := by linarith
      _ = α ^ (T + 1) * A 0 + ∑ t ∈ Finset.range (T + 1), α ^ (T - t) * B t := by
        rw [hsum, pow_succ']; ring

end PathMeasure

/-! ### 2. AS-LSVRG stochastic trajectory and Lemmas 3–4 -/

section ASLSVRGProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order quadratic lower bound
$F(x) + \langle \nabla F(x), y - x \rangle_\mathbb{R} + \frac{\mu}{2}\Vert y - x\Vert^2 \le F(y)$
for any globally $\mu$-strongly convex Fréchet-differentiable function $(F, \nabla F)$. -/
theorem strongConvexOn_inner_sub_le {μ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hstrong : StrongConvexOn univ μ F)
    (hd : ∀ z : E, HasFDerivAt F (innerSL ℝ (gradF z)) z) (x y : E) :
    F x + ⟪gradF x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ F y := by
  have hconv := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hstrong
  let gSub : E → E := fun z ↦ gradF z - μ • z
  have hfd : HasFDerivAt (fun z ↦ F z - μ / 2 * ‖z‖ ^ 2) (innerSL ℝ (gSub x)) x :=
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := μ) (hd x)
  have hsub := hconv.add_inner_le_of_hasFDerivAt hfd y
  have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real y x, real_inner_comm x y]
  dsimp only [gSub] at hsub
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right x y x, real_inner_self_eq_norm_sq]
    at hsub
  rw [hnorm]
  linarith

private def asLsvrgFoldStep {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ)
    (acc : List (Fin n × Bool) × E × E) (ab : Fin n × Bool) :
    List (Fin n × Bool) × E × E :=
  let hist := acc.1
  let x := acc.2.1
  let w := acc.2.2
  let gEst := asLsvrgGradEst g x w (pPol hist) ab.1
  (hist ++ [ab], asLsvrgXStep (η hist.length) x gEst, coinFlipUpdate x w ab.2)

/-- History-indexed state `(x^t, w^t)` of AS-LSVRG after finite draw history `hist`. -/
def asLsvrgWordState {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E)
    (hist : List (Fin n × Bool)) : E × E :=
  (hist.foldl (asLsvrgFoldStep g η pPol) ([], x₀, w₀)).2

private lemma fst_foldl_asLsvrgFoldStep {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (hist : List (Fin n × Bool)) :
    (hist.foldl (asLsvrgFoldStep g η pPol) ([], x₀, w₀)).1 = hist := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist ab ih =>
    simp [List.foldl_append, asLsvrgFoldStep, ih]

@[simp, grind =]
theorem asLsvrgWordState_nil {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) :
    asLsvrgWordState g η pPol x₀ w₀ [] = (x₀, w₀) := by rfl

@[simp, grind =]
theorem asLsvrgWordState_append_singleton {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E)
    (hist : List (Fin n × Bool)) (ab : Fin n × Bool) :
    asLsvrgWordState g η pPol x₀ w₀ (hist ++ [ab]) =
      let cur := asLsvrgWordState g η pPol x₀ w₀ hist
      (asLsvrgXStep (η hist.length) cur.1 (asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1),
        coinFlipUpdate cur.1 cur.2 ab.2) := by
  simp only [asLsvrgWordState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [asLsvrgFoldStep, fst_foldl_asLsvrgFoldStep]

/-- Primal iterate $x^t(\omega)$ of AS-LSVRG at iteration `t`. -/
def asLsvrgIterX {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) : E :=
  (asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)).1

theorem asLsvrgIterX_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLsvrgIterX g η pPol x₀ w₀ t ω =
      (asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)).1 := by rfl

/-- Control-variate snapshot $w^t(\omega)$ of AS-LSVRG at iteration `t`. -/
def asLsvrgIterW {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) : E :=
  (asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)).2

theorem asLsvrgIterW_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLsvrgIterW g η pPol x₀ w₀ t ω =
      (asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)).2 := by rfl

/-- Stochastic gradient estimator $g^t(\omega)$ of AS-LSVRG at iteration `t`. -/
def asLsvrgIterGrad {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) : E :=
  asLsvrgGradEst g (asLsvrgIterX g η pPol x₀ w₀ t ω) (asLsvrgIterW g η pPol x₀ w₀ t ω)
    (pPol (prefixList t ω)) (ω t).1

theorem asLsvrgIterGrad_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLsvrgIterGrad g η pPol x₀ w₀ t ω =
      asLsvrgGradEst g (asLsvrgIterX g η pPol x₀ w₀ t ω) (asLsvrgIterW g η pPol x₀ w₀ t ω)
        (pPol (prefixList t ω)) (ω t).1 := by rfl

@[simp, grind =]
theorem asLsvrgIterX_zero {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (ω : ℕ → Fin n × Bool) :
    asLsvrgIterX g η pPol x₀ w₀ 0 ω = x₀ := by simp [asLsvrgIterX]

@[simp, grind =]
theorem asLsvrgIterW_zero {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (ω : ℕ → Fin n × Bool) :
    asLsvrgIterW g η pPol x₀ w₀ 0 ω = w₀ := by simp [asLsvrgIterW]

@[simp, grind =]
theorem asLsvrgIterX_succ {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLsvrgIterX g η pPol x₀ w₀ (t + 1) ω =
      asLsvrgXStep (η t) (asLsvrgIterX g η pPol x₀ w₀ t ω)
        (asLsvrgIterGrad g η pPol x₀ w₀ t ω) := by
  simp [asLsvrgIterX, asLsvrgIterW, asLsvrgIterGrad]

@[simp, grind =]
theorem asLsvrgIterW_succ {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (x₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLsvrgIterW g η pPol x₀ w₀ (t + 1) ω =
      coinFlipUpdate (asLsvrgIterX g η pPol x₀ w₀ t ω) (asLsvrgIterW g η pPol x₀ w₀ t ω)
        (ω t).2 := by
  simp [asLsvrgIterX, asLsvrgIterW]

/-- Conditional unbiasedness of `asLsvrgIterGrad` inside inner products against any
$\mathcal{F}_t$-adapted vector `u (prefixList t ω)`. -/
theorem condExp_inner_asLsvrgIterGrad {n : ℕ} (hn : 0 < n) (g : Fin n → E → E) (η : ℕ → ℝ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x₀ w₀ : E) (t : ℕ) (u : List (Fin n × Bool) → E) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[fun ω ↦ ⟪asLsvrgIterGrad g η pPol x₀ w₀ t ω, u (prefixList t ω)⟫_ℝ |
        prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ ⟪TauCeti.finiteSumGrad g (asLsvrgIterX g η pPol x₀ w₀ t ω),
        u (prefixList t ω)⟫_ℝ := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLsvrgWordState g η pPol x₀ w₀ hist
    ⟪asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1, u hist⟫_ℝ
  refine (condExp_eval_succ pPol hpPol hρ0 hρ1 t G).trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  let cur := asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)
  rw [sum_stepTransProb_fst pPol ρ (prefixList t ω)
    (fun i ↦ ⟪asLsvrgGradEst g cur.1 cur.2 (pPol (prefixList t ω)) i, u (prefixList t ω)⟫_ℝ)]
  have hinner : ∑ i : Fin n, pPol (prefixList t ω) i *
        ⟪asLsvrgGradEst g cur.1 cur.2 (pPol (prefixList t ω)) i, u (prefixList t ω)⟫_ℝ =
      ⟪∑ i : Fin n, pPol (prefixList t ω) i •
        asLsvrgGradEst g cur.1 cur.2 (pPol (prefixList t ω)) i, u (prefixList t ω)⟫_ℝ := by
    rw [sum_inner]
    exact sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
  rw [hinner, sum_prob_smul_asLsvrgGradEst hn g _ _ (hpPol _).sum_eq_one
    (fun i ↦ (hpPos _ i).ne')]
  rfl

/-- Bochner conditional unbiasedness $\mathbb{E}[g^t \mid \mathcal{F}_t] = \nabla F(x^t)$ in a
complete real Hilbert space. -/
theorem condExp_asLsvrgIterGrad [CompleteSpace E] {n : ℕ} (hn : 0 < n) (g : Fin n → E → E)
    (η : ℕ → ℝ) {pPol : List (Fin n × Bool) → Fin n → ℝ}
    (hpPol : ∀ hist, IsProbDist (pPol hist)) (hpPos : ∀ hist i, 0 < pPol hist i)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x₀ w₀ : E) (t : ℕ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[asLsvrgIterGrad g η pPol x₀ w₀ t | prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ TauCeti.finiteSumGrad g (asLsvrgIterX g η pPol x₀ w₀ t ω) := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → E := fun hist ab ↦
    let cur := asLsvrgWordState g η pPol x₀ w₀ hist
    asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1
  refine (condExp_vec_eval_succ hn pPol hpPol hρ0 hρ1 t G).trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  rw [sum_stepTransProb_fst_smul, sum_prob_smul_asLsvrgGradEst hn g _ _ (hpPol _).sum_eq_one
    (fun i ↦ (hpPos _ i).ne')]
  rfl

/-- Exact conditional variance identity
$\mathbb{E}[\Vert g^t - \nabla F(x^t)\Vert^2 \mid \mathcal{F}_t] = V^t(\mathbf{p}^t)$ for
AS-LSVRG. -/
theorem condExp_norm_asLsvrgIterGrad_sub_sq {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x₀ w₀ : E) (t : ℕ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[fun ω ↦ ‖asLsvrgIterGrad g η pPol x₀ w₀ t ω -
          TauCeti.finiteSumGrad g (asLsvrgIterX g η pPol x₀ w₀ t ω)‖ ^ 2 |
        prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ samplingVar g (asLsvrgIterX g η pPol x₀ w₀ t ω)
        (asLsvrgIterW g η pPol x₀ w₀ t ω) (pPol (prefixList t ω)) := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLsvrgWordState g η pPol x₀ w₀ hist
    ‖asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1 - TauCeti.finiteSumGrad g cur.1‖ ^ 2
  refine (condExp_eval_succ pPol hpPol hρ0 hρ1 t G).trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  let cur := asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)
  rw [sum_stepTransProb_fst pPol ρ (prefixList t ω)
    (fun i ↦ ‖asLsvrgGradEst g cur.1 cur.2 (pPol (prefixList t ω)) i -
      TauCeti.finiteSumGrad g cur.1‖ ^ 2),
    sum_prob_mul_norm_asLsvrgGradEst_sub_sq g _ _ (hpPol _) (hpPos _)]
  rfl

/-- Exact conditional second-moment identity
$\mathbb{E}[\Vert g^t\Vert^2 \mid \mathcal{F}_t] = V^t(\mathbf{p}^t) + \Vert\nabla F(x^t)\Vert^2$
for AS-LSVRG. -/
theorem condExp_norm_asLsvrgIterGrad_sq {n : ℕ} (hn : 0 < n) (g : Fin n → E → E) (η : ℕ → ℝ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x₀ w₀ : E) (t : ℕ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[fun ω ↦ ‖asLsvrgIterGrad g η pPol x₀ w₀ t ω‖ ^ 2 |
        prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ samplingVar g (asLsvrgIterX g η pPol x₀ w₀ t ω)
          (asLsvrgIterW g η pPol x₀ w₀ t ω) (pPol (prefixList t ω)) +
        ‖TauCeti.finiteSumGrad g (asLsvrgIterX g η pPol x₀ w₀ t ω)‖ ^ 2 := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLsvrgWordState g η pPol x₀ w₀ hist
    ‖asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1‖ ^ 2
  refine (condExp_eval_succ pPol hpPol hρ0 hρ1 t G).trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  let cur := asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)
  rw [sum_stepTransProb_fst pPol ρ (prefixList t ω)
    (fun i ↦ ‖asLsvrgGradEst g cur.1 cur.2 (pPol (prefixList t ω)) i‖ ^ 2),
    sum_prob_mul_norm_asLsvrgGradEst_sq hn g _ _ (hpPol _) (hpPos _)]
  rfl

/-- Conditional sampling-variance bound in terms of `controlVariateDist`:
$\mathbb{E}_t[\Vert g^t - \nabla F(x^t)\Vert^2] \le 4\bar{L}(F(x^t) - F(x^\star)) +
2\bar{L}\mathcal{D}^t + V_e^t(\mathbf{p}^t) - V_e^t(\mathbf{p}^{\mathrm{IS}})$. -/
theorem condExp_norm_asLsvrgIterGrad_sub_sq_le_controlVariate {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i) {xStar : E}
    (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (η : ℕ → ℝ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x₀ w₀ : E) (t : ℕ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    let x := asLsvrgIterX g η pPol x₀ w₀ t
    let w := asLsvrgIterW g η pPol x₀ w₀ t
    μ[fun ω ↦ ‖asLsvrgIterGrad g η pPol x₀ w₀ t ω - TauCeti.finiteSumGrad g (x ω)‖ ^ 2 |
        prefixFiltration (Fin n × Bool) t] ≤ᵐ[μ]
      fun ω ↦ 4 * avgSmoothness L * (TauCeti.finiteSumObj f (x ω) - TauCeti.finiteSumObj f xStar) +
        2 * avgSmoothness L * controlVariateDist L g xStar (w ω) +
        (effSamplingVar g (x ω) (w ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x ω) (w ω) (importanceSamplingDist L)) := by
  dsimp only
  refine (condExp_norm_asLsvrgIterGrad_sub_sq g η hpPol hpPos hρ0 hρ1 x₀ w₀ t).trans_le
    (Eventually.of_forall fun ω ↦ ?_)
  linarith [samplingVar_le_effSamplingVar g (asLsvrgIterX g η pPol x₀ w₀ t ω)
      (asLsvrgIterW g η pPol x₀ w₀ t ω) (pPol (prefixList t ω)),
    effSamplingVar_importanceSamplingDist_le hn hconv hsmooth hL hxStar
      (asLsvrgIterX g η pPol x₀ w₀ t ω) (asLsvrgIterW g η pPol x₀ w₀ t ω)]

/-- Conditional sampling-variance bound purely in terms of objective suboptimalities:
$\mathbb{E}_t[\Vert g^t - \nabla F(x^t)\Vert^2] \le 4\bar{L}(F(x^t) - F(x^\star)) +
4\bar{L}(F(w^t) - F(x^\star)) + V_e^t(\mathbf{p}^t) - V_e^t(\mathbf{p}^{\mathrm{IS}})$. -/
theorem condExp_norm_asLsvrgIterGrad_sub_sq_le {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i) {xStar : E}
    (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (η : ℕ → ℝ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x₀ w₀ : E) (t : ℕ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    let x := asLsvrgIterX g η pPol x₀ w₀ t
    let w := asLsvrgIterW g η pPol x₀ w₀ t
    μ[fun ω ↦ ‖asLsvrgIterGrad g η pPol x₀ w₀ t ω - TauCeti.finiteSumGrad g (x ω)‖ ^ 2 |
        prefixFiltration (Fin n × Bool) t] ≤ᵐ[μ]
      fun ω ↦ 4 * avgSmoothness L * (TauCeti.finiteSumObj f (x ω) - TauCeti.finiteSumObj f xStar) +
        4 * avgSmoothness L * (TauCeti.finiteSumObj f (w ω) - TauCeti.finiteSumObj f xStar) +
        (effSamplingVar g (x ω) (w ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x ω) (w ω) (importanceSamplingDist L)) := by
  dsimp only
  refine (condExp_norm_asLsvrgIterGrad_sub_sq g η hpPol hpPos hρ0 hρ1 x₀ w₀ t).trans_le
    (Eventually.of_forall fun ω ↦ ?_)
  linarith [samplingVar_le_effSamplingVar g (asLsvrgIterX g η pPol x₀ w₀ t ω)
      (asLsvrgIterW g η pPol x₀ w₀ t ω) (pPol (prefixList t ω)),
    effSamplingVar_importanceSamplingDist_le_four_mul hn hconv hsmooth hL hxStar
      (asLsvrgIterX g η pPol x₀ w₀ t ω) (asLsvrgIterW g η pPol x₀ w₀ t ω)]

/-- Control-variate conditional recursion
$\mathbb{E}_t[\mathcal{D}^{t+1}] \le 2\rho(F(x^t) - F(x^\star)) + (1 - \rho)\mathcal{D}^t$ for
AS-LSVRG. -/
theorem condExp_asLsvrg_controlVariateDist_succ_le {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i) {xStar : E}
    (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (η : ℕ → ℝ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x₀ w₀ : E) (t : ℕ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[fun ω ↦ controlVariateDist L g xStar (asLsvrgIterW g η pPol x₀ w₀ (t + 1) ω) |
        prefixFiltration (Fin n × Bool) t] ≤ᵐ[μ]
      fun ω ↦ 2 * ρ * (TauCeti.finiteSumObj f (asLsvrgIterX g η pPol x₀ w₀ t ω) -
          TauCeti.finiteSumObj f xStar) +
        (1 - ρ) * controlVariateDist L g xStar (asLsvrgIterW g η pPol x₀ w₀ t ω) := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLsvrgWordState g η pPol x₀ w₀ hist
    controlVariateDist L g xStar (coinFlipUpdate cur.1 cur.2 ab.2)
  have hce :
      let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
      μ[fun ω ↦ controlVariateDist L g xStar (asLsvrgIterW g η pPol x₀ w₀ (t + 1) ω) |
          prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
        fun ω ↦ ∑ ab : Fin n × Bool,
          stepTransProb pPol ρ (prefixList t ω) ab * G (prefixList t ω) ab := by
    simpa [G, asLsvrgIterW_succ, asLsvrgIterX, asLsvrgIterW] using
      condExp_eval_succ pPol hpPol hρ0 hρ1 t G
  refine hce.trans_le (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  rw [sum_stepTransProb_snd hpPol ρ (prefixList t ω)
    (fun b ↦ controlVariateDist L g xStar
      (coinFlipUpdate (asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)).1
        (asLsvrgWordState g η pPol x₀ w₀ (prefixList t ω)).2 b))]
  simp only [coinFlipUpdate_true, coinFlipUpdate_false]
  have hrec := weighted_controlVariateDist_le hn hconv hsmooth hL hxStar hρ0
    (asLsvrgIterX g η pPol x₀ w₀ t ω) (asLsvrgIterW g η pPol x₀ w₀ t ω)
  rw [asLsvrgIterX, asLsvrgIterW] at hrec ⊢
  linarith

end ASLSVRGProcess

/-! ### 3. AS-LKatyusha stochastic trajectory and conditional identities -/

section ASLKatyushaProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def asLkatyushaFoldStep {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam : ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ)
    (acc : List (Fin n × Bool) × E × E × E) (ab : Fin n × Bool) :
    List (Fin n × Bool) × E × E × E :=
  let hist := acc.1
  let z := acc.2.1
  let v := acc.2.2.1
  let w := acc.2.2.2
  let x := asLkatyushaInterp θ₁ θ₂ z w v
  let gEst := asLsvrgGradEst g x w (pPol hist) ab.1
  let zNext := asLkatyushaZStep (η hist.length) κ Lparam x z gEst
  let vNext := asLkatyushaVStep θ₁ x z zNext
  let wNext := coinFlipUpdate v w ab.2
  (hist ++ [ab], zNext, vNext, wNext)

/-- History-indexed state `(z^t, v^t, w^t)` of AS-LKatyusha after finite draw history `hist`. -/
def asLkatyushaWordState {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam : ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E)
    (hist : List (Fin n × Bool)) : E × E × E :=
  (hist.foldl (asLkatyushaFoldStep g η θ₁ θ₂ κ Lparam pPol) ([], z₀, v₀, w₀)).2

private lemma fst_foldl_asLkatyushaFoldStep {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E)
    (hist : List (Fin n × Bool)) :
    (hist.foldl (asLkatyushaFoldStep g η θ₁ θ₂ κ Lparam pPol) ([], z₀, v₀, w₀)).1 = hist := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist ab ih =>
    simp [List.foldl_append, asLkatyushaFoldStep, ih]

@[simp, grind =]
theorem asLkatyushaWordState_nil {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) :
    asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ [] = (z₀, v₀, w₀) := by rfl

@[simp, grind =]
theorem asLkatyushaWordState_append_singleton {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E)
    (hist : List (Fin n × Bool)) (ab : Fin n × Bool) :
    asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (hist ++ [ab]) =
      let cur := asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ hist
      let x := asLkatyushaInterp θ₁ θ₂ cur.1 cur.2.2 cur.2.1
      let gEst := asLsvrgGradEst g x cur.2.2 (pPol hist) ab.1
      let zNext := asLkatyushaZStep (η hist.length) κ Lparam x cur.1 gEst
      (zNext, asLkatyushaVStep θ₁ x cur.1 zNext, coinFlipUpdate cur.2.1 cur.2.2 ab.2) := by
  simp only [asLkatyushaWordState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [asLkatyushaFoldStep, fst_foldl_asLkatyushaFoldStep]

/-- Mirror iterate $z^t(\omega)$ of AS-LKatyusha at iteration `t`. -/
def asLkatyushaIterZ {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam : ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) : E :=
  (asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)).1

theorem asLkatyushaIterZ_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterZ g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω =
      (asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)).1 := by rfl

/-- Coupled iterate $v^t(\omega)$ of AS-LKatyusha at iteration `t`. -/
def asLkatyushaIterV {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam : ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) : E :=
  (asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)).2.1

theorem asLkatyushaIterV_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterV g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω =
      (asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)).2.1 := by rfl

/-- Snapshot iterate $w^t(\omega)$ of AS-LKatyusha at iteration `t`. -/
def asLkatyushaIterW {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam : ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) : E :=
  (asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)).2.2

theorem asLkatyushaIterW_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω =
      (asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)).2.2 := by rfl

/-- Momentum-interpolated point
$x^t(\omega) = \theta_1 z^t + \theta_2 w^t + (1 - \theta_1 - \theta_2) v^t$ of AS-LKatyusha. -/
def asLkatyushaIterX {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam : ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) : E :=
  asLkatyushaInterp θ₁ θ₂ (asLkatyushaIterZ g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
    (asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
    (asLkatyushaIterV g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)

theorem asLkatyushaIterX_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterX g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω =
      asLkatyushaInterp θ₁ θ₂ (asLkatyushaIterZ g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (asLkatyushaIterV g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω) := by rfl

/-- Stochastic gradient estimator $g^t(\omega)$ of AS-LKatyusha at iteration `t`. -/
def asLkatyushaIterGrad {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam : ℝ)
    (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) : E :=
  asLsvrgGradEst g (asLkatyushaIterX g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
    (asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω) (pPol (prefixList t ω)) (ω t).1

theorem asLkatyushaIterGrad_def {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterGrad g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω =
      asLsvrgGradEst g (asLkatyushaIterX g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (pPol (prefixList t ω)) (ω t).1 := by rfl

@[simp, grind =]
theorem asLkatyushaIterZ_zero {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterZ g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ 0 ω = z₀ := by simp [asLkatyushaIterZ]

@[simp, grind =]
theorem asLkatyushaIterV_zero {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterV g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ 0 ω = v₀ := by simp [asLkatyushaIterV]

@[simp, grind =]
theorem asLkatyushaIterW_zero {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ 0 ω = w₀ := by simp [asLkatyushaIterW]

@[simp, grind =]
theorem asLkatyushaIterZ_succ {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterZ g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (t + 1) ω =
      asLkatyushaZStep (η t) κ Lparam
        (asLkatyushaIterX g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (asLkatyushaIterZ g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (asLkatyushaIterGrad g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω) := by
  simp [asLkatyushaIterZ, asLkatyushaIterV, asLkatyushaIterW, asLkatyushaIterX,
    asLkatyushaIterGrad]

@[simp, grind =]
theorem asLkatyushaIterV_succ {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterV g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (t + 1) ω =
      asLkatyushaVStep θ₁ (asLkatyushaIterX g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (asLkatyushaIterZ g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (asLkatyushaIterZ g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (t + 1) ω) := by
  simp [asLkatyushaIterZ, asLkatyushaIterV, asLkatyushaIterW, asLkatyushaIterX]

@[simp, grind =]
theorem asLkatyushaIterW_succ {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ) (z₀ v₀ w₀ : E) (t : ℕ)
    (ω : ℕ → Fin n × Bool) :
    asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (t + 1) ω =
      coinFlipUpdate (asLkatyushaIterV g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω)
        (asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω) (ω t).2 := by
  simp [asLkatyushaIterV, asLkatyushaIterW]

/-- Conditional unbiasedness of `asLkatyushaIterGrad` inside inner products against any
$\mathcal{F}_t$-adapted vector `u (prefixList t ω)`. -/
theorem condExp_inner_asLkatyushaIterGrad {n : ℕ} (hn : 0 < n) (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) {pPol : List (Fin n × Bool) → Fin n → ℝ}
    (hpPol : ∀ hist, IsProbDist (pPol hist)) (hpPos : ∀ hist i, 0 < pPol hist i)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z₀ v₀ w₀ : E) (t : ℕ)
    (u : List (Fin n × Bool) → E) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[fun ω ↦ ⟪asLkatyushaIterGrad g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω,
          u (prefixList t ω)⟫_ℝ | prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ ⟪TauCeti.finiteSumGrad g
          (asLkatyushaIterX g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω), u (prefixList t ω)⟫_ℝ := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ hist
    let x := asLkatyushaInterp θ₁ θ₂ cur.1 cur.2.2 cur.2.1
    ⟪asLsvrgGradEst g x cur.2.2 (pPol hist) ab.1, u hist⟫_ℝ
  refine (condExp_eval_succ pPol hpPol hρ0 hρ1 t G).trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  let cur := asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)
  let x := asLkatyushaInterp θ₁ θ₂ cur.1 cur.2.2 cur.2.1
  rw [sum_stepTransProb_fst pPol ρ (prefixList t ω)
    (fun i ↦ ⟪asLsvrgGradEst g x cur.2.2 (pPol (prefixList t ω)) i, u (prefixList t ω)⟫_ℝ)]
  have hinner : ∑ i : Fin n, pPol (prefixList t ω) i *
        ⟪asLsvrgGradEst g x cur.2.2 (pPol (prefixList t ω)) i, u (prefixList t ω)⟫_ℝ =
      ⟪∑ i : Fin n, pPol (prefixList t ω) i •
        asLsvrgGradEst g x cur.2.2 (pPol (prefixList t ω)) i, u (prefixList t ω)⟫_ℝ := by
    rw [sum_inner]
    exact sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
  rw [hinner, sum_prob_smul_asLsvrgGradEst hn g x cur.2.2 (hpPol _).sum_eq_one
    (fun i ↦ (hpPos _ i).ne')]
  rfl

/-- Exact conditional variance identity
$\mathbb{E}[\Vert g^t - \nabla F(x^t)\Vert^2 \mid \mathcal{F}_t] = V^t(\mathbf{p}^t)$ for
AS-LKatyusha. -/
theorem condExp_norm_asLkatyushaIterGrad_sub_sq {n : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam : ℝ) {pPol : List (Fin n × Bool) → Fin n → ℝ}
    (hpPol : ∀ hist, IsProbDist (pPol hist)) (hpPos : ∀ hist i, 0 < pPol hist i)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z₀ v₀ w₀ : E) (t : ℕ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    let x := asLkatyushaIterX g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t
    let w := asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t
    μ[fun ω ↦ ‖asLkatyushaIterGrad g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω -
          TauCeti.finiteSumGrad g (x ω)‖ ^ 2 | prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ samplingVar g (x ω) (w ω) (pPol (prefixList t ω)) := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ hist
    let x := asLkatyushaInterp θ₁ θ₂ cur.1 cur.2.2 cur.2.1
    ‖asLsvrgGradEst g x cur.2.2 (pPol hist) ab.1 - TauCeti.finiteSumGrad g x‖ ^ 2
  refine (condExp_eval_succ pPol hpPol hρ0 hρ1 t G).trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  let cur := asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)
  let x := asLkatyushaInterp θ₁ θ₂ cur.1 cur.2.2 cur.2.1
  rw [sum_stepTransProb_fst pPol ρ (prefixList t ω)
    (fun i ↦ ‖asLsvrgGradEst g x cur.2.2 (pPol (prefixList t ω)) i -
      TauCeti.finiteSumGrad g x‖ ^ 2),
    sum_prob_mul_norm_asLsvrgGradEst_sub_sq g _ _ (hpPol _) (hpPos _)]
  rfl

/-- Conditional snapshot suboptimality identity
$\mathbb{E}_t[F(w^{t+1}) - F(x^\star)] = (1 - \rho)(F(w^t) - F(x^\star)) +
\rho(F(v^t) - F(x^\star))$ for AS-LKatyusha. -/
theorem condExp_asLkatyusha_suboptimality_w_succ {n : ℕ} (f : Fin n → E → ℝ)
    (g : Fin n → E → E) (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam : ℝ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (xStar z₀ v₀ w₀ : E) (t : ℕ) :
    let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
    μ[fun ω ↦ TauCeti.finiteSumObj f (asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (t + 1) ω) -
          TauCeti.finiteSumObj f xStar | prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
      fun ω ↦ (1 - ρ) * (TauCeti.finiteSumObj f
            (asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω) -
          TauCeti.finiteSumObj f xStar) +
        ρ * (TauCeti.finiteSumObj f (asLkatyushaIterV g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ t ω) -
          TauCeti.finiteSumObj f xStar) := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ hist
    TauCeti.finiteSumObj f (coinFlipUpdate cur.2.1 cur.2.2 ab.2) - TauCeti.finiteSumObj f xStar
  have hce :
      let μ := samplingPathMeasure pPol hpPol hρ0 hρ1
      μ[fun ω ↦ TauCeti.finiteSumObj f
            (asLkatyushaIterW g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (t + 1) ω) -
          TauCeti.finiteSumObj f xStar | prefixFiltration (Fin n × Bool) t] =ᵐ[μ]
        fun ω ↦ ∑ ab : Fin n × Bool,
          stepTransProb pPol ρ (prefixList t ω) ab * G (prefixList t ω) ab := by
    simpa [G, asLkatyushaIterW_succ, asLkatyushaIterV, asLkatyushaIterW] using
      condExp_eval_succ pPol hpPol hρ0 hρ1 t G
  refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  rw [sum_stepTransProb_snd hpPol ρ (prefixList t ω) (fun b ↦
    TauCeti.finiteSumObj f
      (coinFlipUpdate
        (asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)).2.1
        (asLkatyushaWordState g η θ₁ θ₂ κ Lparam pPol z₀ v₀ w₀ (prefixList t ω)).2.2 b) -
      TauCeti.finiteSumObj f xStar)]
  simp only [coinFlipUpdate_true, coinFlipUpdate_false, asLkatyushaIterV, asLkatyushaIterW]
  ring

end ASLKatyushaProcess

/-! ### 4. Coupled `AdaOSMD` policies and cumulative variance benefit -/

section CoupledAdaOSMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def asLsvrgAdaOsmdState {n numE : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (α γ : ℝ) (ηExp : Fin numE → ℝ) (x₀ w₀ : E) :
    List (Fin n × Bool) → (ℕ × E × E × ((Fin numE → ℝ) × (Fin numE → Fin n → ℝ))) :=
  List.foldl
    (fun st ab ↦
      let t := st.1
      let x := st.2.1
      let w := st.2.2.1
      let ens := st.2.2.2
      let p := adaOsmdMixture ens.1 ens.2
      let gEst := asLsvrgGradEst g x w p ab.1
      let a_it := ‖g ab.1 x - g ab.1 w‖ ^ 2
      (t + 1, asLsvrgXStep (η t) x gEst, coinFlipUpdate x w ab.2,
        adaOsmdStep α γ ηExp ens ab.1 a_it))
    (0, x₀, w₀, adaOsmdInit n numE)

/-- Coupled history-adapted sampling policy produced by running AS-LSVRG jointly with
`AdaOSMD`. -/
def asLsvrgAdaOsmdPolicy {n numE : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (α γ : ℝ) (ηExp : Fin numE → ℝ) (x₀ w₀ : E)
    (hist : List (Fin n × Bool)) : Fin n → ℝ :=
  let ens := (asLsvrgAdaOsmdState g η α γ ηExp x₀ w₀ hist).2.2.2
  adaOsmdMixture ens.1 ens.2

@[simp, grind =]
theorem asLsvrgAdaOsmdPolicy_nil {n numE : ℕ} (hE : 0 < numE) (g : Fin n → E → E) (η : ℕ → ℝ)
    (α γ : ℝ) (ηExp : Fin numE → ℝ) (x₀ w₀ : E) :
    asLsvrgAdaOsmdPolicy g η α γ ηExp x₀ w₀ [] = uniformDist n := by
  funext i
  simp only [asLsvrgAdaOsmdPolicy, asLsvrgAdaOsmdState, List.foldl_nil, adaOsmdMixture_apply,
    adaOsmdInit_fst, adaOsmdInit_snd, uniformDist_apply, ← sum_mul,
    (isProbDist_adaOsmdInitWeight hE).sum_eq_one, one_mul]

/-- Every distribution emitted by `asLsvrgAdaOsmdPolicy` belongs to `truncatedSimplex n α` when
`0 < n`, `0 < numE`, and `0 < α ≤ 1`. -/
theorem asLsvrgAdaOsmdPolicy_mem_truncatedSimplex {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (g : Fin n → E → E) (η : ℕ → ℝ) (γ : ℝ)
    (ηExp : Fin numE → ℝ) (x₀ w₀ : E) (hist : List (Fin n × Bool)) :
    asLsvrgAdaOsmdPolicy g η α γ ηExp x₀ w₀ hist ∈ truncatedSimplex n α := by
  suffices hinv :
      let ens := (asLsvrgAdaOsmdState g η α γ ηExp x₀ w₀ hist).2.2.2
      IsProbDist ens.1 ∧ ∀ e, ens.2 e ∈ truncatedSimplex n α from
    adaOsmdMixture_mem_truncatedSimplex hinv.1 hinv.2
  induction hist using List.reverseRecOn with
  | nil =>
    simp only [asLsvrgAdaOsmdState, List.foldl_nil, adaOsmdInit_fst, adaOsmdInit_snd]
    exact ⟨isProbDist_adaOsmdInitWeight hE, fun _ ↦ uniformDist_mem_truncatedSimplex hn hα1⟩
  | append_singleton hist ab ih =>
    simp only [asLsvrgAdaOsmdState, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    exact ⟨isProbDist_adaOsmdStep_fst α γ ηExp ih.1 ab.1 _,
      adaOsmdStep_snd_mem_truncatedSimplex hα0 hα1 γ ηExp ih.2 ab.1 _⟩

/-- `asLsvrgAdaOsmdPolicy` produces valid probability distributions at all histories. -/
theorem isProbDist_asLsvrgAdaOsmdPolicy {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (g : Fin n → E → E) (η : ℕ → ℝ) (γ : ℝ)
    (ηExp : Fin numE → ℝ) (x₀ w₀ : E) (hist : List (Fin n × Bool)) :
    IsProbDist (asLsvrgAdaOsmdPolicy g η α γ ηExp x₀ w₀ hist) :=
  (mem_truncatedSimplex_iff.mp
    (asLsvrgAdaOsmdPolicy_mem_truncatedSimplex hn hE hα0 hα1 g η γ ηExp x₀ w₀ hist)).1

/-- Every coordinate of `asLsvrgAdaOsmdPolicy` is strictly positive for `0 < α ≤ 1`. -/
theorem asLsvrgAdaOsmdPolicy_pos {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (g : Fin n → E → E) (η : ℕ → ℝ) (γ : ℝ)
    (ηExp : Fin numE → ℝ) (x₀ w₀ : E) (hist : List (Fin n × Bool)) (i : Fin n) :
    0 < asLsvrgAdaOsmdPolicy g η α γ ηExp x₀ w₀ hist i :=
  pos_of_mem_truncatedSimplex hα0
    (asLsvrgAdaOsmdPolicy_mem_truncatedSimplex hn hE hα0 hα1 g η γ ηExp x₀ w₀ hist) i

private def asLkatyushaAdaOsmdState {n numE : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam α γ : ℝ) (ηExp : Fin numE → ℝ) (z₀ v₀ w₀ : E) :
    List (Fin n × Bool) → (ℕ × E × E × E × ((Fin numE → ℝ) × (Fin numE → Fin n → ℝ))) :=
  List.foldl
    (fun st ab ↦
      let t := st.1
      let z := st.2.1
      let v := st.2.2.1
      let w := st.2.2.2.1
      let ens := st.2.2.2.2
      let x := asLkatyushaInterp θ₁ θ₂ z w v
      let p := adaOsmdMixture ens.1 ens.2
      let gEst := asLsvrgGradEst g x w p ab.1
      let zNext := asLkatyushaZStep (η t) κ Lparam x z gEst
      let vNext := asLkatyushaVStep θ₁ x z zNext
      let a_it := ‖g ab.1 x - g ab.1 w‖ ^ 2
      (t + 1, zNext, vNext, coinFlipUpdate v w ab.2,
        adaOsmdStep α γ ηExp ens ab.1 a_it))
    (0, z₀, v₀, w₀, adaOsmdInit n numE)

/-- Coupled history-adapted sampling policy produced by running AS-LKatyusha jointly with
`AdaOSMD`. -/
def asLkatyushaAdaOsmdPolicy {n numE : ℕ} (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam α γ : ℝ) (ηExp : Fin numE → ℝ) (z₀ v₀ w₀ : E)
    (hist : List (Fin n × Bool)) : Fin n → ℝ :=
  let ens := (asLkatyushaAdaOsmdState g η θ₁ θ₂ κ Lparam α γ ηExp z₀ v₀ w₀ hist).2.2.2.2
  adaOsmdMixture ens.1 ens.2

@[simp, grind =]
theorem asLkatyushaAdaOsmdPolicy_nil {n numE : ℕ} (hE : 0 < numE) (g : Fin n → E → E)
    (η : ℕ → ℝ) (θ₁ θ₂ κ Lparam α γ : ℝ) (ηExp : Fin numE → ℝ) (z₀ v₀ w₀ : E) :
    asLkatyushaAdaOsmdPolicy g η θ₁ θ₂ κ Lparam α γ ηExp z₀ v₀ w₀ [] = uniformDist n := by
  funext i
  simp only [asLkatyushaAdaOsmdPolicy, asLkatyushaAdaOsmdState, List.foldl_nil,
    adaOsmdMixture_apply, adaOsmdInit_fst, adaOsmdInit_snd, uniformDist_apply, ← sum_mul,
    (isProbDist_adaOsmdInitWeight hE).sum_eq_one, one_mul]

/-- Every distribution emitted by `asLkatyushaAdaOsmdPolicy` belongs to `truncatedSimplex n α`
when `0 < n`, `0 < numE`, and `0 < α ≤ 1`. -/
theorem asLkatyushaAdaOsmdPolicy_mem_truncatedSimplex {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam γ : ℝ) (ηExp : Fin numE → ℝ) (z₀ v₀ w₀ : E)
    (hist : List (Fin n × Bool)) :
    asLkatyushaAdaOsmdPolicy g η θ₁ θ₂ κ Lparam α γ ηExp z₀ v₀ w₀ hist ∈ truncatedSimplex n α := by
  suffices hinv :
      let ens := (asLkatyushaAdaOsmdState g η θ₁ θ₂ κ Lparam α γ ηExp z₀ v₀ w₀ hist).2.2.2.2
      IsProbDist ens.1 ∧ ∀ e, ens.2 e ∈ truncatedSimplex n α from
    adaOsmdMixture_mem_truncatedSimplex hinv.1 hinv.2
  induction hist using List.reverseRecOn with
  | nil =>
    simp only [asLkatyushaAdaOsmdState, List.foldl_nil, adaOsmdInit_fst, adaOsmdInit_snd]
    exact ⟨isProbDist_adaOsmdInitWeight hE, fun _ ↦ uniformDist_mem_truncatedSimplex hn hα1⟩
  | append_singleton hist ab ih =>
    simp only [asLkatyushaAdaOsmdState, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    exact ⟨isProbDist_adaOsmdStep_fst α γ ηExp ih.1 ab.1 _,
      adaOsmdStep_snd_mem_truncatedSimplex hα0 hα1 γ ηExp ih.2 ab.1 _⟩

/-- `asLkatyushaAdaOsmdPolicy` produces valid probability distributions at all histories. -/
theorem isProbDist_asLkatyushaAdaOsmdPolicy {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam γ : ℝ) (ηExp : Fin numE → ℝ) (z₀ v₀ w₀ : E)
    (hist : List (Fin n × Bool)) :
    IsProbDist (asLkatyushaAdaOsmdPolicy g η θ₁ θ₂ κ Lparam α γ ηExp z₀ v₀ w₀ hist) :=
  (mem_truncatedSimplex_iff.mp
    (asLkatyushaAdaOsmdPolicy_mem_truncatedSimplex hn hE hα0 hα1 g η θ₁ θ₂ κ Lparam γ ηExp z₀ v₀ w₀
      hist)).1

/-- Every coordinate of `asLkatyushaAdaOsmdPolicy` is strictly positive for `0 < α ≤ 1`. -/
theorem asLkatyushaAdaOsmdPolicy_pos {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (g : Fin n → E → E) (η : ℕ → ℝ)
    (θ₁ θ₂ κ Lparam γ : ℝ) (ηExp : Fin numE → ℝ) (z₀ v₀ w₀ : E)
    (hist : List (Fin n × Bool)) (i : Fin n) :
    0 < asLkatyushaAdaOsmdPolicy g η θ₁ θ₂ κ Lparam α γ ηExp z₀ v₀ w₀ hist i :=
  pos_of_mem_truncatedSimplex hα0
    (asLkatyushaAdaOsmdPolicy_mem_truncatedSimplex hn hE hα0 hα1 g η θ₁ θ₂ κ Lparam γ ηExp z₀ v₀ w₀
      hist) i

end CoupledAdaOSMD

section VarianceBenefit

variable {E : Type*} [NormedAddCommGroup E]

/-- Cumulative adaptive-sampling variance-reduction benefit
$\Delta V = \sum_{t=0}^T \alpha^T \mathbb{E}[V_e^t(\mathbf{p}^{\mathrm{IS}}) - V_e^t(\mathbf{p}^t)]$
relative to static importance sampling. -/
def cumVarianceBenefit {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (L : Fin n → ℝ) (g : Fin n → E → E) (xSeq wSeq : ℕ → Ω → E)
    (pSeq : ℕ → Ω → Fin n → ℝ) (αRate : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), αRate ^ T *
    ∫ ω, (effSamplingVar g (xSeq t ω) (wSeq t ω) (importanceSamplingDist L) -
      effSamplingVar g (xSeq t ω) (wSeq t ω) (pSeq t ω)) ∂μ

theorem cumVarianceBenefit_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (L : Fin n → ℝ) (g : Fin n → E → E) (xSeq wSeq : ℕ → Ω → E)
    (pSeq : ℕ → Ω → Fin n → ℝ) (αRate : ℝ) (T : ℕ) :
    cumVarianceBenefit μ L g xSeq wSeq pSeq αRate T =
      ∑ t ∈ Finset.range (T + 1), αRate ^ T *
        ∫ ω, (effSamplingVar g (xSeq t ω) (wSeq t ω) (importanceSamplingDist L) -
          effSamplingVar g (xSeq t ω) (wSeq t ω) (pSeq t ω)) ∂μ := by rfl

/-- Under oracle dynamic sampling $\mathbf{p}_\star^t$, `cumVarianceBenefit` is nonnegative for any
$\alpha \ge 0$, `0 < n`, and $L_i > 0$. -/
theorem cumVarianceBenefit_oracle_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) (μ : Measure Ω)
    (g : Fin n → E → E) (xSeq wSeq : ℕ → Ω → E) {αRate : ℝ} (hα : 0 ≤ αRate) (T : ℕ) :
    0 ≤ cumVarianceBenefit μ L g xSeq wSeq
      (fun t ω ↦ oracleSamplingDist g (xSeq t ω) (wSeq t ω)) αRate T := by
  rw [cumVarianceBenefit_def]
  refine sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hα T) (integral_nonneg fun ω ↦ ?_)
  exact sub_nonneg.mpr
    (effSamplingVar_oracleSamplingDist_le_importanceSamplingDist hn hL g (xSeq t ω) (wSeq t ω))

end VarianceBenefit

end Papers.arxiv_2201_13387
