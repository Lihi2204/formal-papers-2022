module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13159.SRWADecompositions
public import Papers.arxiv_2210_13159.BinomialAsymptotics
public import Mathlib.Data.Fin.Tuple.Sort

import TauCeti.Probability.Distributions.Bernoulli.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Generating Model, Exact `P`/`Q`/`R` Formulas, and Asymptotic Johnson $S_B$ Laws

Formalization of the parametric bootstrap test (`algo:bootstrap`), the clause-generating model and
$\mathrm{Alfa}$ expected runtime (`algo:generating_model`, `algo:res`, `algo:main`), exact
conditional probability formulas for the random variables `P`, `Q`, and `R`
(`eq:DarstellungVonPAlsBruch`, `sec:analysis_Q`, `sec:AnalysisOfR`), their asymptotic Johnson
$S_B$ distributional theorems (`prop:PIsAsympSB`, `prop:QisAsyJSBdist`, `sec:AnalysisOfR`), and
joint non-vacuity.

## Main declarations

* `bootstrapOrderStat`, `bootstrapRejects`, `bootstrapSampleMeasure`, `bootstrap_nonvacuity`
* `genClauseSet`, `genMeasure`, `resGenMeasure`, `ae_genClauseSet_eval_zero_or_one`,
  `alfaExpectedRuntime`, `alfaMeanExpectedRuntime`
* `hasLaw_card_inter_genClauseSet`, `hasLaw_card_unsatClausesWithVar_genClauseSet`,
  `hasLaw_card_unsatClausesWithoutVar_genClauseSet`, `hasLaw_card_unsatClauses_genClauseSet`,
  `indepFun_card_unsatClausesWithVar_withoutVar`
* `rvP`, `rvQ`, `rvR`, `rvP_eq_of_constLen`, `rvP_toReal_eq_inv_mul_inv_add_div`,
  `rvQ_eq`, `rvQ_toReal_eq_inv_add_div`, `rvR_eq`, `rvR_toReal_eq_inv_add_div`
* `johnsonInvAdd`, `johnsonInvScaledAdd`, `prop_PIsAsympSB`, `prop_QisAsyJSBdist`,
  `prop_RisAsyJSBdist`, `randomVariables_nonvacuity`

## Source correspondence

`main.tex`: `\label{algo:bootstrap}`, `\label{algo:main}`,
`\label{algo:res}`, `\label{algo:generating_model}`, `\label{prop:PIsAsympSB}`,
`\label{eq:DarstellungVonPAlsBruch}`, `\label{prop:QisAsyJSBdist}`, `\label{sec:analysis_Q}`,
`\label{sec:AnalysisOfR}`.

## Formalization notes

See `Papers/arxiv-2210.13159/README.md` (`## Formalization Notes` and `## Refuted Key Results`);
the unlabelled `MainResult` theorem in Section 4.5 (`main.tex:3023-3025`) is omitted as a
downstream dependent of the refuted fixed-`L` recursion claims, while `\label{algo:main}`
(`alfaExpectedRuntime`, `alfaMeanExpectedRuntime`) is formalized.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2210_13159

open BooleanFunction

section BootstrapTest

/-- The `⌊(1 - α) * N⌋`-th order statistic (1-indexed, clamped into `Fin N`) of `stats`. -/
def bootstrapOrderStat {N : ℕ} (hN : 0 < N) (stats : Fin N → ℝ) (α : ℝ) : ℝ :=
  (stats ∘ Tuple.sort stats)
    ⟨min (max (Nat.floor ((1 - α) * (N : ℝ))) 1 - 1) (N - 1), by omega⟩

/-- Definitional unfolding of `bootstrapOrderStat`. -/
lemma bootstrapOrderStat_def {N : ℕ} (hN : 0 < N) (stats : Fin N → ℝ) (α : ℝ) :
    bootstrapOrderStat hN stats α = (stats ∘ Tuple.sort stats)
      ⟨min (max (Nat.floor ((1 - α) * (N : ℝ))) 1 - 1) (N - 1), by omega⟩ := by
  rw [bootstrapOrderStat]

/-- Pointwise evaluation of `bootstrapOrderStat`. -/
lemma bootstrapOrderStat_apply {N : ℕ} (hN : 0 < N) (stats : Fin N → ℝ) (α : ℝ) :
    bootstrapOrderStat hN stats α = stats (Tuple.sort stats
      ⟨min (max (Nat.floor ((1 - α) * (N : ℝ))) 1 - 1) (N - 1), by omega⟩) := by
  rw [bootstrapOrderStat_def]; rfl

/-- Parametric bootstrap rejection rule (`algo:bootstrap`): reject when `obsStat` exceeds the
`⌊(1 - α) * N⌋`-th bootstrap order statistic. -/
def bootstrapRejects (obsStat : ℝ) {N : ℕ} (hN : 0 < N) (bootStats : Fin N → ℝ) (α : ℝ) : Prop :=
  bootstrapOrderStat hN bootStats α < obsStat

/-- Definitional unfolding of `bootstrapRejects`. -/
lemma bootstrapRejects_def (obsStat : ℝ) {N : ℕ} (hN : 0 < N) (bootStats : Fin N → ℝ) (α : ℝ) :
    bootstrapRejects obsStat hN bootStats α = (bootstrapOrderStat hN bootStats α < obsStat) := by
  rw [bootstrapRejects]

/-- Characterization of `bootstrapRejects`. -/
@[simp]
lemma bootstrapRejects_iff (obsStat : ℝ) {N : ℕ} (hN : 0 < N) (bootStats : Fin N → ℝ) (α : ℝ) :
    bootstrapRejects obsStat hN bootStats α ↔ bootstrapOrderStat hN bootStats α < obsStat :=
  Iff.of_eq (bootstrapRejects_def obsStat hN bootStats α)

/-- Joint sampling measure for `N` bootstrap replicates of `m` pairs `(z_{j,i}, ξ_{j,i})` drawn
i.i.d. from `(johnsonSBMeasure γ δ lam ξ) × (gaussianReal 0 noiseVar)`. -/
def bootstrapSampleMeasure (N m : ℕ) (γ δ lam ξ : ℝ) (noiseVar : ℝ≥0) :
    Measure (Fin N → Fin m → ℝ × ℝ) :=
  Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin m ↦
    (johnsonSBMeasure γ δ lam ξ).prod (gaussianReal 0 noiseVar)

/-- Definitional unfolding of `bootstrapSampleMeasure`. -/
lemma bootstrapSampleMeasure_def (N m : ℕ) (γ δ lam ξ : ℝ) (noiseVar : ℝ≥0) :
    bootstrapSampleMeasure N m γ δ lam ξ noiseVar = Measure.pi fun _ : Fin N ↦
      Measure.pi fun _ : Fin m ↦ (johnsonSBMeasure γ δ lam ξ).prod (gaussianReal 0 noiseVar) := by
  rw [bootstrapSampleMeasure]

/-- Whenever `0 < δ` and `0 < lam`, `bootstrapSampleMeasure` is a probability measure. -/
theorem instIsProbabilityMeasureBootstrapSampleMeasure (N m : ℕ) {γ δ lam ξ : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (noiseVar : ℝ≥0) :
    IsProbabilityMeasure (bootstrapSampleMeasure N m γ δ lam ξ noiseVar) := by
  rw [bootstrapSampleMeasure_def]
  have : IsProbabilityMeasure (johnsonSBMeasure γ δ lam ξ) :=
    isProbabilityMeasure_johnsonSBMeasure hδ hlam
  infer_instance

/-- Concrete non-vacuity of the parametric bootstrap test (`N = 20`, `α = 1/20`): both
acceptance (`obs = 19`) and rejection (`obs = 20`) occur on a non-degenerate statistic vector, and
the joint bootstrap sampling measure is a probability measure. -/
theorem bootstrap_nonvacuity :
    ∃ (N m : ℕ) (hN : 0 < N) (bootStats : Fin N → ℝ) (α obsAccept obsReject : ℝ),
      0 < α ∧ α < 1 ∧
        ¬ bootstrapRejects obsAccept hN bootStats α ∧
        bootstrapRejects obsReject hN bootStats α ∧
        IsProbabilityMeasure (bootstrapSampleMeasure N m 0 1 1 0 1) := by
  refine ⟨20, 5, by omega, fun i : Fin 20 ↦ (i.1 : ℝ) + 1, 1 / 20, 19, 20,
    by norm_num, by norm_num, ?_, ?_,
    instIsProbabilityMeasureBootstrapSampleMeasure 20 5 zero_lt_one zero_lt_one 1⟩
  · have hmono : Monotone (fun i : Fin 20 ↦ (i.1 : ℝ) + 1) := fun i j hij ↦
      add_le_add (Nat.cast_le.mpr hij) le_rfl
    have hsort : Tuple.sort (fun i : Fin 20 ↦ (i.1 : ℝ) + 1) = Equiv.refl _ :=
      (Tuple.sort_eq_refl_iff_monotone).mpr hmono
    have hfl : Nat.floor ((1 - (1 / 20 : ℝ)) * ((20 : ℕ) : ℝ)) = 19 := by
      rw [show (1 - (1 / 20 : ℝ)) * ((20 : ℕ) : ℝ) = (19 : ℕ) by norm_num, Nat.floor_natCast]
    rw [bootstrapRejects_iff, bootstrapOrderStat_apply, hsort, Equiv.refl_apply]
    simp only [hfl]; norm_num
  · have hmono : Monotone (fun i : Fin 20 ↦ (i.1 : ℝ) + 1) := fun i j hij ↦
      add_le_add (Nat.cast_le.mpr hij) le_rfl
    have hsort : Tuple.sort (fun i : Fin 20 ↦ (i.1 : ℝ) + 1) = Equiv.refl _ :=
      (Tuple.sort_eq_refl_iff_monotone).mpr hmono
    have hfl : Nat.floor ((1 - (1 / 20 : ℝ)) * ((20 : ℕ) : ℝ)) = 19 := by
      rw [show (1 - (1 / 20 : ℝ)) * ((20 : ℕ) : ℝ) = (19 : ℕ) by norm_num, Nat.floor_natCast]
    rw [bootstrapRejects_iff, bootstrapOrderStat_apply, hsort, Equiv.refl_apply]
    simp only [hfl]; norm_num

end BootstrapTest

section GeneratingModel

variable {n : ℕ}

/-- Random subset `L(ω)` generated from clause pool `LL` by including `K ∈ LL` iff `ω K = 1`
(`algo:generating_model`). -/
def genClauseSet (LL : CNFFormula n) (ω : ↥LL → ℕ) : CNFFormula n :=
  (Finset.univ.filter fun K : ↥LL ↦ ω K = 1).image Subtype.val

/-- Definitional unfolding of `genClauseSet`. -/
lemma genClauseSet_def (LL : CNFFormula n) (ω : ↥LL → ℕ) :
    genClauseSet LL ω = (Finset.univ.filter fun K : ↥LL ↦ ω K = 1).image Subtype.val := by
  rw [genClauseSet]

/-- Membership characterization for `genClauseSet`. -/
@[simp]
lemma mem_genClauseSet_iff {LL : CNFFormula n} {ω : ↥LL → ℕ} {K : Clause n} :
    K ∈ genClauseSet LL ω ↔ ∃ hK : K ∈ LL, ω ⟨K, hK⟩ = 1 := by
  rw [genClauseSet_def, Finset.mem_image]
  refine ⟨fun ⟨K', hK', hval⟩ ↦ hval ▸ ⟨K'.2, (Finset.mem_filter.mp hK').2⟩, ?_⟩
  rintro ⟨hK, h1⟩
  exact ⟨⟨K, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩

/-- Every realized clause set `genClauseSet LL ω` is a subset of `LL`. -/
lemma genClauseSet_subset (LL : CNFFormula n) (ω : ↥LL → ℕ) : genClauseSet LL ω ⊆ LL :=
  fun _ hK ↦ (mem_genClauseSet_iff.mp hK).1

/-- Disjointness from `F` transfers from `LL` to `genClauseSet LL ω`. -/
lemma disjoint_genClauseSet_of_disjoint {F LL : CNFFormula n} (hdisj : Disjoint F LL)
    (ω : ↥LL → ℕ) : Disjoint F (genClauseSet LL ω) :=
  hdisj.mono_right (genClauseSet_subset LL ω)

/-- Any realized clause set sampled from `resClosure w F \ F` (`algo:res`) is entailed by `F`. -/
lemma entailsSet_genClauseSet_resClosure (F : CNFFormula n) (w : ℕ)
    (ω : ↥(resClosure w F \ F) → ℕ) :
    EntailsSet F (genClauseSet (resClosure w F \ F) ω) :=
  entailsSet_subset (entailsSet_resClosure w F)
    ((genClauseSet_subset (resClosure w F \ F) ω).trans Finset.sdiff_subset)

/-- Product Bernoulli probability measure generating `genClauseSet LL ω`
(`algo:generating_model`). -/
def genMeasure (LL : CNFFormula n) (p : unitInterval) : Measure (↥LL → ℕ) :=
  Measure.pi fun _ : ↥LL ↦ Ber((1 : ℕ), 0, p)

/-- Definitional unfolding of `genMeasure`. -/
lemma genMeasure_def (LL : CNFFormula n) (p : unitInterval) :
    genMeasure LL p = Measure.pi fun _ : ↥LL ↦ Ber((1 : ℕ), 0, p) := by rw [genMeasure]

/-- `genMeasure LL p` is a probability measure. -/
instance instIsProbabilityMeasureGenMeasure (LL : CNFFormula n) (p : unitInterval) :
    IsProbabilityMeasure (genMeasure LL p) := by
  rw [genMeasure_def]; infer_instance

/-- Resolution-based clause generation measure (`algo:res`) on `resClosure w F \ F`. -/
def resGenMeasure (F : CNFFormula n) (w : ℕ) (p : unitInterval) :
    Measure (↥(resClosure w F \ F) → ℕ) :=
  genMeasure (resClosure w F \ F) p

/-- Definitional unfolding of `resGenMeasure`. -/
lemma resGenMeasure_def (F : CNFFormula n) (w : ℕ) (p : unitInterval) :
    resGenMeasure F w p = genMeasure (resClosure w F \ F) p := by rw [resGenMeasure]

/-- `resGenMeasure F w p` is a probability measure. -/
instance instIsProbabilityMeasureResGenMeasure (F : CNFFormula n) (w : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (resGenMeasure F w p) := by
  rw [resGenMeasure_def]; infer_instance

/-- Almost surely under `genMeasure LL p`, every indicator coordinate takes values in `{0, 1}`. -/
lemma ae_genClauseSet_eval_zero_or_one (LL : CNFFormula n) (p : unitInterval) :
    ∀ᵐ ω ∂(genMeasure LL p), ∀ K : ↥LL, ω K = 0 ∨ ω K = 1 := by
  rw [ae_all_iff]; intro K
  have hmp := measurePreserving_eval (fun _ : ↥LL ↦ Ber((1 : ℕ), 0, p)) K
  have hs : MeasurableSet ({0, 1}ᶜ : Set ℕ) := (MeasurableSet.singleton 0 |>.insert 1).compl
  have h0 : Ber((1 : ℕ), 0, p) ({0, 1}ᶜ) = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem p hs (by simp) (by simp)
  rw [ae_iff]
  change genMeasure LL p (Function.eval K ⁻¹' ({0, 1}ᶜ : Set ℕ)) = 0
  rw [genMeasure_def, hmp.measure_preimage hs.nullMeasurableSet, h0]

/-- Expected runtime (`ℝ≥0∞`) of `SRWA` on `F ∪ genClauseSet LL ω` (`algo:main`). -/
def alfaExpectedRuntime (F : CNFFormula n) (hF : SatisfiableCNF F) (LL : CNFFormula n)
    (hEnt : EntailsSet F LL) (ω : ↥LL → ℕ) : ℝ≥0∞ :=
  ERL F hF (genClauseSet LL) (fun ω' ↦ entailsSet_subset hEnt (genClauseSet_subset LL ω')) ω

/-- Definitional unfolding of `alfaExpectedRuntime`. -/
lemma alfaExpectedRuntime_def (F : CNFFormula n) (hF : SatisfiableCNF F) (LL : CNFFormula n)
    (hEnt : EntailsSet F LL) :
    alfaExpectedRuntime F hF LL hEnt = fun ω ↦ ERL F hF (genClauseSet LL)
      (fun ω' ↦ entailsSet_subset hEnt (genClauseSet_subset LL ω')) ω := by
  ext ω; rw [alfaExpectedRuntime]

/-- Pointwise evaluation of `alfaExpectedRuntime`. -/
lemma alfaExpectedRuntime_apply (F : CNFFormula n) (hF : SatisfiableCNF F) (LL : CNFFormula n)
    (hEnt : EntailsSet F LL) (ω : ↥LL → ℕ) :
    alfaExpectedRuntime F hF LL hEnt ω = ERL F hF (genClauseSet LL)
      (fun ω' ↦ entailsSet_subset hEnt (genClauseSet_subset LL ω')) ω := by
  rw [alfaExpectedRuntime_def]

/-- `alfaExpectedRuntime` is finite for every realization `ω`. -/
lemma alfaExpectedRuntime_lt_top (F : CNFFormula n) (hF : SatisfiableCNF F) (LL : CNFFormula n)
    (hEnt : EntailsSet F LL) (ω : ↥LL → ℕ) :
    alfaExpectedRuntime F hF LL hEnt ω < ⊤ := by
  rw [alfaExpectedRuntime_apply, ERL_apply, srwaERUniform_apply]
  exact srwaUniformPathLaw_expectedFlips_lt_top _ _

/-- Mean expected runtime of `Alfa` over clause-generation measure `genMeasure LL p`. -/
def alfaMeanExpectedRuntime (F : CNFFormula n) (hF : SatisfiableCNF F) (LL : CNFFormula n)
    (hEnt : EntailsSet F LL) (p : unitInterval) : ℝ :=
  ∫ ω, (alfaExpectedRuntime F hF LL hEnt ω).toReal ∂(genMeasure LL p)

/-- Definitional unfolding of `alfaMeanExpectedRuntime`. -/
lemma alfaMeanExpectedRuntime_def (F : CNFFormula n) (hF : SatisfiableCNF F) (LL : CNFFormula n)
    (hEnt : EntailsSet F LL) (p : unitInterval) :
    alfaMeanExpectedRuntime F hF LL hEnt p =
      ∫ ω, (alfaExpectedRuntime F hF LL hEnt ω).toReal ∂(genMeasure LL p) := by
  rw [alfaMeanExpectedRuntime]

/-- Pointwise evaluation of `alfaMeanExpectedRuntime`. -/
lemma alfaMeanExpectedRuntime_apply (F : CNFFormula n) (hF : SatisfiableCNF F) (LL : CNFFormula n)
    (hEnt : EntailsSet F LL) (p : unitInterval) :
    alfaMeanExpectedRuntime F hF LL hEnt p =
      ∫ ω, (alfaExpectedRuntime F hF LL hEnt ω).toReal ∂(genMeasure LL p) := by
  rw [alfaMeanExpectedRuntime_def]

private lemma card_inter_genClauseSet_eq_sum (LL S : CNFFormula n) (hS : S ⊆ LL)
    (ω : ↥LL → ℕ) :
    (genClauseSet LL ω ∩ S).card =
      ∑ K : ↥S, if ω ⟨K.1, hS K.2⟩ = 1 then 1 else 0 := by
  have himg : genClauseSet LL ω ∩ S =
      (S.attach.filter fun K : ↥S ↦ ω ⟨K.1, hS K.2⟩ = 1).image Subtype.val := by
    ext K; simp only [Finset.mem_inter, mem_genClauseSet_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and]
    refine ⟨fun ⟨⟨hKL, h1⟩, hKS⟩ ↦ ⟨⟨K, hKS⟩, by simpa using h1, rfl⟩, ?_⟩
    rintro ⟨⟨K', hK'⟩, h1, rfl⟩
    exact ⟨⟨hS hK', h1⟩, hK'⟩
  rw [himg, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter]
  rfl

private lemma unsatClauses_genClauseSet_eq_inter (LL : CNFFormula n) (ω : ↥LL → ℕ)
    (β : Fin n → Bool) :
    unsatClauses (genClauseSet LL ω) β = genClauseSet LL ω ∩ unsatClauses LL β := by
  ext D; simp only [Finset.mem_inter, mem_unsatClauses_iff]
  exact ⟨fun ⟨hD, hf⟩ ↦ ⟨hD, ⟨genClauseSet_subset LL ω hD, hf⟩⟩,
    fun ⟨hD, ⟨_, hf⟩⟩ ↦ ⟨hD, hf⟩⟩

private lemma unsatClausesWithVar_genClauseSet_eq_inter (LL : CNFFormula n) (ω : ↥LL → ℕ)
    (β : Fin n → Bool) (x : Fin n) :
    unsatClausesWithVar (genClauseSet LL ω) β x =
      genClauseSet LL ω ∩ unsatClausesWithVar LL β x := by
  ext D; simp only [Finset.mem_inter, mem_unsatClausesWithVar_iff]
  exact ⟨fun ⟨hD, hf, hx⟩ ↦ ⟨hD, ⟨genClauseSet_subset LL ω hD, hf, hx⟩⟩,
    fun ⟨hD, ⟨_, hf, hx⟩⟩ ↦ ⟨hD, hf, hx⟩⟩

private lemma unsatClausesWithoutVar_genClauseSet_eq_inter (LL : CNFFormula n) (ω : ↥LL → ℕ)
    (β : Fin n → Bool) (x : Fin n) :
    unsatClausesWithoutVar (genClauseSet LL ω) β x =
      genClauseSet LL ω ∩ unsatClausesWithoutVar LL β x := by
  ext D; simp only [Finset.mem_inter, mem_unsatClausesWithoutVar_iff]
  exact ⟨fun ⟨hD, hf, hx⟩ ↦ ⟨hD, ⟨genClauseSet_subset LL ω hD, hf, hx⟩⟩,
    fun ⟨hD, ⟨_, hf, hx⟩⟩ ↦ ⟨hD, hf, hx⟩⟩

/-- For any `S ⊆ LL`, `|(genClauseSet LL ω ∩ S)|` has law `Bin(ℝ, S.card, p)` under
`genMeasure LL p`. -/
theorem hasLaw_card_inter_genClauseSet (LL S : CNFFormula n) (hS : S ⊆ LL) (p : unitInterval) :
    HasLaw (fun ω ↦ ((genClauseSet LL ω ∩ S).card : ℝ))
      (Bin(ℝ, S.card, p)) (genMeasure LL p) := by
  let φ : ℕ → ℕ := fun a ↦ if a = 1 then 1 else 0
  have hφm : Measurable φ := measurable_of_countable φ
  have hindepAll : iIndepFun (fun (K : ↥LL) (ω : ↥LL → ℕ) ↦ φ (ω K)) (genMeasure LL p) := by
    rw [genMeasure_def]; exact iIndepFun_pi fun _ ↦ hφm.aemeasurable
  have hinj : Function.Injective (fun K : ↥S ↦ (⟨K.1, hS K.2⟩ : ↥LL)) := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val : ↥LL → Clause n) hab)
  have hindepS : iIndepFun (fun (K : ↥S) (ω : ↥LL → ℕ) ↦ φ (ω ⟨K.1, hS K.2⟩))
      (genMeasure LL p) := hindepAll.precomp hinj
  have hlawS : ∀ K : ↥S,
      HasLaw (fun ω : ↥LL → ℕ ↦ φ (ω ⟨K.1, hS K.2⟩)) Ber((1 : ℕ), 0, p) (genMeasure LL p) := by
    intro K
    have hev : HasLaw (Function.eval (⟨K.1, hS K.2⟩ : ↥LL)) Ber((1 : ℕ), 0, p)
        (genMeasure LL p) := by
      rw [genMeasure_def]
      exact ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval _ _).map_eq⟩
    have hmap : Measure.map φ Ber((1 : ℕ), 0, p) = Ber((1 : ℕ), 0, p) := by
      rw [map_bernoulliMeasure]; simp [φ]
    have hcomp : HasLaw (fun ω : ↥LL → ℕ ↦ φ (ω ⟨K.1, hS K.2⟩))
        (Measure.map φ Ber((1 : ℕ), 0, p)) (genMeasure LL p) :=
      (⟨hφm.aemeasurable, rfl⟩ : HasLaw φ (Measure.map φ Ber((1 : ℕ), 0, p))
        Ber((1 : ℕ), 0, p)).comp hev
    rwa [hmap] at hcomp
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindepS hlawS
  rw [Fintype.card_coe S] at hsum
  have hcast : HasLaw (fun ω ↦ ((∑ K : ↥S, φ (ω ⟨K.1, hS K.2⟩) : ℕ) : ℝ))
      (Bin(S.card, p).map Nat.cast) (genMeasure LL p) :=
    (⟨measurable_from_top.aemeasurable, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ)
      (Bin(S.card, p).map Nat.cast) Bin(S.card, p)).comp hsum
  refine hcast.congr (ae_of_all _ fun ω ↦ ?_)
  exact congrArg Nat.cast (card_inter_genClauseSet_eq_sum LL S hS ω)

/-- `|(unsatClausesWithVar (genClauseSet LL ω) β x)|` follows `Bin(ℝ, ..., p)`. -/
theorem hasLaw_card_unsatClausesWithVar_genClauseSet (LL : CNFFormula n) (β : Fin n → Bool)
    (x : Fin n) (p : unitInterval) :
    HasLaw (fun ω ↦ ((unsatClausesWithVar (genClauseSet LL ω) β x).card : ℝ))
      (Bin(ℝ, (unsatClausesWithVar LL β x).card, p)) (genMeasure LL p) := by
  have hsub : unsatClausesWithVar LL β x ⊆ LL :=
    fun _ hD ↦ (mem_unsatClausesWithVar_iff.mp hD).1
  refine (hasLaw_card_inter_genClauseSet LL (unsatClausesWithVar LL β x) hsub p).congr
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [unsatClausesWithVar_genClauseSet_eq_inter]

/-- `|(unsatClausesWithoutVar (genClauseSet LL ω) β x)|` follows `Bin(ℝ, ..., p)`. -/
theorem hasLaw_card_unsatClausesWithoutVar_genClauseSet (LL : CNFFormula n) (β : Fin n → Bool)
    (x : Fin n) (p : unitInterval) :
    HasLaw (fun ω ↦ ((unsatClausesWithoutVar (genClauseSet LL ω) β x).card : ℝ))
      (Bin(ℝ, (unsatClausesWithoutVar LL β x).card, p)) (genMeasure LL p) := by
  have hsub : unsatClausesWithoutVar LL β x ⊆ LL :=
    fun _ hD ↦ (mem_unsatClausesWithoutVar_iff.mp hD).1
  refine (hasLaw_card_inter_genClauseSet LL (unsatClausesWithoutVar LL β x) hsub p).congr
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [unsatClausesWithoutVar_genClauseSet_eq_inter]

/-- `|(unsatClauses (genClauseSet LL ω) β)|` follows `Bin(ℝ, ..., p)`. -/
theorem hasLaw_card_unsatClauses_genClauseSet (LL : CNFFormula n) (β : Fin n → Bool)
    (p : unitInterval) :
    HasLaw (fun ω ↦ ((unsatClauses (genClauseSet LL ω) β).card : ℝ))
      (Bin(ℝ, (unsatClauses LL β).card, p)) (genMeasure LL p) := by
  refine (hasLaw_card_inter_genClauseSet LL (unsatClauses LL β)
    (unsatClauses_subset LL β) p).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [unsatClauses_genClauseSet_eq_inter]

/-- Under `genMeasure LL p`, the numbers of falsified clauses with and without variable `x` are
independent. -/
theorem indepFun_card_unsatClausesWithVar_withoutVar (LL : CNFFormula n) (β : Fin n → Bool)
    (x : Fin n) (p : unitInterval) :
    IndepFun (fun ω ↦ ((unsatClausesWithVar (genClauseSet LL ω) β x).card : ℝ))
      (fun ω ↦ ((unsatClausesWithoutVar (genClauseSet LL ω) β x).card : ℝ))
      (genMeasure LL p) := by
  let φ : ℕ → ℕ := fun a ↦ if a = 1 then 1 else 0
  have hφm : Measurable φ := measurable_of_countable φ
  have hindepAll : iIndepFun (fun (K : ↥LL) (ω : ↥LL → ℕ) ↦ φ (ω K)) (genMeasure LL p) := by
    rw [genMeasure_def]; exact iIndepFun_pi fun _ ↦ hφm.aemeasurable
  let T₁ : Finset ↥LL := LL.attach.filter fun K : ↥LL ↦ K.1 ∈ unsatClausesWithVar LL β x
  let T₂ : Finset ↥LL := LL.attach.filter fun K : ↥LL ↦ K.1 ∈ unsatClausesWithoutVar LL β x
  have hTdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun K h1 h2 ↦
    Finset.disjoint_left.mp (disjoint_unsatClausesWithVar_withoutVar LL β x)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hindepFin := hindepAll.indepFun_finset T₁ T₂ hTdisj
    fun K ↦ hφm.comp (measurable_pi_apply K)
  let g₁ : (↥T₁ → ℕ) → ℝ := fun v ↦ ((∑ K : ↥T₁, v K : ℕ) : ℝ)
  let g₂ : (↥T₂ → ℕ) → ℝ := fun v ↦ ((∑ K : ↥T₂, v K : ℕ) : ℝ)
  have hcomp := hindepFin.comp (measurable_of_countable g₁) (measurable_of_countable g₂)
  have hsum_eq : ∀ (U : CNFFormula n) (hU : U ⊆ LL) (ω : ↥LL → ℕ),
      ((∑ K : ↥(LL.attach.filter fun K : ↥LL ↦ K.1 ∈ U), φ (ω K.1) : ℕ) : ℝ) =
        ((genClauseSet LL ω ∩ U).card : ℝ) := by
    intro U hU ω; congr 1
    have hbij : (Finset.univ.filter fun K : ↥(LL.attach.filter fun K : ↥LL ↦ K.1 ∈ U) ↦
        ω K.1 = 1).card = (genClauseSet LL ω ∩ U).card := by
      refine Finset.card_bij (fun K _ ↦ K.1.1) ?_
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_
      · intro K hK
        rw [Finset.mem_filter] at hK
        exact Finset.mem_inter.mpr
          ⟨mem_genClauseSet_iff.mpr ⟨K.1.2, hK.2⟩, (Finset.mem_filter.mp K.2).2⟩
      · intro K hK
        rw [Finset.mem_inter, mem_genClauseSet_iff] at hK
        refine ⟨⟨⟨K, hU hK.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hK.2⟩⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hK.1.2⟩
    rw [← hbij, Finset.card_filter]
  refine hcomp.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · dsimp only [Function.comp_def, g₁]
    rw [unsatClausesWithVar_genClauseSet_eq_inter]
    exact hsum_eq (unsatClausesWithVar LL β x)
      (fun _ hD ↦ (mem_unsatClausesWithVar_iff.mp hD).1) ω
  · dsimp only [Function.comp_def, g₂]
    rw [unsatClausesWithoutVar_genClauseSet_eq_inter]
    exact hsum_eq (unsatClausesWithoutVar LL β x)
      (fun _ hD ↦ (mem_unsatClausesWithoutVar_iff.mp hD).1) ω

end GeneratingModel

section ExactPQRFormulas

variable {n : ℕ}

/-- The random conditional probability `P` (`prop:PIsAsympSB`, `eq:DarstellungVonPAlsBruch`):
probability of flipping variable `x` from `β` at the first selection from `L` (at step `c + 1`),
starting from `α`. -/
def rvP (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α β : Fin n → Bool) (c : ℕ) (x : Fin n) (ω : Ω) :
    ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun _ ↦ flipAtEvent c β x)
    (fun L ↦ initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β) ω

/-- Definitional unfolding of `rvP`. -/
lemma rvP_def (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α β : Fin n → Bool) (c : ℕ) (x : Fin n) :
    rvP F hF Lrv hEnt α β c x = fun ω ↦ probLCond F hF Lrv hEnt (fun _ ↦ flipAtEvent c β x)
      (fun L ↦ initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β) ω := by
  ext ω; rw [rvP]

/-- Pointwise evaluation of `rvP`. -/
@[simp]
lemma rvP_apply (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α β : Fin n → Bool) (c : ℕ) (x : Fin n) (ω : Ω) :
    rvP F hF Lrv hEnt α β c x ω = probLCond F hF Lrv hEnt (fun _ ↦ flipAtEvent c β x)
      (fun L ↦ initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β) ω := by
  rw [rvP_def]

/-- The random conditional probability `Q` (`prop:QisAsyJSBdist`, `sec:analysis_Q`): probability
of not choosing a clause from `L` at step `k`, given `SRWA` started at `α`, reached `γ` after
`k - 1` steps, and avoided `L` on steps `1..k-1`. -/
def rvQ (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L k p = 0})
    (fun L ↦ initEvent α ∩ walkAtEvent (k - 1) γ ∩
      ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}) ω

/-- Definitional unfolding of `rvQ`. -/
lemma rvQ_def (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) (k : ℕ) :
    rvQ F hF Lrv hEnt α γ k = fun ω ↦ probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L k p = 0})
      (fun L ↦ initEvent α ∩ walkAtEvent (k - 1) γ ∩
        ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}) ω := by
  ext ω; rw [rvQ]

/-- Pointwise evaluation of `rvQ`. -/
@[simp]
lemma rvQ_apply (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) (k : ℕ) (ω : Ω) :
    rvQ F hF Lrv hEnt α γ k ω = probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L k p = 0})
      (fun L ↦ initEvent α ∩ walkAtEvent (k - 1) γ ∩
        ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}) ω := by
  rw [rvQ_def]

/-- The random conditional probability `R` (`sec:AnalysisOfR`): probability of choosing a clause
from `L` at step `c + 1`, given `SRWA` started at `α` and is in assignment `γ` at step `c`. -/
def rvR (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) (c : ℕ) (ω : Ω) : ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L (c + 1) p = 1})
    (fun _ ↦ initEvent α ∩ walkAtEvent c γ) ω

/-- Definitional unfolding of `rvR`. -/
lemma rvR_def (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) (c : ℕ) :
    rvR F hF Lrv hEnt α γ c = fun ω ↦
      probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L (c + 1) p = 1})
        (fun _ ↦ initEvent α ∩ walkAtEvent c γ) ω := by
  ext ω; rw [rvR]

/-- Pointwise evaluation of `rvR`. -/
@[simp]
lemma rvR_apply (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) (c : ℕ) (ω : Ω) :
    rvR F hF Lrv hEnt α γ c ω = probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L (c + 1) p = 1})
      (fun _ ↦ initEvent α ∩ walkAtEvent c γ) ω := by
  rw [rvR_def]

private lemma srwaUniformPathLaw_cond_inter_prefix {G : CNFFormula n} (hG : SatisfiableCNF G)
    (α : Fin n → Bool) {B E : Set (ℕ → SRWAState n)} (hB : MeasurableSet B)
    (hpos : srwaUniformPathLaw G hG (initEvent α ∩ B) ≠ 0) :
    (srwaUniformPathLaw G hG)[E | initEvent α ∩ B] =
      (srwaPathLaw G hG α B)⁻¹ * srwaPathLaw G hG α (B ∩ E) ∧
      srwaPathLaw G hG α B ≠ 0 := by
  have hcond : (srwaUniformPathLaw G hG)[|initEvent α ∩ B] = (srwaPathLaw G hG α)[|B] := by
    rw [← cond_cond_eq_cond_inter (measurableSet_initEvent α) hB,
      srwaUniformPathLaw_cond_initEvent]
  have hBpos : srwaPathLaw G hG α B ≠ 0 := by
    intro h0
    rw [← srwaUniformPathLaw_cond_initEvent, cond_apply (measurableSet_initEvent α)] at h0
    rcases mul_eq_zero.mp h0 with hinv | hzero
    · have := srwaUniformPathLaw_initEvent G hG α
      simp [this] at hinv
    · exact hpos hzero
  refine ⟨?_, hBpos⟩
  rw [hcond, cond_apply hB]

private lemma ennreal_prefix_mul_cancel {p a b : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ⊤)
    (hb0 : p * b ≠ 0) : (p * b)⁻¹ * (p * a) = b⁻¹ * a := by
  have hb0' : b ≠ 0 := fun h ↦ hb0 (by rw [h, mul_zero])
  rw [ENNReal.mul_inv (Or.inl hp0) (Or.inl hpTop)]
  calc
    (p⁻¹ * b⁻¹) * (p * a) = (p⁻¹ * p) * (b⁻¹ * a) := by ring
    _ = b⁻¹ * a := by rw [ENNReal.inv_mul_cancel hp0 hpTop, one_mul]

/-- Exact formula for `rvP` when every clause in `Lrv ω` has constant length `ℓ > 0`
(`eq:DarstellungVonPAlsBruch`). -/
theorem rvP_eq_of_constLen (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α β : Fin n → Bool) (c : ℕ)
    (x : Fin n) {ℓ : ℕ} (_hℓ : 0 < ℓ) {ω : Ω} (hdisj : Disjoint F (Lrv ω))
    (hlen : ∀ K ∈ Lrv ω, K.card = ℓ)
    (hpos : srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
      (initEvent α ∩ firstSelEvent (Lrv ω) c ∩ walkAtEvent c β) ≠ 0) :
    rvP F hF Lrv hEnt α β c x ω =
      (ℓ : ℝ≥0∞)⁻¹ * ((unsatClausesWithVar (Lrv ω) β x).card : ℝ≥0∞) /
        ((unsatClauses (Lrv ω) β).card : ℝ≥0∞) := by
  set L := Lrv ω
  let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ω)
  have hmB : MeasurableSet (firstSelEvent L c ∩ walkAtEvent c β) :=
    (measurableSet_firstSelEvent L c).inter (measurableSet_walkAtEvent c β)
  have hpos' : srwaUniformPathLaw (F ∪ L) hFL
      (initEvent α ∩ (firstSelEvent L c ∩ walkAtEvent c β)) ≠ 0 := by
    simpa only [inter_assoc] using hpos
  obtain ⟨hcond, hBpos⟩ := srwaUniformPathLaw_cond_inter_prefix hFL α hmB hpos'
  have hunsat : evalCNF (F ∪ L) β = false := by
    by_contra htf
    exact hBpos (srwaPathLaw_firstSel_inter_walkAt_eq_zero_of_evalCNF_true hFL α β c c le_rfl
      (Bool.eq_true_of_not_eq_false htf))
  let A : Set (Fin (c + 1) → SRWAState n) := {w | (w (Fin.last c)).assign = β ∧
    ∀ j : Fin (c + 1), 1 ≤ j.1 → ¬ ∃ K ∈ L, (w j).chosen = some K}
  have hAβ : ∀ w ∈ A, (w (Fin.last c)).assign = β := fun _ hw ↦ hw.1
  let S₁ : Set (SRWAState n) := {s' | ∃ K ∈ L, s'.chosen = some K}
  let S₂ : Set (SRWAState n) := {s' | (∃ K ∈ L, s'.chosen = some K) ∧ s'.assign = flipVar β x}
  have hB_eq : firstSelEvent L c ∩ walkAtEvent c β =
      (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A) ∩ {p | p (c + 1) ∈ S₁} := by
    ext p
    simp only [Set.mem_inter_iff, mem_firstSelEvent_iff, mem_walkAtEvent_iff, Set.mem_preimage,
      TauCeti.Probability.prefixProj_apply, A, Set.mem_ofPred_eq, Fin.val_last, selInd_apply, S₁]
    constructor
    · rintro ⟨⟨hsel, hj⟩, hβ⟩
      have hsel' : ∃ K ∈ L, (p (c + 1)).chosen = some K := by by_contra h; simp [h] at hsel
      refine ⟨⟨hβ, fun j hj1 ↦ ?_⟩, hsel'⟩
      have hj' := hj j.1 (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      by_contra h; simp [h] at hj'
    · rintro ⟨⟨hβ, hj⟩, hsel⟩
      refine ⟨⟨ite_eq_left_iff.mpr fun nh ↦ (nh hsel).elim, fun j hjc ↦ ?_⟩, hβ⟩
      have hjc' := Finset.mem_Icc.mp hjc
      exact ite_eq_right_iff.mpr fun hh ↦ (hj ⟨j, by omega⟩ hjc'.1 hh).elim
  have hBE_eq : firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x =
      (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A) ∩ {p | p (c + 1) ∈ S₂} := by
    ext p
    simp only [Set.mem_inter_iff, mem_firstSelEvent_iff, mem_walkAtEvent_iff, mem_flipAtEvent_iff,
      Set.mem_preimage, TauCeti.Probability.prefixProj_apply, A, Set.mem_ofPred_eq, Fin.val_last,
      selInd_apply, S₂]
    constructor
    · rintro ⟨⟨⟨hsel, hj⟩, hβ⟩, _, hfl⟩
      have hsel' : ∃ K ∈ L, (p (c + 1)).chosen = some K := by by_contra h; simp [h] at hsel
      refine ⟨⟨hβ, fun j hj1 ↦ ?_⟩, hsel', hfl⟩
      have hj' := hj j.1 (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      by_contra h; simp [h] at hj'
    · rintro ⟨⟨hβ, hj⟩, hsel, hfl⟩
      refine ⟨⟨⟨ite_eq_left_iff.mpr fun nh ↦ (nh hsel).elim, fun j hjc ↦ ?_⟩, hβ⟩, hβ, hfl⟩
      have hjc' := Finset.mem_Icc.mp hjc
      exact ite_eq_right_iff.mpr fun hh ↦ (hj ⟨j, by omega⟩ hjc'.1 hh).elim
  have hden := srwaPathLaw_prefix_inter_next_eq_mul (F ∪ L) hFL α β c hAβ S₁
  have hnum := srwaPathLaw_prefix_inter_next_eq_mul (F ∪ L) hFL α β c hAβ S₂
  have hBpos' : srwaPathLaw (F ∪ L) hFL α
      (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A) *
      srwaKernel (F ∪ L) hFL ⟨β, none⟩ S₁ ≠ 0 := by rwa [← hden, ← hB_eq]
  have hAp_pos : srwaPathLaw (F ∪ L) hFL α
      (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A) ≠ 0 := fun h ↦
    hBpos' (by rw [h, zero_mul])
  rw [rvP_apply, probLCond_apply, inter_assoc, hcond, hBE_eq, hB_eq, hden, hnum,
    ennreal_prefix_mul_cancel hAp_pos (measure_ne_top _ _) hBpos',
    srwaKernel_chosen_mem_union hFL hdisj hunsat,
    srwaKernel_chosen_mem_and_flip hFL hunsat x]
  have hsum : ∑ K ∈ unsatClausesWithVar L β x, (K.card : ℝ≥0∞)⁻¹ =
      ((unsatClausesWithVar L β x).card : ℝ≥0∞) * (ℓ : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_congr rfl fun K hK ↦ by rw [hlen K (mem_unsatClausesWithVar_iff.mp hK).1],
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hFL_pos : (unsatClauses (F ∪ L) β).card ≠ 0 :=
    ((evalCNF_eq_false_iff_unsatClauses_nonempty (F ∪ L) β).mp hunsat).card_ne_zero
  have hFL_ne0 : ((unsatClauses (F ∪ L) β).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hFL_pos
  have hFL_neTop : ((unsatClauses (F ∪ L) β).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hL_pos : (unsatClauses L β).card ≠ 0 := by
    intro h0
    have hk0 : srwaKernel (F ∪ L) hFL ⟨β, none⟩ S₁ = 0 := by
      rw [srwaKernel_chosen_mem_union hFL hdisj hunsat, h0, Nat.cast_zero, ENNReal.zero_div]
    exact hBpos' (by rw [hk0, mul_zero])
  have hL_ne0 : ((unsatClauses L β).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos
  have hL_neTop : ((unsatClauses L β).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  dsimp only
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hL_neTop) (Or.inr hL_ne0), inv_inv]
  calc
    ((unsatClauses (F ∪ Lrv ω) β).card : ℝ≥0∞) * ((unsatClauses L β).card : ℝ≥0∞)⁻¹ *
        (((unsatClauses (F ∪ Lrv ω) β).card : ℝ≥0∞)⁻¹ *
          (((unsatClausesWithVar L β x).card : ℝ≥0∞) * (ℓ : ℝ≥0∞)⁻¹))
        = (((unsatClauses (F ∪ L) β).card : ℝ≥0∞) *
            ((unsatClauses (F ∪ L) β).card : ℝ≥0∞)⁻¹) *
            ((ℓ : ℝ≥0∞)⁻¹ * ((unsatClausesWithVar L β x).card : ℝ≥0∞) *
              ((unsatClauses L β).card : ℝ≥0∞)⁻¹) := by ring
    _ = ((ℓ : ℝ≥0∞)⁻¹ * ((unsatClausesWithVar L β x).card : ℝ≥0∞)) /
          ((unsatClauses L β).card : ℝ≥0∞) := by
        rw [ENNReal.mul_inv_cancel hFL_ne0 hFL_neTop, one_mul, ENNReal.div_eq_inv_mul, mul_comm]

/-- Real-valued reciprocal decomposition of `rvP` when
`0 < (unsatClausesWithVar (Lrv ω) β x).card` (`eq:DarstellungVonPAlsBruch`). -/
theorem rvP_toReal_eq_inv_mul_inv_add_div (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α β : Fin n → Bool) (c : ℕ)
    (x : Fin n) {ℓ : ℕ} (hℓ : 0 < ℓ) {ω : Ω} (hdisj : Disjoint F (Lrv ω))
    (hlen : ∀ K ∈ Lrv ω, K.card = ℓ)
    (hInPos : 0 < (unsatClausesWithVar (Lrv ω) β x).card)
    (hpos : srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
      (initEvent α ∩ firstSelEvent (Lrv ω) c ∩ walkAtEvent c β) ≠ 0) :
    (rvP F hF Lrv hEnt α β c x ω).toReal =
      ((ℓ : ℝ) * (1 + ((unsatClausesWithoutVar (Lrv ω) β x).card : ℝ) /
        ((unsatClausesWithVar (Lrv ω) β x).card : ℝ)))⁻¹ := by
  rw [rvP_eq_of_constLen F hF Lrv hEnt α β c x hℓ hdisj hlen hpos, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_inv, card_unsatClauses_eq_add (Lrv ω) β x, Nat.cast_add,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast]
  have hIn : (0 : ℝ) < (unsatClausesWithVar (Lrv ω) β x).card := Nat.cast_pos.mpr hInPos
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  field_simp [hIn.ne', hℓR.ne']

/-- Exact formula for `rvQ` (`sec:analysis_Q`). -/
theorem rvQ_eq (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) {k : ℕ} (hk : 1 ≤ k) {ω : Ω}
    (hdisj : Disjoint F (Lrv ω)) (hunsat : evalCNF (F ∪ Lrv ω) γ = false)
    (hpos : srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
      (initEvent α ∩ walkAtEvent (k - 1) γ ∩
        ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd (Lrv ω) j p = 0}) ≠ 0) :
    rvQ F hF Lrv hEnt α γ k ω =
      ((unsatClauses F γ).card : ℝ≥0∞) / ((unsatClauses (F ∪ Lrv ω) γ).card : ℝ≥0∞) := by
  set L := Lrv ω
  let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ω)
  let t := k - 1
  have htk : t + 1 = k := Nat.sub_add_cancel hk
  have hmB : MeasurableSet (walkAtEvent t γ ∩ ⋂ j ∈ Finset.Icc 1 t, {p | selInd L j p = 0}) :=
    (measurableSet_walkAtEvent t γ).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_selInd_eq L j 0)
  have hpos' : srwaUniformPathLaw (F ∪ L) hFL
      (initEvent α ∩ (walkAtEvent t γ ∩ ⋂ j ∈ Finset.Icc 1 t, {p | selInd L j p = 0})) ≠ 0 := by
    simpa only [inter_assoc] using hpos
  obtain ⟨hcond, hBpos⟩ := srwaUniformPathLaw_cond_inter_prefix hFL α hmB hpos'
  let A : Set (Fin (t + 1) → SRWAState n) := {w | (w (Fin.last t)).assign = γ ∧
    ∀ j : Fin (t + 1), 1 ≤ j.1 → ¬ ∃ K ∈ L, (w j).chosen = some K}
  have hAγ : ∀ w ∈ A, (w (Fin.last t)).assign = γ := fun _ hw ↦ hw.1
  let S : Set (SRWAState n) := {s' | ¬ ∃ K ∈ L, s'.chosen = some K}
  have hB_eq : walkAtEvent t γ ∩ ⋂ j ∈ Finset.Icc 1 t, {p | selInd L j p = 0} =
      TauCeti.Probability.prefixProj (SRWAState n) (t + 1) ⁻¹' A := by
    ext p
    simp only [Set.mem_inter_iff, mem_walkAtEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_preimage, TauCeti.Probability.prefixProj_apply, A, Fin.val_last, selInd_apply]
    refine ⟨fun ⟨hγ, hj⟩ ↦ ⟨hγ, fun j hj1 ↦ ?_⟩, fun ⟨hγ, hj⟩ ↦ ⟨hγ, fun j hjc ↦ ?_⟩⟩
    · have hj' := hj j.1 (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      by_contra h; simp [h] at hj'
    · have hjc' := Finset.mem_Icc.mp hjc
      exact ite_eq_right_iff.mpr fun hh ↦ (hj ⟨j, by omega⟩ hjc'.1 hh).elim
  have hBE_eq : (walkAtEvent t γ ∩ ⋂ j ∈ Finset.Icc 1 t, {p | selInd L j p = 0}) ∩
        {p | selInd L k p = 0} =
      (TauCeti.Probability.prefixProj (SRWAState n) (t + 1) ⁻¹' A) ∩ {p | p (t + 1) ∈ S} := by
    rw [hB_eq]; ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, htk, selInd_apply, S]
    refine and_congr_right fun _ ↦ ⟨fun h hh ↦ by simp [hh] at h,
      fun h ↦ ite_eq_right_iff.mpr fun hh ↦ (h hh).elim⟩
  have hnum := srwaPathLaw_prefix_inter_next_eq_mul (F ∪ L) hFL α γ t hAγ S
  have hAp_pos : srwaPathLaw (F ∪ L) hFL α
      (TauCeti.Probability.prefixProj (SRWAState n) (t + 1) ⁻¹' A) ≠ 0 := by rwa [← hB_eq]
  rw [rvQ_apply, probLCond_apply, inter_assoc, hcond, hBE_eq, hnum, hB_eq, ← mul_assoc,
    ENNReal.inv_mul_cancel hAp_pos (measure_ne_top _ _), one_mul,
    srwaKernel_chosen_notMem_union hFL hdisj hunsat]

/-- Real-valued reciprocal decomposition of `rvQ` when `evalCNF F γ = false`
(`sec:analysis_Q`). -/
theorem rvQ_toReal_eq_inv_add_div (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) {k : ℕ}
    (hk : 1 ≤ k) {ω : Ω} (hdisj : Disjoint F (Lrv ω)) (hF_unsat : evalCNF F γ = false)
    (hpos : srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
      (initEvent α ∩ walkAtEvent (k - 1) γ ∩
        ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd (Lrv ω) j p = 0}) ≠ 0) :
    (rvQ F hF Lrv hEnt α γ k ω).toReal =
      (1 + ((unsatClauses (Lrv ω) γ).card : ℝ) / ((unsatClauses F γ).card : ℝ))⁻¹ := by
  have hunsat : evalCNF (F ∪ Lrv ω) γ = false := by
    rw [evalCNF_union, hF_unsat, Bool.false_and]
  rw [rvQ_eq F hF Lrv hEnt α γ hk hdisj hunsat hpos, ENNReal.toReal_div,
    card_unsatClauses_union_of_disjoint hdisj γ, Nat.cast_add,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast]
  have hF_pos : (0 : ℝ) < (unsatClauses F γ).card := Nat.cast_pos.mpr
    ((evalCNF_eq_false_iff_unsatClauses_nonempty F γ).mp hF_unsat).card_pos
  field_simp [hF_pos.ne']

/-- Exact formula for `rvR` (`sec:AnalysisOfR`). -/
theorem rvR_eq (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) (c : ℕ) {ω : Ω}
    (hdisj : Disjoint F (Lrv ω)) (hunsat : evalCNF (F ∪ Lrv ω) γ = false)
    (hpos : srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
      (initEvent α ∩ walkAtEvent c γ) ≠ 0) :
    rvR F hF Lrv hEnt α γ c ω =
      ((unsatClauses (Lrv ω) γ).card : ℝ≥0∞) / ((unsatClauses (F ∪ Lrv ω) γ).card : ℝ≥0∞) := by
  set L := Lrv ω
  let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ω)
  obtain ⟨hcond, hBpos⟩ :=
    srwaUniformPathLaw_cond_inter_prefix hFL α (measurableSet_walkAtEvent c γ) hpos
  let A : Set (Fin (c + 1) → SRWAState n) := {w | (w (Fin.last c)).assign = γ}
  have hAγ : ∀ w ∈ A, (w (Fin.last c)).assign = γ := fun _ hw ↦ hw
  let S : Set (SRWAState n) := {s' | ∃ K ∈ L, s'.chosen = some K}
  have hB_eq : walkAtEvent c γ =
      TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A := by
    ext p; simp [A, TauCeti.Probability.prefixProj_apply]
  have hBE_eq : walkAtEvent c γ ∩ {p | selInd L (c + 1) p = 1} =
      (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A) ∩ {p | p (c + 1) ∈ S} := by
    rw [hB_eq]; ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, selInd_apply, S]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ by by_contra hn; simp [hn] at h,
      fun h ↦ ite_eq_left_iff.mpr fun nh ↦ (nh h).elim⟩
  have hnum := srwaPathLaw_prefix_inter_next_eq_mul (F ∪ L) hFL α γ c hAγ S
  have hAp_pos : srwaPathLaw (F ∪ L) hFL α
      (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A) ≠ 0 := by rwa [← hB_eq]
  rw [rvR_apply, probLCond_apply, hcond, hBE_eq, hnum, hB_eq, ← mul_assoc,
    ENNReal.inv_mul_cancel hAp_pos (measure_ne_top _ _), one_mul,
    srwaKernel_chosen_mem_union hFL hdisj hunsat]

/-- Real-valued reciprocal decomposition of `rvR` when `0 < (unsatClauses (Lrv ω) γ).card`
(`sec:AnalysisOfR`). -/
theorem rvR_toReal_eq_inv_add_div (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α γ : Fin n → Bool) (c : ℕ)
    {ω : Ω} (hdisj : Disjoint F (Lrv ω)) (hunsat : evalCNF (F ∪ Lrv ω) γ = false)
    (hL_pos : 0 < (unsatClauses (Lrv ω) γ).card)
    (hpos : srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
      (initEvent α ∩ walkAtEvent c γ) ≠ 0) :
    (rvR F hF Lrv hEnt α γ c ω).toReal =
      (1 + ((unsatClauses F γ).card : ℝ) / ((unsatClauses (Lrv ω) γ).card : ℝ))⁻¹ := by
  rw [rvR_eq F hF Lrv hEnt α γ c hdisj hunsat hpos, ENNReal.toReal_div,
    card_unsatClauses_union_of_disjoint hdisj γ, Nat.cast_add,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast]
  have hL : (0 : ℝ) < (unsatClauses (Lrv ω) γ).card := Nat.cast_pos.mpr hL_pos
  field_simp [hL.ne']; ring

end ExactPQRFormulas

section AsymptoticJohnsonSB

/-- Continuous bounded map `x ↦ (c + max x 0)⁻¹` coinciding with `(c + x)⁻¹` on `0 ≤ x`. -/
def johnsonInvAdd (c x : ℝ) : ℝ := (c + max x 0)⁻¹

/-- Definitional unfolding of `johnsonInvAdd`. -/
lemma johnsonInvAdd_def (c : ℝ) : johnsonInvAdd c = fun x ↦ (c + max x 0)⁻¹ := by
  ext x; rw [johnsonInvAdd]

/-- Pointwise evaluation of `johnsonInvAdd`. -/
@[simp]
lemma johnsonInvAdd_apply (c x : ℝ) : johnsonInvAdd c x = (c + max x 0)⁻¹ := by
  rw [johnsonInvAdd_def]

/-- Continuity of `johnsonInvAdd c` for `0 < c`. -/
lemma continuous_johnsonInvAdd {c : ℝ} (hc : 0 < c) : Continuous (johnsonInvAdd c) := by
  rw [johnsonInvAdd_def]
  exact (continuous_const.add (continuous_id.max continuous_const)).inv₀ fun x ↦
    ne_of_gt (add_pos_of_pos_of_nonneg hc (le_max_right x 0))

/-- On `0 ≤ x`, `johnsonInvAdd c x = (c + x)⁻¹`. -/
lemma johnsonInvAdd_of_nonneg (c : ℝ) {x : ℝ} (hx : 0 ≤ x) : johnsonInvAdd c x = (c + x)⁻¹ := by
  rw [johnsonInvAdd_apply, max_eq_left hx]

/-- Continuous bounded map `x ↦ (ℓ * (1 + max x 0))⁻¹` coinciding with `(ℓ * (1 + x))⁻¹`
on `0 ≤ x`. -/
def johnsonInvScaledAdd (ℓ : ℕ) (x : ℝ) : ℝ := ((ℓ : ℝ) * (1 + max x 0))⁻¹

/-- Definitional unfolding of `johnsonInvScaledAdd`. -/
lemma johnsonInvScaledAdd_def (ℓ : ℕ) :
    johnsonInvScaledAdd ℓ = fun x ↦ ((ℓ : ℝ) * (1 + max x 0))⁻¹ := by
  ext x; rw [johnsonInvScaledAdd]

/-- Pointwise evaluation of `johnsonInvScaledAdd`. -/
@[simp]
lemma johnsonInvScaledAdd_apply (ℓ : ℕ) (x : ℝ) :
    johnsonInvScaledAdd ℓ x = ((ℓ : ℝ) * (1 + max x 0))⁻¹ := by
  rw [johnsonInvScaledAdd_def]

/-- Continuity of `johnsonInvScaledAdd ℓ` for `0 < ℓ`. -/
lemma continuous_johnsonInvScaledAdd {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Continuous (johnsonInvScaledAdd ℓ) := by
  rw [johnsonInvScaledAdd_def]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  exact (continuous_const.mul (continuous_const.add (continuous_id.max continuous_const))).inv₀
    fun x ↦ ne_of_gt (mul_pos hℓpos (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right x 0)))

/-- On `0 ≤ x`, `johnsonInvScaledAdd ℓ x = (ℓ * (1 + x))⁻¹`. -/
lemma johnsonInvScaledAdd_of_nonneg (ℓ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    johnsonInvScaledAdd ℓ x = ((ℓ : ℝ) * (1 + x))⁻¹ := by
  rw [johnsonInvScaledAdd_apply, max_eq_left hx]

private lemma tendstoInDistribution_congr_limit' {ι Ω' Ω'' : Type*} {Ω : ι → Type*}
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {W : Ω'' → E} {l : Filter ι}
    (hXZ : TendstoInDistribution X l Z P P') (hW : AEMeasurable W P'')
    (hmap : P'.map Z = P''.map W) : TendstoInDistribution X l W P P'' :=
  ⟨hXZ.forall_aemeasurable, hW, (ProbabilityMeasure.toMeasure_injective hmap : (⟨P'.map Z,
    inferInstance⟩ : ProbabilityMeasure E) = ⟨P''.map W, inferInstance⟩) ▸ hXZ.tendsto⟩

private lemma tendsto_measureReal_binomial_nonpos' {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : Tendsto m atTop atTop)
    {Y : (n : ℕ) → Ω n → ℝ}
    (hY : ∀ n, HasLaw (Y n) ((binomial (m n) ⟨p, hp0.le, hp1.le⟩).map Nat.cast) (P n)) :
    Tendsto (fun n ↦ (P n).real {ω | Y n ω ≤ 0}) atTop (𝓝 0) := by
  have hcons := isConsistentEstimator_of_tendstoInDistribution
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
    (tendstoInDistribution_binomial_sampleMean_sub hp0 hp1 hm hY (HasLaw.id (μ := gaussianReal 0
      (NNReal.mk (p * (1 - p)) (mul_nonneg hp0.le (sub_nonneg.mpr hp1.le))))))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    ((isConsistentEstimator_iff _ _ _ _).mp hcons p hp0)
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n _
  refine measureReal_mono fun ω (hω : Y n ω ≤ 0) ↦ ?_
  have hle : Y n ω / (m n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hω (Nat.cast_nonneg _)
  have hsub : Y n ω / (m n : ℝ) - p ≤ 0 := sub_nonpos.mpr (hle.trans hp0.le)
  rw [Set.mem_ofPred_eq, abs_of_nonpos hsub, neg_sub]
  linarith

/-- Proposition (`prop:PIsAsympSB`): under `genMeasure (LL k) p`, when the clause pools have fixed
width `ℓ > 0` and both `|(unsatClausesWithVar (LL k) (β k) (x k))|` and
`|(unsatClausesWithoutVar (LL k) (β k) (x k))|` tend to `∞`, the log-standardized transform of
`rvP` converges in distribution to `johnsonSBMeasure 0 1 (ℓ : ℝ)⁻¹ 0`. -/
theorem prop_PIsAsympSB {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    {n : ℕ → ℕ} (F : (k : ℕ) → CNFFormula (n k)) (hF : ∀ k, SatisfiableCNF (F k))
    (LL : (k : ℕ) → CNFFormula (n k)) (hDisj : ∀ k, Disjoint (F k) (LL k))
    (hEnt : ∀ k, EntailsSet (F k) (LL k)) (α β : (k : ℕ) → Fin (n k) → Bool) (c : ℕ → ℕ)
    (x : (k : ℕ) → Fin (n k)) {ℓ : ℕ} (hℓ : 0 < ℓ) (hlen : ∀ k, ∀ K ∈ LL k, K.card = ℓ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hmIn : Tendsto (fun k ↦ (unsatClausesWithVar (LL k) (β k) (x k)).card) atTop atTop)
    (hmOut : Tendsto (fun k ↦ (unsatClausesWithoutVar (LL k) (β k) (x k)).card) atTop atTop)
    (hcond : ∀ᶠ k in atTop, ∀ ω : ↥(LL k) → ℕ,
      0 < (unsatClausesWithVar (genClauseSet (LL k) ω) (β k) (x k)).card →
      0 < (unsatClausesWithoutVar (genClauseSet (LL k) ω) (β k) (x k)).card →
      srwaUniformPathLaw (F k ∪ genClauseSet (LL k) ω)
        (satisfiableCNF_union_of_entailsSet (hF k)
          (entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω)))
        (initEvent (α k) ∩ firstSelEvent (genClauseSet (LL k) ω) (c k) ∩
          walkAtEvent (c k) (β k)) ≠ 0)
    (hW : HasLaw W (johnsonSBMeasure 0 1 (ℓ : ℝ)⁻¹ 0) P') :
    let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
    let mIn : ℕ → ℕ := fun k ↦ (unsatClausesWithVar (LL k) (β k) (x k)).card
    let mOut : ℕ → ℕ := fun k ↦ (unsatClausesWithoutVar (LL k) (β k) (x k)).card
    TendstoInDistribution (fun k (ω : ↥(LL k) → ℕ) ↦
      ((ℓ : ℝ) * (1 + Real.exp ((Real.log (((ℓ : ℝ) *
        (rvP (F k) (hF k) (genClauseSet (LL k))
          (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
          (α k) (β k) (c k) (x k) ω).toReal)⁻¹ - 1) -
          Real.log (((mOut k : ℝ) * p) / ((mIn k : ℝ) * p))) /
        Real.sqrt ((1 - p) / ((mOut k : ℝ) * p) + (1 - p) / ((mIn k : ℝ) * p)))))⁻¹)
      atTop W (fun k ↦ genMeasure (LL k) pI) P' := by
  intro pI mIn mOut
  let Y : (k : ℕ) → (↥(LL k) → ℕ) → ℝ := fun k ω ↦
    ((unsatClausesWithoutVar (genClauseSet (LL k) ω) (β k) (x k)).card : ℝ)
  let Z : (k : ℕ) → (↥(LL k) → ℕ) → ℝ := fun k ω ↦
    ((unsatClausesWithVar (genClauseSet (LL k) ω) (β k) (x k)).card : ℝ)
  have hY : ∀ k, HasLaw (Y k) ((binomial (mOut k) pI).map Nat.cast) (genMeasure (LL k) pI) :=
    fun k ↦ hasLaw_card_unsatClausesWithoutVar_genClauseSet (LL k) (β k) (x k) pI
  have hZ : ∀ k, HasLaw (Z k) ((binomial (mIn k) pI).map Nat.cast) (genMeasure (LL k) pI) :=
    fun k ↦ hasLaw_card_unsatClausesWithVar_genClauseSet (LL k) (β k) (x k) pI
  have hYZ : ∀ k, IndepFun (Y k) (Z k) (genMeasure (LL k) pI) := fun k ↦
    (indepFun_card_unsatClausesWithVar_withoutVar (LL k) (β k) (x k) pI).symm
  have hexp := tendstoInDistribution_exp_log_ratio_indep_binomial hp0 hp1 hp0 hp1 hmOut hmIn
    hY hZ hYZ (HasLaw.id (μ := TauCeti.Probability.logNormalMeasure 0 1))
  have hcomp := hexp.continuous_comp (continuous_johnsonInvScaledAdd hℓ)
  have hlim_law : HasLaw (johnsonInvScaledAdd ℓ) (johnsonSBMeasure 0 1 (ℓ : ℝ)⁻¹ 0)
      (TauCeti.Probability.logNormalMeasure 0 1) := by
    have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
    have hid : HasLaw id (TauCeti.Probability.logNormalMeasure 0
        (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) (TauCeti.Probability.logNormalMeasure 0 1) := by
      rw [hv]; exact HasLaw.id
    have hinv1 := hasLaw_one_div_add_logNormal (μ := 0) (c := 1) (σ := 1)
      hid zero_lt_one zero_lt_one
    have hmul := hinv1.const_mul_johnsonSBMeasure (inv_pos.mpr (Nat.cast_pos.mpr hℓ))
    simp only [sub_zero, Real.log_one, zero_div, inv_one, mul_one, mul_zero] at hmul
    refine hmul.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_logNormalMeasure 0 1] with y hy
    rw [johnsonInvScaledAdd_of_nonneg _ hy.le, mul_inv, one_div]; rfl
  have hcomp' := tendstoInDistribution_congr_limit' hcomp hW.aemeasurable
    (hlim_law.map_eq.trans hW.map_eq.symm)
  have h_aem (k : ℕ) : AEMeasurable (fun ω : ↥(LL k) → ℕ ↦ ((ℓ : ℝ) * (1 + Real.exp
      ((Real.log (((ℓ : ℝ) * (rvP (F k) (hF k) (genClauseSet (LL k))
        (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
        (α k) (β k) (c k) (x k) ω).toReal)⁻¹ - 1) -
        Real.log (((mOut k : ℝ) * p) / ((mIn k : ℝ) * p))) /
      Real.sqrt ((1 - p) / ((mOut k : ℝ) * p) + (1 - p) / ((mIn k : ℝ) * p)))))⁻¹)
      (genMeasure (LL k) pI) := (measurable_of_countable _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hcomp' h_aem fun ε hε ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [add_zero] using (tendsto_measureReal_binomial_nonpos' hp0 hp1 hmOut hY).add
      (tendsto_measureReal_binomial_nonpos' hp0 hp1 hmIn hZ))
  filter_upwards [hcond] with k hkcond
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_cases hYZ_pos : 0 < Y k ω ∧ 0 < Z k ω
  · have hInPos : 0 < (unsatClausesWithVar (genClauseSet (LL k) ω) (β k) (x k)).card :=
      Nat.cast_pos.mp hYZ_pos.2
    have hOutPos : 0 < (unsatClausesWithoutVar (genClauseSet (LL k) ω) (β k) (x k)).card :=
      Nat.cast_pos.mp hYZ_pos.1
    have hP_eq := rvP_toReal_eq_inv_mul_inv_add_div (F k) (hF k) (genClauseSet (LL k))
      (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
      (α k) (β k) (c k) (x k) hℓ (disjoint_genClauseSet_of_disjoint (hDisj k) ω)
      (fun K hK ↦ hlen k K (genClauseSet_subset (LL k) ω hK)) hInPos
      (hkcond ω hInPos hOutPos)
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have hdenPos : 0 < 1 + Y k ω / Z k ω := add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg hYZ_pos.1.le hYZ_pos.2.le)
    have harg : ((ℓ : ℝ) * (rvP (F k) (hF k) (genClauseSet (LL k))
        (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
        (α k) (β k) (c k) (x k) ω).toReal)⁻¹ - 1 = Y k ω / Z k ω := by
      rw [hP_eq, show (ℓ : ℝ) * ((ℓ : ℝ) * (1 + Y k ω / Z k ω))⁻¹ = (1 + Y k ω / Z k ω)⁻¹ by
        field_simp [hℓR.ne', hdenPos.ne'], inv_inv, add_sub_cancel_left]
    have heq : ((ℓ : ℝ) * (1 + Real.exp ((Real.log (((ℓ : ℝ) *
        (rvP (F k) (hF k) (genClauseSet (LL k))
          (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
          (α k) (β k) (c k) (x k) ω).toReal)⁻¹ - 1) -
          Real.log (((mOut k : ℝ) * p) / ((mIn k : ℝ) * p))) /
        Real.sqrt ((1 - p) / ((mOut k : ℝ) * p) + (1 - p) / ((mIn k : ℝ) * p)))))⁻¹ =
        johnsonInvScaledAdd ℓ (Real.exp ((Real.log (Y k ω / Z k ω) -
          Real.log (((mOut k : ℝ) * p) / ((mIn k : ℝ) * p))) /
          Real.sqrt ((1 - p) / ((mOut k : ℝ) * p) + (1 - p) / ((mIn k : ℝ) * p)))) := by
      rw [harg, johnsonInvScaledAdd_of_nonneg ℓ (Real.exp_nonneg _)]
    simp only [Set.mem_ofPred_eq, Function.comp_def] at hω
    rw [heq, dist_self] at hω
    exact False.elim (not_le_of_gt hε hω)
  · rw [not_and_or, not_lt, not_lt] at hYZ_pos
    simpa only [Set.mem_union, Set.mem_ofPred_eq] using hYZ_pos

/-- Proposition (`prop:QisAsyJSBdist`): under `genMeasure (LL k) p`, when
`evalCNF (F k) (γ k) = false` and `|(unsatClauses (LL k) (γ k))| → ∞`, the log-standardized
transform of `rvQ` converges in distribution to `johnsonSBMeasure 0 1 1 0`. -/
theorem prop_QisAsyJSBdist {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    {n : ℕ → ℕ} (F : (k : ℕ) → CNFFormula (n k)) (hF : ∀ k, SatisfiableCNF (F k))
    (LL : (k : ℕ) → CNFFormula (n k)) (hDisj : ∀ k, Disjoint (F k) (LL k))
    (hEnt : ∀ k, EntailsSet (F k) (LL k)) (α γ : (k : ℕ) → Fin (n k) → Bool) (kStep : ℕ → ℕ)
    (hkStep : ∀ k, 1 ≤ kStep k) (hF_unsat : ∀ k, evalCNF (F k) (γ k) = false)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm : Tendsto (fun k ↦ (unsatClauses (LL k) (γ k)).card) atTop atTop)
    (hcond : ∀ᶠ k in atTop, ∀ ω : ↥(LL k) → ℕ,
      0 < (unsatClauses (genClauseSet (LL k) ω) (γ k)).card →
      srwaUniformPathLaw (F k ∪ genClauseSet (LL k) ω)
        (satisfiableCNF_union_of_entailsSet (hF k)
          (entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω)))
        (initEvent (α k) ∩ walkAtEvent (kStep k - 1) (γ k) ∩
          ⋂ j ∈ Finset.Icc 1 (kStep k - 1), {p | selInd (genClauseSet (LL k) ω) j p = 0}) ≠ 0)
    (hW : HasLaw W (johnsonSBMeasure 0 1 1 0) P') :
    let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
    let m : ℕ → ℕ := fun k ↦ (unsatClauses (LL k) (γ k)).card
    let a : ℕ → ℕ := fun k ↦ (unsatClauses (F k) (γ k)).card
    TendstoInDistribution (fun k (ω : ↥(LL k) → ℕ) ↦
      (1 + Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
        (Real.log ((rvQ (F k) (hF k) (genClauseSet (LL k))
          (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
          (α k) (γ k) (kStep k) ω).toReal⁻¹ - 1) -
          Real.log (((m k : ℝ) * p) / (a k : ℝ)))))⁻¹)
      atTop W (fun k ↦ genMeasure (LL k) pI) P' := by
  intro pI m a
  let Y : (k : ℕ) → (↥(LL k) → ℕ) → ℝ := fun k ω ↦
    ((unsatClauses (genClauseSet (LL k) ω) (γ k)).card : ℝ)
  have hY : ∀ k, HasLaw (Y k) ((binomial (m k) pI).map Nat.cast) (genMeasure (LL k) pI) :=
    fun k ↦ hasLaw_card_unsatClauses_genClauseSet (LL k) (γ k) pI
  have hexp := tendstoInDistribution_exp_log_binomial_std hp0 hp1 hm hY
    (HasLaw.id (μ := TauCeti.Probability.logNormalMeasure 0 1))
  have hcomp := hexp.continuous_comp (continuous_johnsonInvAdd zero_lt_one)
  have hlim_law : HasLaw (johnsonInvAdd 1) (johnsonSBMeasure 0 1 1 0)
      (TauCeti.Probability.logNormalMeasure 0 1) := by
    have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
    have hid : HasLaw id (TauCeti.Probability.logNormalMeasure 0
        (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) (TauCeti.Probability.logNormalMeasure 0 1) := by
      rw [hv]; exact HasLaw.id
    have hinv1 := hasLaw_one_div_add_logNormal (μ := 0) (c := 1) (σ := 1)
      hid zero_lt_one zero_lt_one
    simp only [sub_zero, Real.log_one, zero_div, inv_one] at hinv1
    refine hinv1.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_logNormalMeasure 0 1] with y hy
    rw [johnsonInvAdd_of_nonneg 1 hy.le, one_div]; rfl
  have hcomp' := tendstoInDistribution_congr_limit' hcomp hW.aemeasurable
    (hlim_law.map_eq.trans hW.map_eq.symm)
  have h_aem (k : ℕ) : AEMeasurable (fun ω : ↥(LL k) → ℕ ↦
      (1 + Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
        (Real.log ((rvQ (F k) (hF k) (genClauseSet (LL k))
          (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
          (α k) (γ k) (kStep k) ω).toReal⁻¹ - 1) -
          Real.log (((m k : ℝ) * p) / (a k : ℝ)))))⁻¹)
      (genMeasure (LL k) pI) := (measurable_of_countable _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hcomp' h_aem fun ε hε ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_binomial_nonpos' hp0 hp1 hm hY)
  filter_upwards [hcond, hm.eventually (eventually_ge_atTop 1)] with k hkcond hmk
  refine measureReal_mono fun ω hω ↦ by_contra fun hle ↦ ?_
  have hYpos : 0 < Y k ω := not_le.mp hle
  have hLPos : 0 < (unsatClauses (genClauseSet (LL k) ω) (γ k)).card := Nat.cast_pos.mp hYpos
  have ha_pos : (0 : ℝ) < (a k : ℝ) := Nat.cast_pos.mpr
    ((evalCNF_eq_false_iff_unsatClauses_nonempty (F k) (γ k)).mp (hF_unsat k)).card_pos
  have hm_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hmk
  have hQ_eq := rvQ_toReal_eq_inv_add_div (F k) (hF k) (genClauseSet (LL k))
    (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
    (α k) (γ k) (hkStep k) (disjoint_genClauseSet_of_disjoint (hDisj k) ω) (hF_unsat k)
    (hkcond ω hLPos)
  have harg : (rvQ (F k) (hF k) (genClauseSet (LL k))
      (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
      (α k) (γ k) (kStep k) ω).toReal⁻¹ - 1 = Y k ω / (a k : ℝ) := by
    rw [hQ_eq, inv_inv, add_sub_cancel_left]
  have hlog : Real.log ((rvQ (F k) (hF k) (genClauseSet (LL k))
      (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
      (α k) (γ k) (kStep k) ω).toReal⁻¹ - 1) - Real.log (((m k : ℝ) * p) / (a k : ℝ)) =
      Real.log (Y k ω) - Real.log ((m k : ℝ) * p) := by
    rw [harg, Real.log_div hYpos.ne' ha_pos.ne',
      Real.log_div (mul_pos hm_pos hp0).ne' ha_pos.ne']; ring
  have heq : (1 + Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
      (Real.log ((rvQ (F k) (hF k) (genClauseSet (LL k))
        (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
        (α k) (γ k) (kStep k) ω).toReal⁻¹ - 1) -
        Real.log (((m k : ℝ) * p) / (a k : ℝ)))))⁻¹ =
      johnsonInvAdd 1 (Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
        (Real.log (Y k ω) - Real.log ((m k : ℝ) * p)))) := by
    rw [hlog, johnsonInvAdd_of_nonneg 1 (Real.exp_nonneg _)]
  simp only [Set.mem_ofPred_eq, Function.comp_def] at hω
  rw [heq, dist_self] at hω
  exact not_le_of_gt hε hω

/-- Proposition (`sec:AnalysisOfR`): under `genMeasure (LL k) p`, when
`evalCNF (F k) (γ k) = false` and `|(unsatClauses (LL k) (γ k))| → ∞`, the log-standardized
transform of `rvR` converges in distribution to `johnsonSBMeasure 0 1 1 0`. -/
theorem prop_RisAsyJSBdist {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    {n : ℕ → ℕ} (F : (k : ℕ) → CNFFormula (n k)) (hF : ∀ k, SatisfiableCNF (F k))
    (LL : (k : ℕ) → CNFFormula (n k)) (hDisj : ∀ k, Disjoint (F k) (LL k))
    (hEnt : ∀ k, EntailsSet (F k) (LL k)) (α γ : (k : ℕ) → Fin (n k) → Bool) (c : ℕ → ℕ)
    (hF_unsat : ∀ k, evalCNF (F k) (γ k) = false)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm : Tendsto (fun k ↦ (unsatClauses (LL k) (γ k)).card) atTop atTop)
    (hcond : ∀ᶠ k in atTop, ∀ ω : ↥(LL k) → ℕ,
      0 < (unsatClauses (genClauseSet (LL k) ω) (γ k)).card →
      srwaUniformPathLaw (F k ∪ genClauseSet (LL k) ω)
        (satisfiableCNF_union_of_entailsSet (hF k)
          (entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω)))
        (initEvent (α k) ∩ walkAtEvent (c k) (γ k)) ≠ 0)
    (hW : HasLaw W (johnsonSBMeasure 0 1 1 0) P') :
    let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
    let m : ℕ → ℕ := fun k ↦ (unsatClauses (LL k) (γ k)).card
    let a : ℕ → ℕ := fun k ↦ (unsatClauses (F k) (γ k)).card
    TendstoInDistribution (fun k (ω : ↥(LL k) → ℕ) ↦
      (1 + Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
        (Real.log ((rvR (F k) (hF k) (genClauseSet (LL k))
          (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
          (α k) (γ k) (c k) ω).toReal⁻¹ - 1) -
          Real.log ((a k : ℝ) / ((m k : ℝ) * p)))))⁻¹)
      atTop W (fun k ↦ genMeasure (LL k) pI) P' := by
  intro pI m a
  let Y : (k : ℕ) → (↥(LL k) → ℕ) → ℝ := fun k ω ↦
    ((unsatClauses (genClauseSet (LL k) ω) (γ k)).card : ℝ)
  have hY : ∀ k, HasLaw (Y k) ((binomial (m k) pI).map Nat.cast) (genMeasure (LL k) pI) :=
    fun k ↦ hasLaw_card_unsatClauses_genClauseSet (LL k) (γ k) pI
  have hlog := tendstoInDistribution_log_binomial_std hp0 hp1 hm hY
    (HasLaw.id (μ := gaussianReal 0 1))
  let g : ℝ → ℝ := fun z ↦ johnsonInvAdd 1 (Real.exp (-z))
  have hg_cont : Continuous g := (continuous_johnsonInvAdd zero_lt_one).comp
    (Real.continuous_exp.comp continuous_neg)
  have hcomp := hlog.continuous_comp hg_cont
  have hlim_law : HasLaw g (johnsonSBMeasure 0 1 1 0) (gaussianReal 0 1) := by
    have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
    have hexp_law : HasLaw Real.exp (TauCeti.Probability.logNormalMeasure 0 1)
        (gaussianReal 0 1) :=
      ⟨Real.continuous_exp.measurable.aemeasurable,
        (TauCeti.Probability.logNormalMeasure_map_exp 0 1).symm⟩
    have hinv_exp : HasLaw (fun ω ↦ 1 / Real.exp ω) (TauCeti.Probability.logNormalMeasure 0
        (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) (gaussianReal 0 1) := by
      rw [hv]; simpa only [neg_zero] using hasLaw_one_div_logNormal hexp_law
    have hinv_law := hasLaw_one_div_add_logNormal (μ := 0) (c := 1) (σ := 1)
      hinv_exp zero_lt_one zero_lt_one
    simp only [sub_zero, Real.log_one, zero_div, inv_one] at hinv_law
    refine hinv_law.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [g]
    rw [johnsonInvAdd_of_nonneg 1 (Real.exp_nonneg _), Real.exp_neg]; simp only [one_div]
  have hcomp' := tendstoInDistribution_congr_limit' hcomp hW.aemeasurable
    (hlim_law.map_eq.trans hW.map_eq.symm)
  have h_aem (k : ℕ) : AEMeasurable (fun ω : ↥(LL k) → ℕ ↦
      (1 + Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
        (Real.log ((rvR (F k) (hF k) (genClauseSet (LL k))
          (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
          (α k) (γ k) (c k) ω).toReal⁻¹ - 1) -
          Real.log ((a k : ℝ) / ((m k : ℝ) * p)))))⁻¹)
      (genMeasure (LL k) pI) := (measurable_of_countable _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hcomp' h_aem fun ε hε ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_binomial_nonpos' hp0 hp1 hm hY)
  filter_upwards [hcond, hm.eventually (eventually_ge_atTop 1)] with k hkcond hmk
  refine measureReal_mono fun ω hω ↦ by_contra fun hle ↦ ?_
  have hYpos : 0 < Y k ω := not_le.mp hle
  have hLPos : 0 < (unsatClauses (genClauseSet (LL k) ω) (γ k)).card := Nat.cast_pos.mp hYpos
  have ha_pos : (0 : ℝ) < (a k : ℝ) := Nat.cast_pos.mpr
    ((evalCNF_eq_false_iff_unsatClauses_nonempty (F k) (γ k)).mp (hF_unsat k)).card_pos
  have hm_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hmk
  have hunsat : evalCNF (F k ∪ genClauseSet (LL k) ω) (γ k) = false := by
    rw [evalCNF_union, hF_unsat k, Bool.false_and]
  have hR_eq := rvR_toReal_eq_inv_add_div (F k) (hF k) (genClauseSet (LL k))
    (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
    (α k) (γ k) (c k) (disjoint_genClauseSet_of_disjoint (hDisj k) ω) hunsat hLPos
    (hkcond ω hLPos)
  have harg : (rvR (F k) (hF k) (genClauseSet (LL k))
      (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
      (α k) (γ k) (c k) ω).toReal⁻¹ - 1 = (a k : ℝ) / Y k ω := by
    rw [hR_eq, inv_inv, add_sub_cancel_left]
  have hlog : Real.log ((rvR (F k) (hF k) (genClauseSet (LL k))
      (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
      (α k) (γ k) (c k) ω).toReal⁻¹ - 1) - Real.log ((a k : ℝ) / ((m k : ℝ) * p)) =
      -(Real.log (Y k ω) - Real.log ((m k : ℝ) * p)) := by
    rw [harg, Real.log_div ha_pos.ne' hYpos.ne',
      Real.log_div ha_pos.ne' (mul_pos hm_pos hp0).ne']; ring
  have heq : (1 + Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
      (Real.log ((rvR (F k) (hF k) (genClauseSet (LL k))
        (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
        (α k) (γ k) (c k) ω).toReal⁻¹ - 1) -
        Real.log ((a k : ℝ) / ((m k : ℝ) * p)))))⁻¹ =
      g (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
        (Real.log (Y k ω) - Real.log ((m k : ℝ) * p))) := by
    dsimp only [g]; rw [hlog, mul_neg, johnsonInvAdd_of_nonneg 1 (Real.exp_nonneg _)]
  simp only [Set.mem_ofPred_eq, Function.comp_def] at hω
  rw [heq, dist_self] at hω
  exact not_le_of_gt hε hω

private def nonvacInClause (k : ℕ) (j : Fin (k + 1)) : Clause (2 * k + 4) :=
  {Literal.mk ⟨0, by omega⟩ true, Literal.mk ⟨j.1 + 2, by omega⟩ true}

private def nonvacOutClause (k : ℕ) (j : Fin (k + 1)) : Clause (2 * k + 4) :=
  {Literal.mk ⟨1, by omega⟩ true, Literal.mk ⟨j.1 + 2, by omega⟩ true}

private def nonvacF (k : ℕ) : CNFFormula (2 * k + 4) :=
  {{Literal.mk ⟨0, by omega⟩ true}, {Literal.mk ⟨1, by omega⟩ true}}

private def nonvacLL (k : ℕ) : CNFFormula (2 * k + 4) :=
  Finset.univ.image (nonvacInClause k) ∪ Finset.univ.image (nonvacOutClause k)

private lemma nonvacInClause_inj (k : ℕ) : Function.Injective (nonvacInClause k) := by
  intro j₁ j₂ h
  have hmem : Literal.mk ⟨j₁.1 + 2, by omega⟩ true ∈ nonvacInClause k j₂ := by
    rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [nonvacInClause, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with heq | heq <;>
    have hvar := congrArg Fin.val (congrArg Literal.var heq)
  · simp at hvar
  · exact Fin.ext (by simpa using hvar)

private lemma nonvacOutClause_inj (k : ℕ) : Function.Injective (nonvacOutClause k) := by
  intro j₁ j₂ h
  have hmem : Literal.mk ⟨j₁.1 + 2, by omega⟩ true ∈ nonvacOutClause k j₂ := by
    rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [nonvacOutClause, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with heq | heq <;>
    have hvar := congrArg Fin.val (congrArg Literal.var heq)
  · simp at hvar
  · exact Fin.ext (by simpa using hvar)

/-- Joint non-vacuity of `prop_PIsAsympSB`, `prop_QisAsyJSBdist`, and `prop_RisAsyJSBdist` on an
explicit sequence of CNF formulas `F k`, width-`2` entailed pools `LL k`, and `p = 1/2`. -/
theorem randomVariables_nonvacuity :
    ∃ (n : ℕ → ℕ) (F : (k : ℕ) → CNFFormula (n k)) (hF : ∀ k, SatisfiableCNF (F k))
      (LL : (k : ℕ) → CNFFormula (n k)) (hDisj : ∀ k, Disjoint (F k) (LL k))
      (hEnt : ∀ k, EntailsSet (F k) (LL k)) (β : (k : ℕ) → Fin (n k) → Bool)
      (x : (k : ℕ) → Fin (n k)),
      (∀ k, ∀ K ∈ LL k, K.card = 2) ∧
      (∀ k, evalCNF (F k) (β k) = false) ∧
      Tendsto (fun k ↦ (unsatClausesWithVar (LL k) (β k) (x k)).card) atTop atTop ∧
      Tendsto (fun k ↦ (unsatClausesWithoutVar (LL k) (β k) (x k)).card) atTop atTop ∧
      Tendsto (fun k ↦ (unsatClauses (LL k) (β k)).card) atTop atTop ∧
      (let p : ℝ := 1 / 2
      let pI : unitInterval := ⟨p, by norm_num, by norm_num⟩
      let mIn : ℕ → ℕ := fun k ↦ (unsatClausesWithVar (LL k) (β k) (x k)).card
      let mOut : ℕ → ℕ := fun k ↦ (unsatClausesWithoutVar (LL k) (β k) (x k)).card
      let m : ℕ → ℕ := fun k ↦ (unsatClauses (LL k) (β k)).card
      let a : ℕ → ℕ := fun k ↦ (unsatClauses (F k) (β k)).card
      ∃ (P₂ P₁ : ProbabilityMeasure ℝ),
        (P₂ : Measure ℝ) = johnsonSBMeasure 0 1 (2 : ℝ)⁻¹ 0 ∧
        (P₁ : Measure ℝ) = johnsonSBMeasure 0 1 1 0 ∧
        TendstoInDistribution (fun k (ω : ↥(LL k) → ℕ) ↦
          ((2 : ℝ) * (1 + Real.exp ((Real.log (((2 : ℝ) *
            (rvP (F k) (hF k) (genClauseSet (LL k))
              (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
              (β k) (β k) 0 (x k) ω).toReal)⁻¹ - 1) -
              Real.log (((mOut k : ℝ) * p) / ((mIn k : ℝ) * p))) /
            Real.sqrt ((1 - p) / ((mOut k : ℝ) * p) + (1 - p) / ((mIn k : ℝ) * p)))))⁻¹)
          atTop (id : ℝ → ℝ) (fun k ↦ genMeasure (LL k) pI) (P₂ : Measure ℝ) ∧
        TendstoInDistribution (fun k (ω : ↥(LL k) → ℕ) ↦
          (1 + Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
            (Real.log ((rvQ (F k) (hF k) (genClauseSet (LL k))
              (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
              (β k) (β k) 1 ω).toReal⁻¹ - 1) -
              Real.log (((m k : ℝ) * p) / (a k : ℝ)))))⁻¹)
          atTop (id : ℝ → ℝ) (fun k ↦ genMeasure (LL k) pI) (P₁ : Measure ℝ) ∧
        TendstoInDistribution (fun k (ω : ↥(LL k) → ℕ) ↦
          (1 + Real.exp (Real.sqrt ((m k : ℝ) * p / (1 - p)) *
            (Real.log ((rvR (F k) (hF k) (genClauseSet (LL k))
              (fun ω' ↦ entailsSet_subset (hEnt k) (genClauseSet_subset (LL k) ω'))
              (β k) (β k) 0 ω).toReal⁻¹ - 1) -
              Real.log ((a k : ℝ) / ((m k : ℝ) * p)))))⁻¹)
          atTop (id : ℝ → ℝ) (fun k ↦ genMeasure (LL k) pI) (P₁ : Measure ℝ)) := by
  let n : ℕ → ℕ := fun k ↦ 2 * k + 4
  let hF : ∀ k, SatisfiableCNF (nonvacF k) := fun k ↦ (satisfiableCNF_iff _).mpr ⟨fun _ ↦ true, by
    rw [evalCNF_eq_true_iff]; intro C hC
    rw [nonvacF, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      exact evalClause_eq_true_iff.mpr ⟨_, Finset.mem_singleton_self _, rfl⟩⟩
  let β : (k : ℕ) → Fin (n k) → Bool := fun _ _ ↦ false
  let x : (k : ℕ) → Fin (n k) := fun k ↦ ⟨0, by dsimp [n]; omega⟩
  have hlen : ∀ k, ∀ K ∈ nonvacLL k, K.card = 2 := by
    intro k K hK
    rw [nonvacLL, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hK
    rcases hK with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact Finset.card_pair fun heq ↦ by
        have h := congrArg Fin.val (congrArg Literal.var heq); simp at h
    · exact Finset.card_pair fun heq ↦ by
        have h := congrArg Fin.val (congrArg Literal.var heq); simp at h
  have hDisj : ∀ k, Disjoint (nonvacF k) (nonvacLL k) := fun k ↦
    Finset.disjoint_left.mpr fun K hKF hKL ↦ by
      have h1 : K.card = 1 := by
        rw [nonvacF, Finset.mem_insert, Finset.mem_singleton] at hKF
        rcases hKF with rfl | rfl <;> exact Finset.card_singleton _
      have h2 := hlen k K hKL
      omega
  have hEnt : ∀ k, EntailsSet (nonvacF k) (nonvacLL k) := fun k ↦
    (entailsSet_iff _ _).mpr fun K hK ↦ (entailsClause_iff _ _).mpr fun α hα ↦ by
      rw [evalCNF_eq_true_iff] at hα
      rw [nonvacLL, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hK
      rcases hK with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · have h0 := hα _ (Finset.mem_insert_self _ (s := {{Literal.mk ⟨1, by omega⟩ true}}))
        rw [evalClause_eq_true_iff] at h0 ⊢
        rcases h0 with ⟨l, hl, hlv⟩
        rw [Finset.mem_singleton] at hl; subst hl
        exact ⟨_, Finset.mem_insert_self _ _, hlv⟩
      · have h1 := hα _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [evalClause_eq_true_iff] at h1 ⊢
        rcases h1 with ⟨l, hl, hlv⟩
        rw [Finset.mem_singleton] at hl; subst hl
        exact ⟨_, Finset.mem_insert_self _ _, hlv⟩
  have hF_unsat : ∀ k, evalCNF (nonvacF k) (β k) = false := fun k ↦
    evalCNF_eq_false_iff.mpr ⟨{Literal.mk ⟨0, by omega⟩ true},
      Finset.mem_insert_self _ _, evalClause_eq_false_iff.mpr fun l hl ↦ by
        rw [Finset.mem_singleton] at hl; subst hl; simp [β, Literal.eval_def]⟩
  have hK_unsat : ∀ k, ∀ K ∈ nonvacLL k, evalClause K (β k) = false := by
    intro k K hK
    rw [nonvacLL, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hK
    rcases hK with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact evalClause_eq_false_iff.mpr fun l hl ↦ by
        rw [nonvacInClause, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp [β, Literal.eval_def]
    · exact evalClause_eq_false_iff.mpr fun l hl ↦ by
        rw [nonvacOutClause, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp [β, Literal.eval_def]
  have hInSet : ∀ k, unsatClausesWithVar (nonvacLL k) (β k) (x k) =
      Finset.univ.image (nonvacInClause k) := by
    intro k; ext K
    rw [mem_unsatClausesWithVar_iff, Finset.mem_image]
    constructor
    · rintro ⟨hK, _, hxK⟩
      rw [nonvacLL, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hK
      rcases hK with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · exact ⟨j, Finset.mem_univ _, rfl⟩
      · rw [mem_clauseVars_iff] at hxK
        rcases hxK with ⟨l, hl, hlx⟩
        rw [nonvacOutClause, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;>
          have hv := congrArg Fin.val hlx <;> simp [x] at hv
    · rintro ⟨j, _, rfl⟩
      have hmem : nonvacInClause k j ∈ nonvacLL k :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      exact ⟨hmem, hK_unsat k _ hmem, mem_clauseVars_iff.mpr
        ⟨Literal.mk ⟨0, by omega⟩ true, Finset.mem_insert_self _ _, rfl⟩⟩
  have hOutSet : ∀ k, unsatClausesWithoutVar (nonvacLL k) (β k) (x k) =
      Finset.univ.image (nonvacOutClause k) := by
    intro k; ext K
    rw [mem_unsatClausesWithoutVar_iff, Finset.mem_image]
    constructor
    · rintro ⟨hK, _, hxK⟩
      rw [nonvacLL, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hK
      rcases hK with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · exfalso; exact hxK (mem_clauseVars_iff.mpr
          ⟨Literal.mk ⟨0, by omega⟩ true, Finset.mem_insert_self _ _, rfl⟩)
      · exact ⟨j, Finset.mem_univ _, rfl⟩
    · rintro ⟨j, _, rfl⟩
      have hmem : nonvacOutClause k j ∈ nonvacLL k :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      refine ⟨hmem, hK_unsat k _ hmem, fun hx ↦ ?_⟩
      rw [mem_clauseVars_iff] at hx
      rcases hx with ⟨l, hl, hlx⟩
      rw [nonvacOutClause, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> have hv := congrArg Fin.val hlx <;> simp [x] at hv
  have hmInCard : ∀ k, (unsatClausesWithVar (nonvacLL k) (β k) (x k)).card = k + 1 := fun k ↦ by
    rw [hInSet k, Finset.card_image_of_injective _ (nonvacInClause_inj k), Finset.card_univ,
      Fintype.card_fin]
  have hmOutCard : ∀ k, (unsatClausesWithoutVar (nonvacLL k) (β k) (x k)).card = k + 1 :=
    fun k ↦ by
      rw [hOutSet k, Finset.card_image_of_injective _ (nonvacOutClause_inj k), Finset.card_univ,
        Fintype.card_fin]
  have hmCard : ∀ k, (unsatClauses (nonvacLL k) (β k)).card = 2 * (k + 1) := fun k ↦ by
    rw [card_unsatClauses_eq_add (nonvacLL k) (β k) (x k), hmInCard k, hmOutCard k]; ring
  have hmIn :
      Tendsto (fun k ↦ (unsatClausesWithVar (nonvacLL k) (β k) (x k)).card) atTop atTop := by
    simp_rw [hmInCard]; exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hmOut :
      Tendsto (fun k ↦ (unsatClausesWithoutVar (nonvacLL k) (β k) (x k)).card) atTop atTop := by
    simp_rw [hmOutCard]; exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hm : Tendsto (fun k ↦ (unsatClauses (nonvacLL k) (β k)).card) atTop atTop := by
    simp_rw [hmCard]; exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hcondP : ∀ k (ω : ↥(nonvacLL k) → ℕ),
      0 < (unsatClausesWithVar (genClauseSet (nonvacLL k) ω) (β k) (x k)).card →
      srwaUniformPathLaw (nonvacF k ∪ genClauseSet (nonvacLL k) ω)
        (satisfiableCNF_union_of_entailsSet (hF k)
          (entailsSet_subset (hEnt k) (genClauseSet_subset (nonvacLL k) ω)))
        (initEvent (β k) ∩ firstSelEvent (genClauseSet (nonvacLL k) ω) 0 ∩
          walkAtEvent 0 (β k)) ≠ 0 := by
    intro k ω hInPos
    set L := genClauseSet (nonvacLL k) ω
    let hFL := satisfiableCNF_union_of_entailsSet (hF k)
      (entailsSet_subset (hEnt k) (genClauseSet_subset (nonvacLL k) ω))
    rw [inter_assoc, ← cond_mul_eq_inter (measurableSet_initEvent (β k))
        (firstSelEvent L 0 ∩ walkAtEvent 0 (β k)),
      srwaUniformPathLaw_cond_initEvent, srwaUniformPathLaw_initEvent]
    let A : Set (Fin 1 → SRWAState (n k)) := {w | (w (Fin.last 0)).assign = β k}
    let S₁ : Set (SRWAState (n k)) := {s' | ∃ K ∈ L, s'.chosen = some K}
    have hB_eq : firstSelEvent L 0 ∩ walkAtEvent 0 (β k) =
        (TauCeti.Probability.prefixProj (SRWAState (n k)) 1 ⁻¹' A) ∩ {p | p 1 ∈ S₁} := by
      ext p
      simp only [Set.mem_inter_iff, mem_firstSelEvent_iff, mem_walkAtEvent_iff, Set.mem_preimage,
        TauCeti.Probability.prefixProj_apply, A, Fin.val_last, selInd_apply,
        Set.mem_ofPred_eq, S₁]
      refine ⟨fun ⟨⟨hsel, _⟩, hβ⟩ ↦
        ⟨hβ, show ∃ K ∈ L, (p 1).chosen = some K by by_contra h; simp [h] at hsel⟩,
        fun ⟨hβ, hsel⟩ ↦ ⟨⟨ite_eq_left_iff.mpr fun nh ↦ (nh hsel).elim,
          fun j hj ↦ by simp at hj⟩, hβ⟩⟩
    have hpref_eq : TauCeti.Probability.prefixProj (SRWAState (n k)) 1 ⁻¹' A =
        walkAtEvent 0 (β k) := by
      ext p; simp [A, TauCeti.Probability.prefixProj_apply]
    rw [hB_eq, srwaPathLaw_prefix_inter_next_eq_mul (nonvacF k ∪ L) hFL (β k) (β k) 0
      (fun _ hw ↦ hw) S₁, hpref_eq, srwaPathLaw_walkAt_zero,
      ite_eq_left_iff.mpr fun nh ↦ (nh rfl).elim, one_mul]
    have hunsat : evalCNF (nonvacF k ∪ L) (β k) = false := by
      rw [evalCNF_union, hF_unsat k, Bool.false_and]
    rw [srwaKernel_chosen_mem_union hFL (disjoint_genClauseSet_of_disjoint (hDisj k) ω) hunsat]
    have hL_pos : (unsatClauses L (β k)).card ≠ 0 := by
      have := card_unsatClauses_eq_add L (β k) (x k); omega
    have hFL_neTop : ((unsatClauses (nonvacF k ∪ L) (β k)).card : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    exact mul_ne_zero (ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr hL_pos, hFL_neTop⟩)
      (ENNReal.inv_ne_zero.mpr (by simp))
  have hcondQ : ∀ k (ω : ↥(nonvacLL k) → ℕ),
      srwaUniformPathLaw (nonvacF k ∪ genClauseSet (nonvacLL k) ω)
        (satisfiableCNF_union_of_entailsSet (hF k)
          (entailsSet_subset (hEnt k) (genClauseSet_subset (nonvacLL k) ω)))
        (initEvent (β k) ∩ walkAtEvent 0 (β k) ∩
          ⋂ j ∈ Finset.Icc 1 0, {p | selInd (genClauseSet (nonvacLL k) ω) j p = 0}) ≠ 0 := by
    intro k ω
    have hev : initEvent (β k) ∩ walkAtEvent 0 (β k) ∩
        ⋂ j ∈ Finset.Icc 1 0, {p | selInd (genClauseSet (nonvacLL k) ω) j p = 0} =
        initEvent (β k) := by
      ext p; simp
    rw [hev, srwaUniformPathLaw_initEvent]
    exact ENNReal.inv_ne_zero.mpr (by simp)
  have hcondR : ∀ k (ω : ↥(nonvacLL k) → ℕ),
      srwaUniformPathLaw (nonvacF k ∪ genClauseSet (nonvacLL k) ω)
        (satisfiableCNF_union_of_entailsSet (hF k)
          (entailsSet_subset (hEnt k) (genClauseSet_subset (nonvacLL k) ω)))
        (initEvent (β k) ∩ walkAtEvent 0 (β k)) ≠ 0 := by
    intro k ω
    have hev : initEvent (β k) ∩ walkAtEvent 0 (β k) = initEvent (β k) := by
      ext p; simp
    rw [hev, srwaUniformPathLaw_initEvent]
    exact ENNReal.inv_ne_zero.mpr (by simp)
  let P₂ : ProbabilityMeasure ℝ :=
    ⟨johnsonSBMeasure 0 1 (2 : ℝ)⁻¹ 0,
      isProbabilityMeasure_johnsonSBMeasure zero_lt_one (by norm_num)⟩
  let P₁ : ProbabilityMeasure ℝ :=
    ⟨johnsonSBMeasure 0 1 1 0, isProbabilityMeasure_johnsonSBMeasure zero_lt_one zero_lt_one⟩
  refine ⟨n, nonvacF, hF, nonvacLL, hDisj, hEnt, β, x, hlen, hF_unsat, hmIn, hmOut, hm,
    P₂, P₁, rfl, rfl, ?_, ?_, ?_⟩
  · exact prop_PIsAsympSB nonvacF hF nonvacLL hDisj hEnt β β (fun _ ↦ 0) x zero_lt_two hlen
      (p := 1 / 2) (by norm_num) (by norm_num) hmIn hmOut
      (Eventually.of_forall fun k ω hIn _ ↦ hcondP k ω hIn)
      ⟨aemeasurable_id, by simp [P₂]⟩
  · exact prop_QisAsyJSBdist nonvacF hF nonvacLL hDisj hEnt β β (fun _ ↦ 1) (fun _ ↦ le_rfl)
      hF_unsat (p := 1 / 2) (by norm_num) (by norm_num) hm
      (Eventually.of_forall fun k ω _ ↦ hcondQ k ω)
      ⟨aemeasurable_id, by simp [P₁]⟩
  · exact prop_RisAsyJSBdist nonvacF hF nonvacLL hDisj hEnt β β (fun _ ↦ 0)
      hF_unsat (p := 1 / 2) (by norm_num) (by norm_num) hm
      (Eventually.of_forall fun k ω _ ↦ hcondR k ω)
      ⟨aemeasurable_id, by simp [P₁]⟩

end AsymptoticJohnsonSB

end Papers.arxiv_2210_13159
