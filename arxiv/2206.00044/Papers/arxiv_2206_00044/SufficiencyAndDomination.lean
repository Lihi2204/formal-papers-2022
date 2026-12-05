module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nickos Papadatos, "Order statistics from
   exchangeable random variables are always sufficient", arXiv:2206.00044 (v1),
   https://arxiv.org/abs/2206.00044. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Sufficiency.Factorization
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_00044.ConditionalExpectation

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Sufficiency of Order Statistics and Non-Domination of Exchangeable and I.I.D. Families

This module formalizes the concluding statistical theorems of Nickos Papadatos's paper *Order
statistics from exchangeable random variables are always sufficient* (`arXiv:2206.00044v1`):

- the family $\mathcal{F}$ (`exchangeableProbMeasures n`) of all exchangeable probability
  measures on $\mathbb{R}^n$ and its strict subfamily $\mathcal{F}' \subset \mathcal{F}$
  (`iidProbMeasures n`) of $n$-variate i.i.d. product probability measures;
- conditional-probability sufficiency (`Papers.arxiv_2206_00044.IsSufficientStatistic`), regular
  conditional-distribution sufficiency (`IsRegularSufficientStatistic`), and canonical
  Markov-kernel sufficiency (`ProbabilityTheory.IsSufficientStatistic`), proving that the
  order-statistic map `orderStatVec n` is sufficient across the entire family $\mathcal{F}$ (and
  hence $\mathcal{F}'$) via the parameter-free Markov kernel `orderStatCondKernel n`;
- non-domination (`¬ IsDominatedFamily`): for every $n \ge 1$, the family $\mathcal{F}'$ contains
  all diagonal Dirac measures $\delta_{(x,\ldots,x)}$ ($x \in \mathbb{R}$), so neither
  $\mathcal{F}'$ nor $\mathcal{F}$ is dominated by any $\sigma$-finite measure on $\mathbb{R}^n$
  (explaining why the Fisher–Neyman factorization criterion cannot establish sufficiency here),
  together with the $n = 0$ domination boundary, the $n \le 1$ equality
  `iidProbMeasures_eq_exchangeableProbMeasures_of_le_one`, the non-product exchangeable witness
  `twoPointExchangeableMeasure`, and the non-sufficiency witness
  `not_isSufficientStatistic_const_exchangeableProbMeasures`.

## Main declarations

- `Papers.arxiv_2206_00044.exchangeableProbMeasures`,
  `Papers.arxiv_2206_00044.iidProbMeasures`,
  `Papers.arxiv_2206_00044.map_mem_iidProbMeasures`,
  `Papers.arxiv_2206_00044.iidProbMeasures_subset_exchangeableProbMeasures`,
  `Papers.arxiv_2206_00044.iidProbMeasures_ssubset_exchangeableProbMeasures`: the families
  $\mathcal{F}' \subset \mathcal{F}$ of i.i.d. and exchangeable probability measures on
  $\mathbb{R}^n$.
- `Papers.arxiv_2206_00044.IsSufficientStatistic`,
  `Papers.arxiv_2206_00044.IsRegularSufficientStatistic`,
  `Papers.arxiv_2206_00044.isRegularSufficientStatistic_iff_exists_hasCondDistrib`,
  `Papers.arxiv_2206_00044.IsRegularSufficientStatistic.blackwell_isSufficientStatistic`,
  `Papers.arxiv_2206_00044.isRegularSufficientStatistic_orderStatVec`,
  `Papers.arxiv_2206_00044.isRegularSufficientStatistic_orderStatVec_iid`,
  `Papers.arxiv_2206_00044.isSufficientStatistic_orderStatVec`,
  `Papers.arxiv_2206_00044.isSufficientStatistic_orderStatVec_iid`,
  `Papers.arxiv_2206_00044.blackwell_isSufficientStatistic_orderStatVec`,
  `Papers.arxiv_2206_00044.blackwell_isSufficientStatistic_orderStatVec_iid`: sufficiency of the
  order statistics across $\mathcal{F}$ and $\mathcal{F}'$.
- `Papers.arxiv_2206_00044.IsDominatedFamily`,
  `Papers.arxiv_2206_00044.measure_pi_dirac_const`,
  `Papers.arxiv_2206_00044.dirac_const_mem_iidProbMeasures`,
  `Papers.arxiv_2206_00044.not_isDominatedFamily_iidProbMeasures`,
  `Papers.arxiv_2206_00044.not_isDominatedFamily_exchangeableProbMeasures`: non-domination of
  $\mathcal{F}'$ and $\mathcal{F}$ by any $\sigma$-finite measure for $n \ge 1$.
- `Papers.arxiv_2206_00044.isDominatedFamily_exchangeableProbMeasures_zero`,
  `Papers.arxiv_2206_00044.isDominatedFamily_iidProbMeasures_zero`,
  `Papers.arxiv_2206_00044.twoPointExchangeableMeasure`,
  `Papers.arxiv_2206_00044.iidProbMeasures_eq_exchangeableProbMeasures_of_le_one`,
  `Papers.arxiv_2206_00044.not_isSufficientStatistic_const_exchangeableProbMeasures`,
  `Papers.arxiv_2206_00044.not_isRegularSufficientStatistic_const_exchangeableProbMeasures`,
  `Papers.arxiv_2206_00044.not_blackwell_isSufficientStatistic_const_exchangeableProbMeasures`:
  sharpness boundaries and non-triviality witnesses.

## Source correspondence

- `main.tex` (lines 102–106, 232–245).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_00044

open MeasureTheory Set Finset ProbabilityTheory
open scoped ENNReal ProbabilityTheory

section Families

/-- The family $\mathcal{F}$ of all exchangeable probability measures on $\mathbb{R}^n$. -/
@[expose]
def exchangeableProbMeasures (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ : Measure (Fin n → ℝ) | IsProbabilityMeasure μ ∧ ProbabilityTheory.IsExchangeable id μ}

/-- Definitional expansion of `exchangeableProbMeasures`. -/
lemma exchangeableProbMeasures_def (n : ℕ) :
    exchangeableProbMeasures n =
      {μ : Measure (Fin n → ℝ) |
        IsProbabilityMeasure μ ∧ ProbabilityTheory.IsExchangeable id μ} :=
  rfl

/-- Characterization of membership in `exchangeableProbMeasures`. -/
@[simp, grind =]
lemma mem_exchangeableProbMeasures_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    μ ∈ exchangeableProbMeasures n ↔
      IsProbabilityMeasure μ ∧ ProbabilityTheory.IsExchangeable id μ :=
  Iff.rfl

/-- The pushforward law of an exchangeable measurable random vector $\mathbf{X}$ on a probability
space $(\Omega, \mathbb{P})$ belongs to $\mathcal{F}$. -/
lemma map_mem_exchangeableProbMeasures {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) :
    P.map X ∈ exchangeableProbMeasures n := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hprob, fun σ ↦ ?_⟩
  rw [Measure.map_id]
  have hfn : (fun ω : Fin n → ℝ ↦ fun j ↦ id ω (σ j)) = fun x i ↦ x (σ i) := rfl
  rw [hfn, Measure.map_map (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)) hX]
  exact hX_exch σ

/-- The family $\mathcal{F}'$ of all $n$-variate i.i.d. probability measures on $\mathbb{R}^n$,
i.e., finite product measures $\nu^{\otimes n}$ for probability measures $\nu$ on $\mathbb{R}$. -/
@[expose]
def iidProbMeasures (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ μ = Measure.pi (fun _ : Fin n ↦ ν)}

/-- Definitional expansion of `iidProbMeasures`. -/
lemma iidProbMeasures_def (n : ℕ) :
    iidProbMeasures n =
      {μ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ μ = Measure.pi (fun _ : Fin n ↦ ν)} :=
  rfl

/-- Characterization of membership in `iidProbMeasures`. -/
@[simp, grind =]
lemma mem_iidProbMeasures_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    μ ∈ iidProbMeasures n ↔
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ μ = Measure.pi (fun _ : Fin n ↦ ν) :=
  Iff.rfl

/-- Every $n$-fold product of a probability measure $\nu$ on $\mathbb{R}$ belongs to
$\mathcal{F}'$. -/
lemma measure_pi_const_mem_iidProbMeasures (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.pi (fun _ : Fin n ↦ ν) ∈ iidProbMeasures n :=
  ⟨ν, inferInstance, rfl⟩

/-- The pushforward law of an i.i.d. tuple of measurable random variables $(X_0, \ldots, X_{n-1})$
on a probability space $(\Omega, \mathbb{P})$ belongs to $\mathcal{F}'$. -/
lemma map_mem_iidProbMeasures {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) P P) :
    P.map (fun ω i ↦ X i ω) ∈ iidProbMeasures n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Measure.dirac (0 : ℝ), inferInstance, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hmeas : Measurable (fun ω (i : Fin 0) ↦ X i ω) := Measurable.of_eval hX
    have hpre : (fun ω (i : Fin 0) ↦ X i ω) ⁻¹' Set.pi Set.univ s = Set.univ := by
      ext ω
      simp
    rw [Measure.map_apply hmeas (MeasurableSet.pi Set.countable_univ fun i _ ↦ hs i),
      hpre, measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  · let ν : Measure ℝ := P.map (X ⟨0, hn⟩)
    have hν : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (hX ⟨0, hn⟩) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ⟨ν, hν, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable).mp hindep, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [(hident i ⟨0, hn⟩).map_eq]

/-- Every $n$-variate i.i.d. product probability measure is exchangeable: $\mathcal{F}' \subseteq
\mathcal{F}$. -/
theorem iidProbMeasures_subset_exchangeableProbMeasures (n : ℕ) :
    iidProbMeasures n ⊆ exchangeableProbMeasures n := by
  rintro _ ⟨ν, hν, rfl⟩
  refine ⟨inferInstance, fun σ ↦ ?_⟩
  rw [Measure.map_id]
  have hfn : (fun ω : Fin n → ℝ ↦ fun j ↦ id ω (σ j)) = fun x i ↦ x (σ i) := rfl
  rw [hfn]
  refine (Measure.pi_eq (μ := fun _ : Fin n ↦ ν) fun s hs ↦ ?_).symm
  have hperm : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ x (σ i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have hpre : (fun x : Fin n → ℝ ↦ fun i ↦ x (σ i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun j ↦ s (σ⁻¹ j) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
    · simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h (σ⁻¹ j)
    · simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h (σ i)
  rw [Measure.map_apply hperm (MeasurableSet.pi Set.countable_univ fun i _ ↦ hs i), hpre,
    Measure.pi_pi]
  exact Equiv.prod_comp σ⁻¹ fun i ↦ ν (s i)

end Families

section Sufficiency

/-- A measurable statistic $T : \alpha \to \beta$ is **sufficient** for a family $\mathcal{F}$ of
measures on $\alpha$ if for every measurable set $B \subseteq \alpha$ there exists a measurable
function $h : \beta \to \mathbb{R}$ (independent of $\mu \in \mathcal{F}$) such that
$\mu(B \mid \sigma(T)) = h \circ T$ $\mu$-almost everywhere for every $\mu \in \mathcal{F}$. -/
@[expose]
def IsSufficientStatistic {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (T : α → β) (ℱ : Set (Measure α)) : Prop :=
  Measurable T ∧ ∀ B : Set α, MeasurableSet B →
    ∃ h : β → ℝ, Measurable h ∧
      ∀ μ ∈ ℱ, μ⟦B | MeasurableSpace.comap T inferInstance⟧ =ᵐ[μ] fun x ↦ h (T x)

/-- Definitional expansion of `Papers.arxiv_2206_00044.IsSufficientStatistic`. -/
lemma isSufficientStatistic_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (T : α → β) (ℱ : Set (Measure α)) :
    Papers.arxiv_2206_00044.IsSufficientStatistic T ℱ ↔
      Measurable T ∧ ∀ B : Set α, MeasurableSet B →
        ∃ h : β → ℝ, Measurable h ∧
          ∀ μ ∈ ℱ, μ⟦B | MeasurableSpace.comap T inferInstance⟧ =ᵐ[μ] fun x ↦ h (T x) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2206_00044.IsSufficientStatistic`. -/
@[simp, grind =]
lemma isSufficientStatistic_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {T : α → β} {ℱ : Set (Measure α)} :
    Papers.arxiv_2206_00044.IsSufficientStatistic T ℱ ↔
      Measurable T ∧ ∀ B : Set α, MeasurableSet B →
        ∃ h : β → ℝ, Measurable h ∧
          ∀ μ ∈ ℱ, μ⟦B | MeasurableSpace.comap T inferInstance⟧ =ᵐ[μ] fun x ↦ h (T x) :=
  Iff.rfl

/-- A measurable statistic $T : \alpha \to \beta$ is **regularly sufficient** for a family
$\mathcal{F}$ of measures on $\alpha$ if there exists a single Markov kernel $\kappa :
\mathrm{Kernel}\,\beta\,\alpha$ (independent of $\mu \in \mathcal{F}$) disintegrating every
$\mu \in \mathcal{F}$ as $\mu_* (T, \mathrm{id}) = (\mu_* T) \otimes_m \kappa$. -/
@[expose]
def IsRegularSufficientStatistic {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (T : α → β) (ℱ : Set (Measure α)) : Prop :=
  Measurable T ∧ ∃ κ : Kernel β α, IsMarkovKernel κ ∧
    ∀ μ ∈ ℱ, μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ κ

/-- Definitional expansion of `IsRegularSufficientStatistic`. -/
lemma isRegularSufficientStatistic_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (T : α → β) (ℱ : Set (Measure α)) :
    IsRegularSufficientStatistic T ℱ ↔
      Measurable T ∧ ∃ κ : Kernel β α, IsMarkovKernel κ ∧
        ∀ μ ∈ ℱ, μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ κ :=
  Iff.rfl

/-- Characterization of `IsRegularSufficientStatistic`. -/
@[simp, grind =]
lemma isRegularSufficientStatistic_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {T : α → β} {ℱ : Set (Measure α)} :
    IsRegularSufficientStatistic T ℱ ↔
      Measurable T ∧ ∃ κ : Kernel β α, IsMarkovKernel κ ∧
        ∀ μ ∈ ℱ, μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ κ :=
  Iff.rfl

/-- Regular sufficiency is equivalent to the existence of a single Markov kernel $\kappa$
yielding `ProbabilityTheory.HasCondDistrib id T κ μ` for every $\mu \in \mathcal{F}$. -/
theorem isRegularSufficientStatistic_iff_exists_hasCondDistrib {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {T : α → β} {ℱ : Set (Measure α)} :
    IsRegularSufficientStatistic T ℱ ↔
      Measurable T ∧ ∃ κ : Kernel β α, IsMarkovKernel κ ∧
        ∀ μ ∈ ℱ, ProbabilityTheory.HasCondDistrib id T κ μ := by
  constructor
  · rintro ⟨hT, κ, hκ, hcomp⟩
    exact ⟨hT, κ, hκ, fun μ hμ ↦
      ⟨(hT.prodMk measurable_id).aemeasurable, hcomp μ hμ⟩⟩
  · rintro ⟨hT, κ, hκ, hhas⟩
    exact ⟨hT, κ, hκ, fun μ hμ ↦ (hhas μ hμ).map_eq⟩

/-- Regular sufficiency implies conditional-probability sufficiency for any family of finite
measures. -/
theorem IsRegularSufficientStatistic.isSufficientStatistic {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {T : α → β} {ℱ : Set (Measure α)}
    (hreg : IsRegularSufficientStatistic T ℱ) (hfin : ∀ μ ∈ ℱ, IsFiniteMeasure μ) :
    Papers.arxiv_2206_00044.IsSufficientStatistic T ℱ := by
  rcases hreg with ⟨hT, κ, hκ, hcomp⟩
  refine ⟨hT, fun B hB ↦ ?_⟩
  refine ⟨fun y ↦ (κ y).real B, ((κ.measurable_coe hB).ennreal_toReal), fun μ hμ ↦ ?_⟩
  have : IsFiniteMeasure μ := hfin μ hμ
  have hmT : MeasurableSpace.comap T inferInstance ≤ ‹MeasurableSpace α› := hT.comap_le
  have hint : Integrable (B.indicator fun _ : α ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmT hint ?_ ?_ ?_).symm
  · intro _ _ _
    have hle : ∀ x : α, ‖(κ (T x)).real B‖ ≤ 1 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using prob_le_one (μ := κ (T x)) (s := B))
    exact ((integrable_const (1 : ℝ)).mono'
      (((κ.measurable_coe hB).ennreal_toReal).comp hT).aestronglyMeasurable
      (Filter.Eventually.of_forall hle)).integrableOn
  · rintro A ⟨S, hS, rfl⟩ _
    have hSB : μ.map (fun x ↦ (T x, x)) (S ×ˢ B) = (μ.map T ⊗ₘ κ) (S ×ˢ B) := by
      rw [hcomp μ hμ]
    have hTid : Measurable (fun x : α ↦ (T x, x)) := hT.prodMk measurable_id
    rw [Measure.map_apply hTid (hS.prod hB),
      Measure.compProd_apply_prod hS hB,
      setLIntegral_map hS (κ.measurable_coe hB) hT] at hSB
    have hpre : (fun x ↦ (T x, x)) ⁻¹' (S ×ˢ B) = T ⁻¹' S ∩ B := rfl
    rw [hpre] at hSB
    have htoReal : (μ (T ⁻¹' S ∩ B)).toReal = (∫⁻ x in T ⁻¹' S, κ (T x) B ∂μ).toReal :=
      congr_arg ENNReal.toReal hSB
    have hm_ae : AEStronglyMeasurable (fun x ↦ κ (T x) B) (μ.restrict (T ⁻¹' S)) :=
      ((κ.measurable_coe hB).comp hT).aemeasurable.aestronglyMeasurable
    have hlt : ∀ᵐ x ∂(μ.restrict (T ⁻¹' S)), κ (T x) B < ⊤ :=
      Filter.Eventually.of_forall fun x ↦ measure_lt_top _ B
    rw [← integral_toReal hm_ae.aemeasurable hlt] at htoReal
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply hB, Set.inter_comm]
    exact htoReal.symm
  · exact (((κ.measurable_coe hB).ennreal_toReal).comp (measurable_iff_comap_le.mpr le_rfl))
      |>.aestronglyMeasurable

/-- Regular sufficiency implies canonical Markov-kernel sufficiency
(`ProbabilityTheory.IsSufficientStatistic`) for any family of finite measures. -/
theorem IsRegularSufficientStatistic.blackwell_isSufficientStatistic {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {T : α → β} {ℱ : Set (Measure α)}
    (hreg : IsRegularSufficientStatistic T ℱ) (hfin : ∀ μ ∈ ℱ, IsFiniteMeasure μ) :
    ProbabilityTheory.IsSufficientStatistic (fun μ : ℱ ↦ μ.1) T := by
  rcases hreg with ⟨hT, κ, hκ, hcomp⟩
  refine ⟨κ, hκ, fun μ ↦ ?_⟩
  have : IsFiniteMeasure μ.1 := hfin μ.1 μ.2
  have hTid : Measurable (fun x : α ↦ (T x, x)) := hT.prodMk measurable_id
  rw [← Measure.snd_compProd, ← hcomp μ.1 μ.2]
  change (μ.1.map (fun x ↦ (T x, x))).map Prod.snd = μ.1
  rw [Measure.map_map measurable_snd hTid]
  exact Measure.map_id

/-- Regular sufficiency implies shared conditional laws (`ProbabilityTheory.SharedCondLaw`) across
all pairs of measures in $\mathcal{F}$. -/
theorem IsRegularSufficientStatistic.sharedCondLaw {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {T : α → β} {ℱ : Set (Measure α)}
    (hreg : IsRegularSufficientStatistic T ℱ) {μ μ' : Measure α}
    (hμ : μ ∈ ℱ) (hμ' : μ' ∈ ℱ) :
    ProbabilityTheory.SharedCondLaw id T μ id T μ' := by
  rcases hreg with ⟨_, κ, hκ, hcomp⟩
  exact ⟨κ, hκ, hcomp μ hμ, hcomp μ' hμ'⟩

/-- **Main Sufficiency Theorem**: The order-statistic map `orderStatVec n` is regularly sufficient
within the entire family $\mathcal{F}$ of exchangeable probability measures on $\mathbb{R}^n$, with
universal conditional Markov kernel `orderStatCondKernel n`. -/
theorem isRegularSufficientStatistic_orderStatVec (n : ℕ) :
    IsRegularSufficientStatistic (orderStatVec n) (exchangeableProbMeasures n) := by
  refine ⟨measurable_orderStatVec n, orderStatCondKernel n, inferInstance, fun μ hμ ↦ ?_⟩
  rcases hμ with ⟨hprob, hexch⟩
  exact map_orderStatVec_prod_eq_compProd measurable_id hexch

/-- The order-statistic map `orderStatVec n` is regularly sufficient within the subfamily
$\mathcal{F}'$ of $n$-variate i.i.d. probability measures on $\mathbb{R}^n$. -/
theorem isRegularSufficientStatistic_orderStatVec_iid (n : ℕ) :
    IsRegularSufficientStatistic (orderStatVec n) (iidProbMeasures n) := by
  rcases isRegularSufficientStatistic_orderStatVec n with ⟨hmeas, κ, hκ, hcomp⟩
  exact ⟨hmeas, κ, hκ, fun μ hμ ↦
    hcomp μ (iidProbMeasures_subset_exchangeableProbMeasures n hμ)⟩

/-- The order-statistic map `orderStatVec n` is sufficient within the entire family $\mathcal{F}$
of exchangeable probability measures on $\mathbb{R}^n$. -/
theorem isSufficientStatistic_orderStatVec (n : ℕ) :
    Papers.arxiv_2206_00044.IsSufficientStatistic
      (orderStatVec n) (exchangeableProbMeasures n) :=
  (isRegularSufficientStatistic_orderStatVec n).isSufficientStatistic fun _ hμ ↦ by
    have : IsProbabilityMeasure _ := hμ.1
    infer_instance

/-- The order-statistic map `orderStatVec n` is sufficient within the subfamily $\mathcal{F}'$ of
$n$-variate i.i.d. probability measures on $\mathbb{R}^n$. -/
theorem isSufficientStatistic_orderStatVec_iid (n : ℕ) :
    Papers.arxiv_2206_00044.IsSufficientStatistic (orderStatVec n) (iidProbMeasures n) := by
  rcases isSufficientStatistic_orderStatVec n with ⟨hmeas, hsuff⟩
  exact ⟨hmeas, fun B hB ↦ by
    obtain ⟨h, hh, hfor⟩ := hsuff B hB
    exact ⟨h, hh, fun μ hμ ↦ hfor μ (iidProbMeasures_subset_exchangeableProbMeasures n hμ)⟩⟩

/-- The order-statistic map `orderStatVec n` satisfies canonical Markov-kernel sufficiency
(`ProbabilityTheory.IsSufficientStatistic`) across the family $\mathcal{F}$ of exchangeable
probability measures on $\mathbb{R}^n$. -/
theorem blackwell_isSufficientStatistic_orderStatVec (n : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun μ : exchangeableProbMeasures n ↦ μ.1) (orderStatVec n) :=
  (isRegularSufficientStatistic_orderStatVec n).blackwell_isSufficientStatistic fun _ hμ ↦ by
    have : IsProbabilityMeasure _ := hμ.1
    infer_instance

/-- The order-statistic map `orderStatVec n` satisfies canonical Markov-kernel sufficiency
(`ProbabilityTheory.IsSufficientStatistic`) across the subfamily $\mathcal{F}'$ of $n$-variate
i.i.d. probability measures on $\mathbb{R}^n$. -/
theorem blackwell_isSufficientStatistic_orderStatVec_iid (n : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun μ : iidProbMeasures n ↦ μ.1) (orderStatVec n) := by
  obtain ⟨κ, hκ, hcomp⟩ := blackwell_isSufficientStatistic_orderStatVec n
  exact ⟨κ, hκ, fun μ ↦ hcomp ⟨μ.1, iidProbMeasures_subset_exchangeableProbMeasures n μ.2⟩⟩

/-- Every exchangeable probability measure $\mu \in \mathcal{F}$ has the same canonical
conditional distribution `condDistrib id (orderStatVec n) μ` equal to `orderStatCondKernel n`
almost everywhere under $\mu_* \mathbf{Y}$. -/
theorem condDistrib_orderStatVec_eq_orderStatCondKernel_of_mem_exchangeableProbMeasures
    {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ ∈ exchangeableProbMeasures n) :
    ProbabilityTheory.condDistrib id (orderStatVec n) μ =ᵐ[μ.map (orderStatVec n)]
      orderStatCondKernel n :=
  condDistrib_orderStatVec_ae_eq measurable_id hμ.2

/-- Any two exchangeable probability measures $\mu, \mu' \in \mathcal{F}$ share the same
conditional distribution given the order statistics. -/
theorem sharedCondLaw_orderStatVec_of_mem_exchangeableProbMeasures
    {n : ℕ} {μ μ' : Measure (Fin n → ℝ)}
    (hμ : μ ∈ exchangeableProbMeasures n) (hμ' : μ' ∈ exchangeableProbMeasures n) :
    ProbabilityTheory.SharedCondLaw id (orderStatVec n) μ id (orderStatVec n) μ' :=
  (isRegularSufficientStatistic_orderStatVec n).sharedCondLaw hμ hμ'

end Sufficiency

section Domination

/-- A family $\mathcal{F}$ of measures on $\alpha$ is **dominated** if there exists a single
$\sigma$-finite measure $\nu$ on $\alpha$ such that $\mu \ll \nu$ for every $\mu \in \mathcal{F}$.
-/
@[expose]
def IsDominatedFamily {α : Type*} [MeasurableSpace α] (ℱ : Set (Measure α)) : Prop :=
  ∃ ν : Measure α, SigmaFinite ν ∧ ∀ μ ∈ ℱ, μ ≪ ν

/-- Definitional expansion of `IsDominatedFamily`. -/
lemma isDominatedFamily_def {α : Type*} [MeasurableSpace α] (ℱ : Set (Measure α)) :
    IsDominatedFamily ℱ ↔ ∃ ν : Measure α, SigmaFinite ν ∧ ∀ μ ∈ ℱ, μ ≪ ν :=
  Iff.rfl

/-- Characterization of `IsDominatedFamily`. -/
@[simp, grind =]
lemma isDominatedFamily_iff {α : Type*} [MeasurableSpace α] {ℱ : Set (Measure α)} :
    IsDominatedFamily ℱ ↔ ∃ ν : Measure α, SigmaFinite ν ∧ ∀ μ ∈ ℱ, μ ≪ ν :=
  Iff.rfl

/-- Domination is downward closed under inclusion of measure families. -/
lemma IsDominatedFamily.anti {α : Type*} [MeasurableSpace α] {ℱ₁ ℱ₂ : Set (Measure α)}
    (hsub : ℱ₁ ⊆ ℱ₂) (hdom : IsDominatedFamily ℱ₂) : IsDominatedFamily ℱ₁ := by
  rcases hdom with ⟨ν, hσ, hac⟩
  exact ⟨ν, hσ, fun μ hμ ↦ hac μ (hsub hμ)⟩

/-- The $n$-fold product of the Dirac measure $\delta_x$ on $\mathbb{R}$ equals the $n$-variate
diagonal Dirac measure $\delta_{(x, \ldots, x)}$ on $\mathbb{R}^n$. -/
theorem measure_pi_dirac_const (n : ℕ) (x : ℝ) :
    Measure.pi (fun _ : Fin n ↦ Measure.dirac x) = Measure.dirac (fun _ : Fin n ↦ x) := by
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ Measure.dirac x) fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.pi Set.countable_univ fun i _ ↦ hs i)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i : Fin n, x ∈ s i
  · have hmem : (fun _ : Fin n ↦ x) ∈ Set.univ.pi s := fun i _ ↦ h i
    rw [Set.indicator_of_mem hmem, Pi.one_apply,
      Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (h i), Pi.one_apply]]
  · have hnot : (fun _ : Fin n ↦ x) ∉ Set.univ.pi s :=
      fun hm ↦ h fun i ↦ hm i (Set.mem_univ i)
    rw [Set.indicator_of_notMem hnot]
    rcases not_forall.mp h with ⟨i₀, hi₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [Set.indicator_of_notMem hi₀])).symm

/-- For every $x \in \mathbb{R}$, the diagonal Dirac measure $\delta_{(x,\ldots,x)}$ belongs to
$\mathcal{F}'$. -/
theorem dirac_const_mem_iidProbMeasures (n : ℕ) (x : ℝ) :
    Measure.dirac (fun _ : Fin n ↦ x) ∈ iidProbMeasures n :=
  ⟨Measure.dirac x, inferInstance, (measure_pi_dirac_const n x).symm⟩

/-- For every $x \in \mathbb{R}$, the diagonal Dirac measure $\delta_{(x,\ldots,x)}$ belongs to
$\mathcal{F}$. -/
theorem dirac_const_mem_exchangeableProbMeasures (n : ℕ) (x : ℝ) :
    Measure.dirac (fun _ : Fin n ↦ x) ∈ exchangeableProbMeasures n :=
  iidProbMeasures_subset_exchangeableProbMeasures n (dirac_const_mem_iidProbMeasures n x)

/-- Any family of measures containing an injective uncountable collection of Dirac measures on a
space with measurable singletons cannot be dominated by a $\sigma$-finite measure. -/
theorem not_isDominatedFamily_of_uncountable_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Uncountable ι] {ℱ : Set (Measure α)} {f : ι → α}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i : ι, Measure.dirac (f i) ∈ ℱ) :
    ¬ IsDominatedFamily ℱ := by
  rintro ⟨ν, hσ, hac⟩
  have hpos : ∀ i : ι, 0 < ν {f i} := by
    intro i
    refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
    have hdir : Measure.dirac (f i) {f i} = 0 := hac (Measure.dirac (f i)) (hf_mem i) hzero
    simp at hdir
  have hcount : Set.Countable {i : ι | 0 < ν {f i}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun i ↦ measurableSet_singleton (f i))
      (fun i j hij ↦ Set.disjoint_singleton.mpr (hf_inj.ne hij))
  have huniv : {i : ι | 0 < ν {f i}} = Set.univ := Set.ext fun i ↦ by simp [hpos i]
  rw [huniv] at hcount
  exact Set.not_countable_univ hcount

/-- **Non-Domination of $\mathcal{F}'$**: For every $n \ge 1$, there is no $\sigma$-finite measure
on $\mathbb{R}^n$ dominating the family $\mathcal{F}'$ of $n$-variate i.i.d. probability measures.
-/
theorem not_isDominatedFamily_iidProbMeasures {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsDominatedFamily (iidProbMeasures n) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact not_isDominatedFamily_of_uncountable_dirac Function.const_injective
    (dirac_const_mem_iidProbMeasures n)

/-- **Non-Domination of $\mathcal{F}$**: For every $n \ge 1$, there is no $\sigma$-finite measure
on $\mathbb{R}^n$ dominating the family $\mathcal{F}$ of exchangeable probability measures. -/
theorem not_isDominatedFamily_exchangeableProbMeasures {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsDominatedFamily (exchangeableProbMeasures n) := fun hdom ↦
  not_isDominatedFamily_iidProbMeasures hn
    (hdom.anti (iidProbMeasures_subset_exchangeableProbMeasures n))

end Domination

section SharpnessAndWitnesses

/-- Sharpness of the hypothesis $1 \le n$ in `not_isDominatedFamily_exchangeableProbMeasures`:
when $n = 0$, $\mathbb{R}^0$ has a single point and $\mathcal{F}$ is dominated by the Dirac
probability measure at the empty tuple. -/
theorem isDominatedFamily_exchangeableProbMeasures_zero :
    IsDominatedFamily (exchangeableProbMeasures 0) := by
  refine ⟨Measure.dirac isEmptyElim, inferInstance, fun μ hμ ↦ ?_⟩
  rcases hμ with ⟨hprob, _⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hdir ↦ ?_
  have hemp : isEmptyElim ∉ s := by
    intro hmem
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem] at hdir
    exact one_ne_zero hdir
  have hsub : s = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    convert hemp
  rw [hsub, measure_empty]

/-- Sharpness of $1 \le n$ in `not_isDominatedFamily_iidProbMeasures`: when $n = 0$, the
i.i.d. family $\mathcal{F}'$ is also dominated. -/
theorem isDominatedFamily_iidProbMeasures_zero :
    IsDominatedFamily (iidProbMeasures 0) :=
  isDominatedFamily_exchangeableProbMeasures_zero.anti
    (iidProbMeasures_subset_exchangeableProbMeasures 0)

/-- Non-product exchangeable probability measure
$\mu_n = \frac{1}{2}\delta_{(0,\ldots,0)} + \frac{1}{2}\delta_{(1,\ldots,1)}$ on $\mathbb{R}^n$,
demonstrating that $\mathcal{F}' \subset \mathcal{F}$ is a strict inclusion for $n \ge 2$. -/
@[expose]
noncomputable def twoPointExchangeableMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ : Fin n ↦ (0 : ℝ)) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ : Fin n ↦ (1 : ℝ))

/-- Definitional expansion of `twoPointExchangeableMeasure`. -/
lemma twoPointExchangeableMeasure_def (n : ℕ) :
    twoPointExchangeableMeasure n =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ : Fin n ↦ (0 : ℝ)) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ : Fin n ↦ (1 : ℝ)) :=
  rfl

private lemma twoPointExchangeableMeasure_mem_exchangeable (n : ℕ) :
    twoPointExchangeableMeasure n ∈ exchangeableProbMeasures n := by
  have hprob : IsProbabilityMeasure (twoPointExchangeableMeasure n) := by
    refine ⟨?_⟩
    simp only [twoPointExchangeableMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
  refine ⟨hprob, fun σ ↦ ?_⟩
  have hperm : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ x (σ i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  rw [Measure.map_id]
  have hfn : (fun ω : Fin n → ℝ ↦ fun j ↦ id ω (σ j)) = fun x i ↦ x (σ i) := rfl
  rw [hfn]
  ext s hs
  rw [Measure.map_apply hperm hs]
  simp only [twoPointExchangeableMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ (hs.preimage hperm), Measure.dirac_apply' _ hs]
  rfl

/-- For every $n \ge 2$, the subfamily $\mathcal{F}'$ of $n$-variate i.i.d. probability measures is
strictly contained in the family $\mathcal{F}$ of exchangeable probability measures. -/
theorem iidProbMeasures_ssubset_exchangeableProbMeasures {n : ℕ} (hn : 2 ≤ n) :
    iidProbMeasures n ⊂ exchangeableProbMeasures n := by
  refine ⟨iidProbMeasures_subset_exchangeableProbMeasures n, fun hsub ↦ ?_⟩
  obtain ⟨ν, hν, hpi⟩ := hsub (twoPointExchangeableMeasure_mem_exchangeable n)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let s₀ : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ ({0} : Set ℝ)
  let s₁ : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ ({1} : Set ℝ)
  let s₀₁ : Set (Fin n → ℝ) :=
    Set.pi Set.univ fun i ↦ if i = i₀ then ({0} : Set ℝ) else ({1} : Set ℝ)
  have hs₀_meas : MeasurableSet s₀ :=
    MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_singleton 0
  have hs₁_meas : MeasurableSet s₁ :=
    MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_singleton 1
  have hs₀₁_meas : MeasurableSet s₀₁ :=
    MeasurableSet.pi Set.countable_univ fun i _ ↦ by split_ifs <;> exact measurableSet_singleton _
  have h_zero_not_s₁ : (fun _ : Fin n ↦ (0 : ℝ)) ∉ s₁ := fun h ↦ by
    have := h i₀ (Set.mem_univ i₀)
    simp at this
  have h_one_not_s₀ : (fun _ : Fin n ↦ (1 : ℝ)) ∉ s₀ := fun h ↦ by
    have := h i₀ (Set.mem_univ i₀)
    simp at this
  have h_zero_not_s₀₁ : (fun _ : Fin n ↦ (0 : ℝ)) ∉ s₀₁ := fun h ↦ by
    have := h i₁ (Set.mem_univ i₁)
    simp [hi_ne.symm] at this
  have h_one_not_s₀₁ : (fun _ : Fin n ↦ (1 : ℝ)) ∉ s₀₁ := fun h ↦ by
    have := h i₀ (Set.mem_univ i₀)
    simp at this
  have h_zero_mem_s₀ : (fun _ : Fin n ↦ (0 : ℝ)) ∈ s₀ := fun _ _ ↦ rfl
  have h_one_mem_s₁ : (fun _ : Fin n ↦ (1 : ℝ)) ∈ s₁ := fun _ _ ↦ rfl
  have hm₀ : Measure.pi (fun _ : Fin n ↦ ν) s₀ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← hpi]
    simp [twoPointExchangeableMeasure, hs₀_meas, h_zero_mem_s₀, h_one_not_s₀]
  have hm₁ : Measure.pi (fun _ : Fin n ↦ ν) s₁ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← hpi]
    simp [twoPointExchangeableMeasure, hs₁_meas, h_zero_not_s₁, h_one_mem_s₁]
  have hm₀₁ : Measure.pi (fun _ : Fin n ↦ ν) s₀₁ = 0 := by
    rw [← hpi]
    simp [twoPointExchangeableMeasure, hs₀₁_meas, h_zero_not_s₀₁, h_one_not_s₀₁]
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm₀ hm₁
  rw [Measure.pi_pi] at hm₀₁
  have hν₀_ne : ν {0} ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hm₀
    exact absurd (congr_arg ENNReal.toReal hm₀) (by norm_num)
  have hν₁_ne : ν {1} ≠ 0 := by
    intro h1
    rw [h1, zero_pow (by omega)] at hm₁
    exact absurd (congr_arg ENNReal.toReal hm₁) (by norm_num)
  rcases Finset.prod_eq_zero_iff.mp hm₀₁ with ⟨i, _, hi⟩
  by_cases hio : i = i₀
  · simp [hio, hν₀_ne] at hi
  · simp [hio, hν₁_ne] at hi

/-- Sharpness of $2 \le n$ in `iidProbMeasures_ssubset_exchangeableProbMeasures`: for every
$n \le 1$, every exchangeable probability measure on $\mathbb{R}^n$ is an i.i.d. product
probability measure, so $\mathcal{F}' = \mathcal{F}$. -/
theorem iidProbMeasures_eq_exchangeableProbMeasures_of_le_one {n : ℕ} (hn : n ≤ 1) :
    iidProbMeasures n = exchangeableProbMeasures n := by
  refine Set.Subset.antisymm (iidProbMeasures_subset_exchangeableProbMeasures n) fun μ hμ ↦ ?_
  have : IsProbabilityMeasure μ := hμ.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · refine ⟨Measure.dirac (0 : ℝ), inferInstance, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    have huniv : Set.pi Set.univ s = Set.univ := by
      ext x
      simp
    rw [huniv, measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  · have hcoord : Measurable (fun x : Fin 1 → ℝ ↦ x 0) := measurable_pi_apply 0
    have hν : IsProbabilityMeasure (μ.map (fun x : Fin 1 → ℝ ↦ x 0)) :=
      ⟨by rw [Measure.map_apply hcoord MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ⟨μ.map (fun x : Fin 1 → ℝ ↦ x 0), hν, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : Set.pi Set.univ s = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' (s 0) := by
      ext x
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_preimage]
      exact ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim i 0 ▸ h⟩
    rw [hpre, Fin.prod_univ_one, Measure.map_apply hcoord (hs 0)]

/-- Non-triviality of statistical sufficiency: for every $n \ge 1$, the constant statistic
$\mathbf{x} \mapsto 0$ is not sufficient for the family $\mathcal{F}$ of exchangeable probability
measures on $\mathbb{R}^n$. -/
theorem not_isSufficientStatistic_const_exchangeableProbMeasures {n : ℕ} (hn : 1 ≤ n) :
    ¬ Papers.arxiv_2206_00044.IsSufficientStatistic
      (fun _ : Fin n → ℝ ↦ (0 : ℝ)) (exchangeableProbMeasures n) := by
  rintro ⟨hT, hsuff⟩
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ ({0} : Set ℝ)
  have hB : MeasurableSet B :=
    MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_singleton 0
  obtain ⟨h, _, hfor⟩ := hsuff B hB
  have heval : ∀ μ ∈ exchangeableProbMeasures n, μ.real B = h 0 := by
    intro μ hμ
    have : IsProbabilityMeasure μ := hμ.1
    have hint : Integrable (B.indicator fun _ : Fin n → ℝ ↦ (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hB
    have hset := setIntegral_condExp hT.comap_le hint MeasurableSet.univ
    have heq :
        μ⟦B | Real.measurableSpace.comap fun _ : Fin n → ℝ ↦ (0 : ℝ)⟧ =ᵐ[μ] fun _ ↦ h 0 :=
      hfor μ hμ
    rw [Measure.restrict_univ, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one,
      integral_congr_ae heq, integral_const, probReal_univ, one_smul] at hset
    exact hset.symm
  have h0 : (Measure.dirac (fun _ : Fin n ↦ (0 : ℝ))).real B = 1 := by
    have hmem : (fun _ : Fin n ↦ (0 : ℝ)) ∈ B := fun _ _ ↦ rfl
    simp [measureReal_def, hB, hmem]
  have h1 : (Measure.dirac (fun _ : Fin n ↦ (1 : ℝ))).real B = 0 := by
    have hnot : (fun _ : Fin n ↦ (1 : ℝ)) ∉ B := fun hm ↦ by
      have := hm ⟨0, hn⟩ (Set.mem_univ _)
      simp at this
    simp [measureReal_def, hB, hnot]
  have eq0 := (heval _ (dirac_const_mem_exchangeableProbMeasures n 0)).symm.trans h0
  have eq1 := (heval _ (dirac_const_mem_exchangeableProbMeasures n 1)).symm.trans h1
  exact one_ne_zero (eq0.symm.trans eq1)

/-- For every $n \ge 1$, the constant statistic $\mathbf{x} \mapsto 0$ is not regularly
sufficient for the family $\mathcal{F}$ of exchangeable probability measures on $\mathbb{R}^n$. -/
theorem not_isRegularSufficientStatistic_const_exchangeableProbMeasures {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRegularSufficientStatistic
      (fun _ : Fin n → ℝ ↦ (0 : ℝ)) (exchangeableProbMeasures n) :=
  fun hreg ↦ not_isSufficientStatistic_const_exchangeableProbMeasures hn <|
    hreg.isSufficientStatistic fun _ hμ ↦ by
      have : IsProbabilityMeasure _ := hμ.1
      infer_instance

/-- For every $n \ge 1$, the constant statistic $\mathbf{x} \mapsto 0$ is not sufficient in the
sense of `ProbabilityTheory.IsSufficientStatistic` for the family $\mathcal{F}$ of exchangeable
probability measures on $\mathbb{R}^n$. -/
theorem not_blackwell_isSufficientStatistic_const_exchangeableProbMeasures {n : ℕ} (hn : 1 ≤ n) :
    ¬ ProbabilityTheory.IsSufficientStatistic
      (fun μ : exchangeableProbMeasures n ↦ μ.1) (fun _ : Fin n → ℝ ↦ (0 : ℝ)) := by
  rintro ⟨κ, _, hcomp⟩
  have hconst : ∀ μ : exchangeableProbMeasures n, κ (0 : ℝ) = μ.1 := by
    intro μ
    have : IsProbabilityMeasure μ.1 := μ.2.1
    have hμ := hcomp μ
    rw [Measure.map_const, measure_univ, one_smul ℝ≥0∞] at hμ
    exact (Measure.dirac_bind κ.measurable (0 : ℝ)).symm.trans hμ
  have h01 :
      Measure.dirac (fun _ : Fin n ↦ (0 : ℝ)) = Measure.dirac (fun _ : Fin n ↦ (1 : ℝ)) :=
    (hconst ⟨_, dirac_const_mem_exchangeableProbMeasures n 0⟩).symm.trans
      (hconst ⟨_, dirac_const_mem_exchangeableProbMeasures n 1⟩)
  have hne : (fun _ : Fin n ↦ (0 : ℝ)) ≠ (fun _ : Fin n ↦ (1 : ℝ)) := fun h ↦
    zero_ne_one (congr_fun h ⟨0, hn⟩)
  exact dirac_ne_dirac hne h01

end SharpnessAndWitnesses

end Papers.arxiv_2206_00044
