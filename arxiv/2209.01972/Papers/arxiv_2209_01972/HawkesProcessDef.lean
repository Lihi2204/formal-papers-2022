module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2209_01972.HawkesKernel
public import Papers.arxiv_2209_01972.MultipleIntegrals

import Mathlib.Data.Set.Card
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Linear Hawkes Processes and Poisson-Configuration Predictability

Formalizes Section 4.1 (Definition 4.3) of Hillairet and Réveillac, *On the chaotic expansion for
counting processes* (`arXiv:2209.01972v1`) under standard Lean axioms, together with predictability
and point-configuration helpers on `ConfigX`:

- Left-limit and jump operators `leftLimProcess`, `processJump` and the filtered-probability
  definition `IsLinearHawkesProcess`, with `IsLinearHawkesProcess.martingale_compensated` and
  `IsLinearHawkesProcess.integral_count_eq`.
- Windowed-sum, `natFiltration`-predictability, `insertPt`-invariance, and a.s. distinct-time
  (`ae_poissonP_distinct_fst`) lemmas on `ConfigX`.

## Main declarations

- `Papers.«arxiv-2209.01972».leftLimProcess`, `Papers.«arxiv-2209.01972».processJump`,
  `Papers.«arxiv-2209.01972».IsLinearHawkesProcess`,
  `Papers.«arxiv-2209.01972».IsLinearHawkesProcess.martingale_compensated`,
  `Papers.«arxiv-2209.01972».IsLinearHawkesProcess.integral_count_eq`.
- `Papers.«arxiv-2209.01972».measurable_window_Icc_natFiltration`,
  `Papers.«arxiv-2209.01972».isStronglyPredictable_of_window_Iio`,
  `Papers.«arxiv-2209.01972».ae_poissonP_distinct_fst`.

## Source correspondence

- `main.tex`:
  - `\label{def:standardHawkes}`: `IsLinearHawkesProcess`,
    `IsLinearHawkesProcess.martingale_compensated`, `IsLinearHawkesProcess.integral_count_eq`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Abstract Linear Hawkes Counting Processes -/

/-- Left-hand supremum $H_{s-}(\omega) := \sup_{u < s} H_u(\omega)$ for $s > 0$ (and $H_0(\omega)$
at $s = 0$) of a real-valued process indexed by $\mathbb{R}_+$. -/
def leftLimProcess {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s = 0 then H 0 ω else ⨆ u : Set.Iio s, H u.1 ω

lemma leftLimProcess_def {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    leftLimProcess H s ω = if s = 0 then H 0 ω else ⨆ u : Set.Iio s, H u.1 ω := (rfl)

@[simp, grind =] theorem leftLimProcess_zero {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    leftLimProcess H 0 ω = H 0 ω := by simp [leftLimProcess_def]

theorem leftLimProcess_of_pos {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) {s : ℝ≥0} (hs : 0 < s) (ω : Ω) :
    leftLimProcess H s ω = ⨆ u : Set.Iio s, H u.1 ω := by
  rw [leftLimProcess_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne']

/-- Jump size $\Delta H_s(\omega) := H_s(\omega) - H_{s-}(\omega)$ of a process on
$\mathbb{R}_+$. -/
def processJump {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  H s ω - leftLimProcess H s ω

lemma processJump_def {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    processJump H s ω = H s ω - leftLimProcess H s ω := (rfl)

@[simp, grind =] theorem processJump_apply {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    processJump H s ω = H s ω - leftLimProcess H s ω := (rfl)

@[grind =] theorem processJump_zero {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    processJump H 0 ω = 0 := by simp

/-- Linear Hawkes process $(H, \lambda)$ on a filtered space $(\Omega, \mathcal{F}, \mathbb{P},
\mathbb{F})$ with baseline intensity $\mu > 0$ and subcritical excitation kernel $\Phi$. -/
structure IsLinearHawkesProcess {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (μ : ℝ) (Φ : ℝ → ℝ)
    (H lam : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Positivity of the baseline intensity $\mu > 0$. -/
  mu_pos : 0 < μ
  /-- Subcriticality and regularity of the excitation kernel $\Phi$. -/
  hawkesKernel : IsHawkesKernel Φ
  /-- Filtration adaptedness of the counting process $H$. -/
  adapted_count : Adapted ℱ H
  /-- Predictability of the stochastic intensity $\lambda$. -/
  predictable_intensity : IsStronglyPredictable ℱ lam
  /-- Almost-sure initial condition $H_0 = 0$. -/
  zero_ae : H 0 =ᵐ[P] 0
  /-- Almost-sure simple right-continuous $\mathbb{N}$-valued counting sample paths. -/
  counting_paths_ae : ∀ᵐ ω ∂P, Monotone (fun t ↦ H t ω) ∧
    (∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ H s ω) (Set.Ici t) t) ∧
    (∀ t : ℝ≥0, ∃ n : ℕ, H t ω = (n : ℝ)) ∧
    (∀ s : ℝ≥0, 0 < s → processJump H s ω ≤ 1)
  /-- Almost-sure nonnegativity of $\lambda_t$. -/
  intensity_nonneg_ae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ lam t ω
  /-- Almost-sure local Lebesgue integrability of $r \mapsto \lambda_r(\omega)$ on $(0, t]$. -/
  integrableOn_intensity_ae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
    IntegrableOn (fun r : ℝ ↦ lam r.toNNReal ω) (Set.Ioc 0 (t : ℝ))
  /-- Self-exciting intensity $\lambda_t = \mu + \sum_{0 < s < t} \Phi(t - s)\Delta H_s$. -/
  intensity_self_exciting_ae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
    lam t ω = μ + ∑' s : Set.Ioo (0 : ℝ≥0) t, Φ ((t : ℝ) - (s.1 : ℝ)) * processJump H s.1 ω
  /-- Integrability of $H_t$ under $P$ for every $t \ge 0$. -/
  integrable_count : ∀ t : ℝ≥0, Integrable (H t) P
  /-- Integrability of $\int_{(s, t]} \lambda_r\,dr$ under $P$ for $s \le t$. -/
  integrable_setIntegral_intensity : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Integrable (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω) P
  /-- Compensator increment identity on $\mathcal{F}_s$-measurable events. -/
  setIntegral_sub_eq : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ s] A →
    ∫ ω in A, (H t ω - H s ω) ∂P =
      ∫ ω in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω) ∂P

@[simp, grind =] theorem isLinearHawkesProcess_iff {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {μ : ℝ} {Φ : ℝ → ℝ} {H lam : ℝ≥0 → Ω → ℝ} :
    IsLinearHawkesProcess P ℱ μ Φ H lam ↔
      0 < μ ∧ IsHawkesKernel Φ ∧ Adapted ℱ H ∧ IsStronglyPredictable ℱ lam ∧
      (H 0 =ᵐ[P] 0) ∧
      (∀ᵐ ω ∂P, Monotone (fun t ↦ H t ω) ∧
        (∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ H s ω) (Set.Ici t) t) ∧
        (∀ t : ℝ≥0, ∃ n : ℕ, H t ω = (n : ℝ)) ∧
        (∀ s : ℝ≥0, 0 < s → processJump H s ω ≤ 1)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ lam t ω) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ ↦ lam r.toNNReal ω) (Set.Ioc 0 (t : ℝ))) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P,
        lam t ω = μ + ∑' s : Set.Ioo (0 : ℝ≥0) t, Φ ((t : ℝ) - (s.1 : ℝ)) * processJump H s.1 ω) ∧
      (∀ t : ℝ≥0, Integrable (H t) P) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Integrable (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω) P) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ s] A →
        ∫ ω in A, (H t ω - H s ω) ∂P =
          ∫ ω in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω) ∂P) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

/-- Strong $\mathcal{F}_t$-measurability of $\omega \mapsto \int_{(s, t]} \lambda_r(\omega)\,dr$
for any strongly $\mathbb{F}$-predictable process $\lambda$. -/
theorem stronglyMeasurable_setIntegral_Ioc_sub_of_predictable {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m} {lam : ℝ≥0 → Ω → ℝ} (hlam : IsStronglyPredictable ℱ lam)
    (s t : ℝ≥0) :
    StronglyMeasurable[ℱ t]
      (fun ω : Ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω) := by
  have hprog := hlam.isStronglyProgressive t
  let _ : MeasurableSpace Ω := ℱ t
  let clamp : ℝ → Set.Iic t := fun r ↦ ⟨min r.toNNReal t, min_le_right _ _⟩
  have hclamp : Continuous clamp := (continuous_real_toNNReal.min continuous_const).subtype_mk _
  have hcomp : StronglyMeasurable
      (fun p : Ω × ℝ ↦
        (Set.Ioc (s : ℝ) (t : ℝ)).indicator (fun r ↦ lam (clamp r).1 p.1) p.2) := by
    have h1 := hprog.comp_measurable ((hclamp.measurable.comp measurable_snd).prodMk measurable_fst)
    convert h1.indicator
      (MeasurableSet.univ.prod (measurableSet_Ioc (a := (s : ℝ)) (b := t))) using 1
    ext ⟨ω, r⟩; by_cases hr : r ∈ Set.Ioc (s : ℝ) (t : ℝ) <;> simp [hr]
  have hint := StronglyMeasurable.integral_prod_right' (α := Ω) (β := ℝ) (E := ℝ)
    (ν := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))) hcomp
  have heq : (fun ω : Ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω) =
      fun ω : Ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ),
        (Set.Ioc (s : ℝ) (t : ℝ)).indicator (fun r : ℝ ↦ (lam (clamp r).1 ω : ℝ)) r := by
    funext ω; refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [Set.indicator_of_mem hr]; simp [clamp, Real.toNNReal_le_iff_le_coe.mpr hr.2]
  rw [heq]; exact hint

/-- Strong adaptedness of the integrated intensity $t \mapsto \int_{(0, t]} \lambda_r\,dr$. -/
theorem stronglyAdapted_setIntegral_Ioc_of_predictable {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m} {lam : ℝ≥0 → Ω → ℝ} (hlam : IsStronglyPredictable ℱ lam) :
    StronglyAdapted ℱ
      (fun (t : ℝ≥0) (ω : Ω) ↦ ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), lam r.toNNReal ω) :=
  fun t ↦ stronglyMeasurable_setIntegral_Ioc_sub_of_predictable hlam 0 t

/-- The compensated counting process $M_t := H_t - \int_{(0, t]} \lambda_r\,dr$ of a linear Hawkes
process is an $(\mathbb{F}, \mathbb{P})$-martingale. -/
theorem IsLinearHawkesProcess.martingale_compensated {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} [SigmaFiniteFiltration P ℱ] {μ : ℝ} {Φ : ℝ → ℝ}
    {H lam : ℝ≥0 → Ω → ℝ} (hH : IsLinearHawkesProcess P ℱ μ Φ H lam) :
    Martingale (fun (t : ℝ≥0) (ω : Ω) ↦
      H t ω - ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), lam r.toNNReal ω) ℱ P := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ H t ω - ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), lam r.toNNReal ω
  have hadap : StronglyAdapted ℱ M := hH.adapted_count.stronglyAdapted.sub
    (stronglyAdapted_setIntegral_Ioc_of_predictable hH.predictable_intensity)
  have hint : ∀ t : ℝ≥0, Integrable (M t) P := fun t ↦
    (hH.integrable_count t).sub (hH.integrable_setIntegral_intensity (zero_le : (0 : ℝ≥0) ≤ t))
  have hset : ∀ (s t : ℝ≥0), s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      ∫ ω in A, M s ω ∂P = ∫ ω in A, M t ω ∂P := by
    intro s t hst A hA
    have hint_diff : ∀ᵐ ω ∂P,
        (∫ r in Set.Ioc (0 : ℝ) (t : ℝ), lam r.toNNReal ω) -
          (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), lam r.toNNReal ω) =
          ∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω := by
      filter_upwards [hH.integrableOn_intensity_ae t] with ω hω
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
      have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
      rw [← Set.Ioc_union_Ioc_eq_Ioc hs0 hst',
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hω.mono_set (Set.Ioc_subset_Ioc_right hst'))
          (hω.mono_set (Set.Ioc_subset_Ioc_left hs0)), add_sub_cancel_left]
    have hae : ∀ᵐ ω ∂(P.restrict A),
        M t ω - M s ω = (H t ω - H s ω) - ∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω := by
      filter_upwards [ae_restrict_of_ae hint_diff] with ω hω; dsimp only [M]; linarith
    have hi1 : IntegrableOn (fun ω ↦ H t ω - H s ω) A P :=
      ((hH.integrable_count t).sub (hH.integrable_count s)).integrableOn
    have hi2 : IntegrableOn (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), lam r.toNNReal ω) A P :=
      (hH.integrable_setIntegral_intensity hst).integrableOn
    have hMdiff : ∫ ω in A, (M t ω - M s ω) ∂P = 0 := by
      rw [integral_congr_ae hae, integral_sub hi1 hi2, hH.setIntegral_sub_eq hst hA, sub_self]
    have h1 := integral_sub (μ := P.restrict A) (hint t).integrableOn (hint s).integrableOn
    change (∫ ω in A, (M t ω - M s ω) ∂P) = (∫ ω in A, M t ω ∂P) - ∫ ω in A, M s ω ∂P at h1
    linarith
  rw [martingale_iff]
  refine ⟨?_, submartingale_of_setIntegral_le hadap hint fun s t hst A hA ↦ (hset s t hst A hA).le⟩
  have hneg : Submartingale (-M) ℱ P :=
    submartingale_of_setIntegral_le hadap.neg (fun t ↦ (hint t).neg) fun s t hst A hA ↦ by
      simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]; exact (hset s t hst A hA).ge
  simpa using hneg.neg

/-- Expectation identity $\mathbb{E}[H_t] = \mathbb{E}[\int_{(0, t]} \lambda_r\,dr]$ for a linear
Hawkes process. -/
theorem IsLinearHawkesProcess.integral_count_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {μ : ℝ} {Φ : ℝ → ℝ}
    {H lam : ℝ≥0 → Ω → ℝ} (hH : IsLinearHawkesProcess P ℱ μ Φ H lam) (t : ℝ≥0) :
    ∫ ω, H t ω ∂P = ∫ ω, (∫ r in Set.Ioc (0 : ℝ) (t : ℝ), lam r.toNNReal ω) ∂P := by
  have h := hH.setIntegral_sub_eq (zero_le : (0 : ℝ≥0) ≤ t) (@MeasurableSet.univ Ω (ℱ 0))
  simp only [Measure.restrict_univ, NNReal.coe_zero] at h
  have hsub := integral_sub (hH.integrable_count t) (hH.integrable_count 0)
  change (∫ ω, (H t ω - H 0 ω) ∂P) = (∫ ω, H t ω ∂P) - ∫ ω, H 0 ω ∂P at hsub
  rw [hsub, integral_congr_ae hH.zero_ae, Pi.zero_def, integral_zero, sub_zero] at h
  exact h

/-! ### 2. Measurability and Predictability on Canonical Poisson Configurations -/

/-- Interchange of `tsum` and monotone `iSup` in $\mathbb{R}_{\ge 0}^\infty$. -/
lemma ennreal_tsum_iSup_of_monotone {α : Type*} {f : α → ℕ → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a)) : (∑' a, ⨆ n, f a n) = ⨆ n, ∑' a, f a n := by
  simp_rw [tsum_eq_iSup_sum, ENNReal.finsetSum_iSup_of_monotone hf]; exact iSup_comm

/-- Restricting a point-configuration `tsum` to `ω.pts ∩ A` via `A.indicator`. -/
lemma tsum_pts_inter {M₀ : Type*} [AddCommMonoid M₀] [TopologicalSpace M₀]
    (ω : ConfigX) (A : Set SpaceX) (f : SpaceX → M₀) :
    (∑' x : (ω.pts ∩ A : Set SpaceX), f x.1) = ∑' x : ω.pts, A.indicator f x.1 := by
  let inc : (ω.pts ∩ A : Set SpaceX) → ω.pts := fun x ↦ ⟨x.1, x.2.1⟩
  have hinj : Function.Injective inc := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : ω.pts → SpaceX) h)
  rw [← hinj.tsum_eq (f := fun x : ω.pts ↦ A.indicator f x.1)]
  · exact tsum_congr fun x ↦ (Set.indicator_of_mem x.2.2 f).symm
  · intro x hx
    by_cases hA : x.1 ∈ A
    · exact ⟨⟨x.1, x.2, hA⟩, rfl⟩
    · exact False.elim (hx (Set.indicator_of_notMem hA f))

/-- Expressing a `tsum` over `(ω.window A).pts` as an indicator `tsum` over `ω.pts`. -/
lemma tsum_pts_window {M₀ : Type*} [AddCommMonoid M₀] [TopologicalSpace M₀]
    (ω : ConfigX) (A : Set SpaceX) (f : SpaceX → M₀) :
    (∑' x : (ω.window A).pts, f x.1) = ∑' x : ω.pts, A.indicator f x.1 := by
  rw [← tsum_pts_inter ω A f]
  let e : (ω.window A).pts ≃ (ω.pts ∩ A : Set SpaceX) :=
    { toFun := fun x ↦ ⟨x.1, (PointConfig.pts_window A ω).subset x.2⟩
      invFun := fun y ↦ ⟨y.1, (PointConfig.pts_window A ω).superset y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact e.tsum_eq (fun y ↦ f y.1)

/-- Congruence of filtered `tsum`s over `ω₁.pts` and `ω₂.pts` when configurations agree on `P`. -/
lemma tsum_pts_congr_pred {M₀ : Type*} [AddCommMonoid M₀] [TopologicalSpace M₀]
    {P : SpaceX → Prop} [DecidablePred P] {ω₁ ω₂ : ConfigX}
    (hpts : ∀ z, P z → (z ∈ ω₁.pts ↔ z ∈ ω₂.pts)) (f₁ f₂ : SpaceX → M₀)
    (hf : ∀ z, P z → f₁ z = f₂ z) :
    (∑' x : ω₁.pts, if P x.1 then f₁ x.1 else 0) =
      ∑' x : ω₂.pts, if P x.1 then f₂ x.1 else 0 := by
  have hind : ∀ (ω : ConfigX) (f : SpaceX → M₀),
      (∑' x : ω.pts, if P x.1 then f x.1 else 0) =
        ∑' x : (ω.pts ∩ {z | P z} : Set SpaceX), f x.1 := fun ω f ↦ by
    rw [tsum_pts_inter]; refine tsum_congr fun x ↦ ?_
    by_cases hP : P x.1 <;> simp [hP]
  rw [hind ω₁ f₁, hind ω₂ f₂]
  let e : (ω₁.pts ∩ {z | P z} : Set SpaceX) ≃ (ω₂.pts ∩ {z | P z} : Set SpaceX) :=
    { toFun := fun x ↦ ⟨x.1, (hpts x.1 x.2.2).mp x.2.1, x.2.2⟩
      invFun := fun y ↦ ⟨y.1, (hpts y.1 y.2.2).mpr y.2.1, y.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← e.tsum_eq]; exact tsum_congr fun x ↦ hf x.1 x.2.2

/-- Rewriting a filtered `tsum` over `ω.pts` as a finite sum when `{x ∈ ω.pts | P x}.Finite`. -/
lemma tsum_pts_eq_sum_of_finite {M₀ : Type*} [AddCommMonoid M₀] [TopologicalSpace M₀]
    {ω : ConfigX} {P : SpaceX → Prop} [DecidablePred P] (hfin : {x ∈ ω.pts | P x}.Finite)
    (g : SpaceX → M₀) :
    (∑' x : ω.pts, if P x.1 then g x.1 else 0) = ∑ x ∈ hfin.toFinset, g x := by
  classical
  let Ssub : Finset ω.pts := hfin.toFinset.preimage Subtype.val Subtype.val_injective.injOn
  rw [tsum_eq_sum (s := Ssub) fun x hx ↦ by
    split_ifs with h
    · exact False.elim (hx (Finset.mem_preimage.mpr (hfin.mem_toFinset.mpr ⟨x.2, h⟩)))
    · rfl]
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_preimage.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (hfin.mem_toFinset.mp hy).1⟩, Finset.mem_preimage.mpr hy, rfl⟩)
    fun x hx ↦ ?_
  exact ite_eq_left_iff.mpr fun h ↦ absurd (hfin.mem_toFinset.mp (Finset.mem_preimage.mp hx)).2 h

/-- Joint measurability of `(a, ω) ↦ ∑' x : ω.pts, g ((a, ω), x.1)` for measurable
`g : (X × ConfigX) × SpaceX → ℝ≥0∞`. -/
lemma measurable_tsum_pts_prod {X : Type*} [MeasurableSpace X]
    {g : (X × ConfigX) × SpaceX → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × ConfigX ↦ ∑' x : p.2.pts, g (p, x.1) := by
  have hN : ∀ N : ℕ, Measurable fun p : X × ConfigX ↦
      ∑' x : (p.2.pts ∩ rectTM (N : ℝ≥0) (N : ℝ≥0) : Set SpaceX), g (p, x.1) := fun N ↦
    (measurable_tsum_window_prod (X := X × ConfigX) (isBounded_rectTM N N)
      (measurableSet_rectTM N N) hg).comp (measurable_id.prodMk measurable_snd)
  have heq : (fun p : X × ConfigX ↦ ∑' x : p.2.pts, g (p, x.1)) =
      fun p ↦ ⨆ N : ℕ,
        ∑' x : (p.2.pts ∩ rectTM (N : ℝ≥0) (N : ℝ≥0) : Set SpaceX), g (p, x.1) := by
    funext p
    have hstep : ∀ N : ℕ,
        (∑' x : (p.2.pts ∩ rectTM (N : ℝ≥0) (N : ℝ≥0) : Set SpaceX), g (p, x.1)) =
        ∑' x : p.2.pts, (rectTM (N : ℝ≥0) (N : ℝ≥0)).indicator (fun z ↦ g (p, z)) x.1 := fun N ↦
      tsum_pts_inter p.2 (rectTM (N : ℝ≥0) (N : ℝ≥0)) (fun z ↦ g (p, z))
    simp_rw [hstep]
    rw [← ennreal_tsum_iSup_of_monotone fun x N₁ N₂ hle ↦ by
      by_cases h1 : x.1 ∈ rectTM (N₁ : ℝ≥0) (N₁ : ℝ≥0)
      · have h2 : x.1 ∈ rectTM (N₂ : ℝ≥0) (N₂ : ℝ≥0) := by
          rw [mem_rectTM_iff] at h1 ⊢
          exact ⟨h1.1.trans (by exact_mod_cast hle), h1.2.trans (by exact_mod_cast hle)⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem h1]; exact zero_le]
    refine tsum_congr fun x ↦ le_antisymm ?_
      (iSup_le fun N ↦ Set.indicator_le_self _ _ _)
    let N₀ : ℕ := max ⌈(x.1.1 : ℝ)⌉₊ ⌈(x.1.2 : ℝ)⌉₊
    have hmem : x.1 ∈ rectTM (N₀ : ℝ≥0) (N₀ : ℝ≥0) := by
      rw [mem_rectTM_iff]
      exact ⟨NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))),
        NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))⟩
    exact le_iSup_of_le N₀ (by rw [Set.indicator_of_mem hmem])
  rw [heq]; exact Measurable.iSup hN

/-- Windowing onto $[0, t] \times \mathbb{R}_+$ is $\mathcal{F}_t^N$-measurable on `ConfigX`. -/
theorem measurable_window_Icc_natFiltration (t : ℝ≥0) :
    Measurable[natFiltration t]
      (PointConfig.window (Set.Icc 0 t ×ˢ Set.univ) : ConfigX → ConfigX) := by
  let m₀ : MeasurableSpace ConfigX := natFiltration t
  rw [@measurable_pointConfig_iff ConfigX SpaceX m₀ _ _]
  intro Λ hΛb hΛm
  let A : Set SpaceX := Λ ∩ (Set.Icc 0 t ×ˢ Set.univ)
  have hAm : MeasurableSet A := hΛm.inter (measurableSet_Icc.prod MeasurableSet.univ)
  have hmeas_N : @Measurable ConfigX ℝ≥0∞ m₀ _ (fun ω ↦ canonN ω A) :=
    measurable_canonN_apply_natFiltration hAm Set.inter_subset_right
  intro S _
  have hpre : (fun ω : ConfigX ↦ ((ω.window (Set.Icc 0 t ×ˢ Set.univ)).pts ∩ Λ).ncard) ⁻¹' S =
      (fun ω : ConfigX ↦ canonN ω A) ⁻¹' (((↑) : ℕ → ℝ≥0∞) '' S) := by
    ext ω
    have hpts : (ω.window (Set.Icc 0 t ×ˢ Set.univ)).pts ∩ Λ = ω.pts ∩ A := by
      ext x; simp [PointConfig.pts_window, A]; tauto
    have hfin : (ω.pts ∩ A).Finite := (ω.finite_inter hΛb).subset fun x hx ↦ ⟨hx.1, hx.2.1⟩
    have hN : canonN ω A = (((ω.pts ∩ A).ncard : ℕ) : ℝ≥0∞) := by
      rw [canonN_def, ω.toMeasure_apply hAm, hfin.encard_eq_coe_toFinset_card,
        ENat.toENNReal_coe, ← Set.ncard_eq_toFinset_card _ hfin]
    simp only [Set.mem_preimage]; rw [hpts, hN]; simp
  rw [hpre]; exact hmeas_N (((Set.to_countable S).image _).measurableSet)

/-- Predictable measurability of strict-past windowing `(t, ω) ↦ (t, ω.window (Iio t ×ˢ univ))`.
-/
lemma measurable_predictable_window_Iio
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ConfigX)}
    (hwin_meas : ∀ q : ℝ≥0, Measurable[ℱ q]
      (PointConfig.window (Set.Icc 0 q ×ˢ Set.univ) : ConfigX → ConfigX)) :
    @Measurable (ℝ≥0 × ConfigX) (ℝ≥0 × ConfigX) ℱ.predictable Prod.instMeasurableSpace
      (fun p ↦ (p.1, p.2.window (Set.Iio p.1 ×ˢ Set.univ))) := by
  let mP : MeasurableSpace (ℝ≥0 × ConfigX) := ℱ.predictable
  refine @Measurable.prodMk (ℝ≥0 × ConfigX) mP ℝ≥0 ConfigX _ _ _ _
    (Filtration.measurable_fst_predictable ℱ) ?_
  rw [@measurable_pointConfig_iff (ℝ≥0 × ConfigX) SpaceX mP _ _]
  intro Λ hΛb hΛm
  let g : ℕ → ℝ≥0 × ConfigX → ℕ := fun n p ↦
    if p.1 = 0 then 0
    else
      let q : ℝ≥0 := ((⌈(p.1 : ℝ) * (2 : ℝ) ^ n⌉₊ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
      ((p.2.window (Set.Icc 0 q ×ˢ Set.univ)).pts ∩ Λ).ncard
  have hg_meas : ∀ n : ℕ, @Measurable (ℝ≥0 × ConfigX) ℕ mP _ (g n) := by
    intro n S _
    have hdecomp : g n ⁻¹' S = ({0} ×ˢ {ω : ConfigX | (0 : ℕ) ∈ S}) ∪
        ⋃ k : ℕ, (Set.Ioc ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ×ˢ
          {ω : ConfigX | ((ω.window (Set.Icc 0 ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ×ˢ Set.univ)).pts ∩
            Λ).ncard ∈ S}) := by
      ext ⟨t, ω⟩
      by_cases ht0 : t = 0
      · subst ht0
        simp only [g, ↓reduceIte, Set.mem_preimage, Set.mem_union, Set.mem_prod,
          Set.mem_singleton_iff, mem_ofPred, true_and, Set.mem_iUnion]
        refine ⟨Or.inl, ?_⟩
        rintro (h | ⟨_, ⟨hk1, _⟩, _⟩)
        · exact h
        · exact False.elim ((not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ _)) hk1)
      · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
        let c : ℕ := ⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊
        have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr (by positivity)
        let k₀ : ℕ := c - 1
        have hck : (k₀ : ℝ) + 1 = (c : ℝ) := by exact_mod_cast Nat.sub_add_cancel hc_pos
        have ht_mem : t ∈ Set.Ioc ((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n)
            (((k₀ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
          rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]; push_cast
          rw [div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity), hck]
          have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (t : ℝ) * (2 : ℝ) ^ n)
          change (c : ℝ) < (t : ℝ) * (2 : ℝ) ^ n + 1 at hlt
          exact ⟨by linarith, Nat.le_ceil _⟩
        simp only [g, ht0, ↓reduceIte, Set.mem_preimage, Set.mem_union, Set.mem_prod,
          Set.mem_singleton_iff, false_and, Set.mem_iUnion, false_or]
        refine ⟨fun hS ↦ ⟨k₀, ht_mem, hS⟩, ?_⟩
        rintro ⟨k, hk_mem, hS⟩
        have hkeq : k = k₀ := by
          rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe] at hk_mem; push_cast at hk_mem
          rw [div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)] at hk_mem
          have hceil : c = k + 1 := le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hk_mem.2))
            (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr hk_mem.1))
          omega
        subst hkeq; exact hS
    rw [hdecomp]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k ↦ ?_)
    · refine measurableSet_predictable_singleton_bot_prod ?_
      by_cases h0S : (0 : ℕ) ∈ S <;> simp [h0S]
    · let q : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
      have hncard : Measurable[ℱ q]
          (fun ω : ConfigX ↦ ((ω.window (Set.Icc 0 q ×ˢ Set.univ)).pts ∩ Λ).ncard) :=
        (measurable_ncard_inter_of_isBounded hΛb hΛm).comp (hwin_meas q)
      exact measurableSet_predictable_Ioc_prod q (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)
        (hncard trivial)
  let _ : MeasurableSpace (ℝ≥0 × ConfigX) := mP
  refine measurable_of_tendsto_metrizable hg_meas ?_
  rw [tendsto_pi_nhds]; rintro ⟨t, ω⟩
  refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
  by_cases ht0 : t = 0
  · subst ht0; exact Filter.Eventually.of_forall fun _ ↦ by simp [g, PointConfig.pts_window]
  · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    have hfin : (ω.pts ∩ Λ).Finite := ω.finite_inter hΛb
    let Flt : Finset SpaceX := hfin.toFinset.filter (fun x ↦ x.1 < t)
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Flt, (x.1 : ℝ) ≤ (t : ℝ) - δ := by
      by_cases hne : Flt.Nonempty
      · let mval : ℝ≥0 := Flt.sup' hne Prod.fst
        have hm_lt : mval < t := (Finset.sup'_lt_iff hne).mpr fun _ hx ↦
          (Finset.mem_filter.mp hx).2
        refine ⟨(t : ℝ) - (mval : ℝ), sub_pos.mpr (NNReal.coe_lt_coe.mpr hm_lt), fun x hx ↦ ?_⟩
        linarith [NNReal.coe_le_coe.mpr (Finset.le_sup' Prod.fst hx)]
      · exact ⟨(t : ℝ) / 2, by positivity, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h2n_gt : 1 / δ < (2 : ℝ) ^ n := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      linarith
    have hstep_lt : 1 / (2 : ℝ) ^ n < δ := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hδ_pos] at h2n_gt; linarith
    dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    let c : ℕ := ⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊
    have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr (by positivity)
    let q : ℝ≥0 := ((c - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hq_eq : (q : ℝ) = ((c : ℝ) - 1) / (2 : ℝ) ^ n := by
      simp [q, NNReal.coe_sub (Nat.one_le_cast.mpr hc_pos)]
    have hq_lt : q < t := by
      rw [← NNReal.coe_lt_coe, hq_eq, div_lt_iff₀ (by positivity)]
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (t : ℝ) * (2 : ℝ) ^ n)
      change (c : ℝ) < (t : ℝ) * (2 : ℝ) ^ n + 1 at hlt; linarith
    have hq_gt : (t : ℝ) - δ < (q : ℝ) := by
      rw [hq_eq, sub_div]
      have hge : (t : ℝ) ≤ (c : ℝ) / (2 : ℝ) ^ n :=
        (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
      linarith
    congr 1; ext x
    simp only [PointConfig.pts_window, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, zero_le,
      true_and, Set.mem_univ, and_true, Set.mem_Iio]
    refine ⟨fun ⟨⟨hxω, hxq⟩, hxΛ⟩ ↦ ⟨⟨hxω, hxq.trans_lt hq_lt⟩, hxΛ⟩,
      fun ⟨⟨hxω, hxt⟩, hxΛ⟩ ↦ ⟨⟨hxω, ?_⟩, hxΛ⟩⟩
    exact NNReal.coe_le_coe.mp ((hδ x (Finset.mem_filter.mpr
      ⟨hfin.mem_toFinset.mpr ⟨hxω, hxΛ⟩, hxt⟩)).trans hq_gt.le)

/-- Any jointly Borel-measurable process on `ConfigX` whose value at time $t$ depends only on
$\omega.\mathrm{window}((-\infty, t) \times \mathbb{R}_+)$ is strongly predictable with respect to
`natFiltration`. -/
theorem isStronglyPredictable_of_window_Iio {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {u : ℝ≥0 → ConfigX → E} (hum : Measurable (Function.uncurry u))
    (hwin : ∀ (t : ℝ≥0) (ω : ConfigX), u t (ω.window (Set.Iio t ×ˢ Set.univ)) = u t ω) :
    IsStronglyPredictable natFiltration u := by
  have heq : Function.uncurry u = (Function.uncurry u) ∘
      (fun p : ℝ≥0 × ConfigX ↦ (p.1, p.2.window (Set.Iio p.1 ×ˢ Set.univ))) := by
    funext ⟨t, ω⟩; simp [hwin t ω]
  rw [IsStronglyPredictable, heq]
  exact (hum.comp (measurable_predictable_window_Iio
    measurable_window_Icc_natFiltration)).stronglyMeasurable

/-- Under `poissonP`, almost every configuration has distinct event times (`InjOn Prod.fst`). -/
theorem ae_poissonP_distinct_fst : ∀ᵐ ω ∂poissonP, Set.InjOn Prod.fst ω.pts := by
  have hdiag : MeasurableSet {q : SpaceX × SpaceX | q.1.1 = q.2.1} :=
    isClosed_eq (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd) |>.measurableSet
  let F : SpaceX × ConfigX → ℝ≥0∞ := fun p ↦ ∑' y : p.2.pts, if p.1.1 = y.1.1 then 1 else 0
  have hFm : Measurable F := measurable_tsum_pts_prod (Measurable.ite
    (hdiag.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    measurable_const measurable_const)
  have hmecke := lintegral_tsum_erasePt_poissonConfigMeasure (1 : ℝ≥0) lebesgueX (F := F) hFm
  simp only [ENNReal.coe_one, one_mul, ← poissonP_def] at hmecke
  have hrhs : (∫⁻ x : SpaceX, (∫⁻ ω, F (x, ω) ∂poissonP) ∂lebesgueX) = 0 := by
    have hinner : ∀ x : SpaceX, (∫⁻ ω, F (x, ω) ∂poissonP) = 0 := fun x ↦ by
      have hx_set : MeasurableSet {y : SpaceX | x.1 = y.1} :=
        isClosed_eq continuous_const continuous_fst |>.measurableSet
      have hm2 := lintegral_tsum_erasePt_poissonConfigMeasure (1 : ℝ≥0) lebesgueX
        (F := fun q : SpaceX × ConfigX ↦ if x.1 = q.1.1 then (1 : ℝ≥0∞) else 0)
        (Measurable.ite (hx_set.preimage measurable_fst) measurable_const measurable_const)
      simp only [ENNReal.coe_one, one_mul, ← poissonP_def] at hm2
      dsimp only [F]; rw [hm2]
      simp_rw [show ∀ q : SpaceX, (∫⁻ _ : ConfigX, (if x.1 = q.1 then (1 : ℝ≥0∞) else 0)
        ∂poissonP) = if x.1 = q.1 then 1 else 0 from fun _ ↦ by simp]
      rw [lebesgueX_def, lintegral_prod _
        (Measurable.ite hx_set measurable_const measurable_const).aemeasurable]
      simp_rw [show ∀ s : ℝ≥0, (∫⁻ _ : ℝ≥0, (if x.1 = s then (1 : ℝ≥0∞) else 0) ∂nnvolume) =
        Set.indicator {x.1} (fun _ ↦ nnvolume Set.univ) s from fun s ↦ by
          by_cases hxs : x.1 = s <;> simp [hxs]]
      rw [lintegral_indicator (measurableSet_singleton x.1), lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, measure_singleton, mul_zero]
    simp [hinner]
  rw [hrhs] at hmecke
  have htot_m : Measurable fun ω : ConfigX ↦ ∑' x : ω.pts, F (x.1, ω.erasePt x.1) :=
    (measurable_tsum_pts_prod (X := Unit) (hFm.comp (measurable_snd.prodMk
      (measurable_erasePt_pair.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  filter_upwards [(lintegral_eq_zero_iff htot_m).mp hmecke] with ω hω x₁ hx₁ x₂ hx₂ hfst
  by_contra hne
  have hx₂' : x₂ ∈ (ω.erasePt x₁).pts := by
    rw [PointConfig.pts_erasePt, Set.mem_sdiff, Set.mem_singleton_iff]; exact ⟨hx₂, Ne.symm hne⟩
  have h1 : (1 : ℝ≥0∞) ≤ F (x₁, ω.erasePt x₁) :=
    le_trans (by simp [hfst])
      (le_tsum (fun y : (ω.erasePt x₁).pts ↦ if x₁.1 = y.1.1 then (1 : ℝ≥0∞) else 0) ⟨x₂, hx₂'⟩)
  have h2 : F (x₁, ω.erasePt x₁) ≤ ∑' x : ω.pts, F (x.1, ω.erasePt x.1) :=
    le_tsum (fun x : ω.pts ↦ F (x.1, ω.erasePt x.1)) ⟨x₁, hx₁⟩
  exact one_ne_zero (le_antisymm (hω ▸ h1.trans h2) zero_le)

/-- Equivalence between `(θ : ℝ≥0∞) ≤ L` and `(θ : ℝ) ≤ L.toReal` when `L ≠ ⊤`. -/
lemma coe_le_iff_coe_le_toReal {θ : ℝ≥0} {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    (θ : ℝ≥0∞) ≤ L ↔ (θ : ℝ) ≤ L.toReal := by
  conv_lhs => rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hL]
  exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg

end Papers.arxiv_2209_01972
