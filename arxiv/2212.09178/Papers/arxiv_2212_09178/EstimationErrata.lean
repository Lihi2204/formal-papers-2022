module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09178.EstimationAndDRO

import Mathlib.Probability.UniformOn

/-!
# Heteroskedastic Counterexamples for SVR Estimation (Erratum 4)

Formalizes the finite-support heteroskedastic counterexamples to the unconditioned statements of
Property 4.1 (`\label{svr estimation eq}`, Eqs. `(4.15)–(4.17)`) and Lemma 4.7 (`\label{lemma}`,
Eqs. `(4.19)–(4.20)`) in Section 4.3 of Anton Malandii and Stan Uryasev, *Support Vector Regression:
Risk Quadrangle Framework* (`arXiv:2212.09178v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09178.errata_4_heteroskedastic_counterexample`: exhibits explicit finite
  heteroskedastic distributions showing that without residual independence `X ⟂ᵢ Z*`, an
  unregularized linear SVR minimizer can satisfy conditional Vapnik optimality while missing
  conditional CVaR-norm quantile statistics on sets of positive probability, and can fail
  Lemma 4.7's intersection claim even when `0 ∈ S_mean(Z*)`.

See `Papers/arxiv_2212_09178/README.md` (`## Formalization Notes`) for mathematical discussion
and sharp homoskedastic repairs.
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace

section HeteroskedasticCounterexamples

private lemma map_prob {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr ‹_›

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma uniformOn_map_prob {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    IsProbabilityMeasure ((uniformOn (univ : Set (Fin m))).map y) :=
  map_prob (measurable_of_finite y).aemeasurable

private lemma condDistrib_singleton_eq_of_measureReal_pos {E : Type*}
    [Finite Ω] [MeasurableSingletonClass Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → ℝ)
    (x₀ : E) (ν : Measure ℝ) [IsFiniteMeasure ν] (hx₀_pos : 0 < (P.map X).real {x₀})
    (hspec : ∀ s : Set ℝ, MeasurableSet s →
      (P.map X).real {x₀} * ν.real s = P.real {ω | X ω = x₀ ∧ Y ω ∈ s}) :
    condDistrib Y X P x₀ = ν := by
  have hX := measurable_of_finite X; have hY := measurable_of_finite Y
  have _ := map_prob (P := P) hX.aemeasurable
  refine Measure.ext fun s hs ↦ ?_
  have heval := congrArg (fun m : Measure (E × ℝ) ↦ m ({x₀} ×ˢ s))
    (compProd_map_condDistrib (μ := P) hX.aemeasurable hY.aemeasurable)
  rw [Measure.compProd_apply_prod (measurableSet_singleton x₀) hs, lintegral_singleton _ x₀,
    mul_comm ((condDistrib Y X P x₀) s),
    Measure.map_apply (hX.prodMk hY) ((measurableSet_singleton x₀).prod hs),
    show (fun ω ↦ (X ω, Y ω)) ⁻¹' ({x₀} ×ˢ s) = {ω | X ω = x₀ ∧ Y ω ∈ s} by ext; simp] at heval
  have hspec_enn : (P.map X) {x₀} * ν s = P {ω | X ω = x₀ ∧ Y ω ∈ s} := by
    simpa [Measure.real, ENNReal.ofReal_mul measureReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal (hspec s hs)
  exact (ENNReal.mul_right_inj (fun h0 ↦ by simp [Measure.real, h0] at hx₀_pos)
    (measure_ne_top _ {x₀})).mp (heval.trans hspec_enn.symm)

private lemma ae_of_measureReal_singleton_pos {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {x₀ : E} {Q : E → Prop}
    (hx₀ : 0 < μ.real {x₀}) (hQ : ∀ᵐ x ∂μ, Q x) : Q x₀ := by
  by_contra hnot
  have hle : μ {x₀} ≤ μ {x | ¬ Q x} := measure_mono fun x hx ↦ by rwa [mem_singleton_iff.mp hx]
  simp [Measure.real, nonpos_iff_eq_zero.mp (hle.trans (ae_iff.mp hQ).le)] at hx₀

private lemma uniformOn_map_real_card {m : ℕ} (y : Fin m → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) {p : Fin m → Prop} [DecidablePred p] (hp : ∀ j, y j ∈ s ↔ p j)
    (k : ℕ) (hk : (Finset.univ.filter p).card = k) :
    ((uniformOn (univ : Set (Fin m))).map y).real s = (k : ℝ) / m := by
  rw [map_measureReal_apply_of_aemeasurable (measurable_of_finite y).aemeasurable hs,
    show y ⁻¹' s = ((Finset.univ.filter p : Finset (Fin m)) : Set (Fin m)) from by ext; simp [hp],
    Finset.uniformOn_univ_real_finset, Fintype.card_fin, hk]

private lemma map_uniformOn_half_Iio {m : ℕ} (yZ : Fin m → ℤ) (tZ : ℤ) (t : ℝ)
    (ht : (tZ : ℝ) / 2 = t) (k : ℕ)
    (hk : (Finset.univ.filter fun j : Fin m ↦ yZ j < tZ).card = k) :
    ((uniformOn (univ : Set (Fin m))).map (fun j ↦ (yZ j : ℝ) / 2)).real (Iio t) =
      (k : ℝ) / m :=
  ht ▸ uniformOn_map_real_card _ measurableSet_Iio (fun j ↦ by
    rw [mem_Iio, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), Int.cast_lt]) k hk

private lemma map_uniformOn_half_Iic {m : ℕ} (yZ : Fin m → ℤ) (tZ : ℤ) (t : ℝ)
    (ht : (tZ : ℝ) / 2 = t) (k : ℕ)
    (hk : (Finset.univ.filter fun j : Fin m ↦ yZ j ≤ tZ).card = k) :
    ((uniformOn (univ : Set (Fin m))).map (fun j ↦ (yZ j : ℝ) / 2)).real (Iic t) =
      (k : ℝ) / m :=
  ht ▸ uniformOn_map_real_card _ measurableSet_Iic (fun j ↦ by
    rw [mem_Iic, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), Int.cast_le]) k hk

private lemma quantileInterval_half {m : ℕ} [NeZero m] (yZ : Fin m → ℤ) (tZ : ℤ) (t : ℝ)
    (ht : (tZ : ℝ) / 2 = t) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (k₁ k₂ : ℕ)
    (hk₁ : (Finset.univ.filter fun j : Fin m ↦ yZ j < tZ).card = k₁)
    (hk₂ : (Finset.univ.filter fun j : Fin m ↦ yZ j ≤ tZ).card = k₂)
    (hle : (k₁ : ℝ) / m ≤ β ∧ β ≤ (k₂ : ℝ) / m) :
    t ∈ rvQuantileInterval
      ((uniformOn (univ : Set (Fin m))).map (fun j ↦ (yZ j : ℝ) / 2)) β id := by
  have _ := uniformOn_map_prob (fun j : Fin m ↦ (yZ j : ℝ) / 2)
  rwa [rvQuantileInterval_def, Measure.map_id,
    mem_erealQuantileInterval_iff_measureReal hβ, cdf_eq_real,
    map_uniformOn_half_Iio yZ tZ t ht k₁ hk₁, map_uniformOn_half_Iic yZ tZ t ht k₂ hk₂]

private lemma card_filter_eq_of_sum_eight {p : Fin 8 → Prop} [DecidablePred p] {k : ℕ}
    (h : (((((((if p 0 then (1 : ℕ) else 0) + if p 1 then 1 else 0) + if p 2 then 1 else 0) +
      if p 3 then 1 else 0) + if p 4 then 1 else 0) + if p 5 then 1 else 0) +
      if p 6 then 1 else 0) + (if p 7 then 1 else 0) = k) :
    (Finset.univ.filter p).card = k := by
  rwa [Finset.card_filter, Fin.sum_univ_eight]

private lemma card_filter_eq_of_sum_three {p : Fin 3 → Prop} [DecidablePred p] {k : ℕ}
    (h : ((if p 0 then (1 : ℕ) else 0) + if p 1 then 1 else 0) + (if p 2 then 1 else 0) = k) :
    (Finset.univ.filter p).card = k := by
  rwa [Finset.card_filter, Fin.sum_univ_three]

private lemma memLp_id_map_uniformOn {m : ℕ} (y : Fin m → ℝ) :
    MemLp (id : ℝ → ℝ) 2 ((uniformOn (univ : Set (Fin m))).map y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_of_finite y).aemeasurable).mpr
    (MemLp.of_bound (measurable_of_finite y).aestronglyMeasurable (∑ j : Fin m, |y j|)
      (Eventually.of_forall fun i ↦ by
        simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs] using
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i)))

private lemma cond_vapnik_of_eq_map_uniformOn {m : ℕ} [NeZero m]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {y : Fin m → ℝ}
    (h : μ = (uniformOn (univ : Set (Fin m))).map y) {ε : ℝ}
    (hmin : IsMinOn (fun c : ℝ ↦ ∫ t, vapnikLoss ε (t - c) ∂
      ((uniformOn (univ : Set (Fin m))).map y)) univ 0) :
    IsMinOn (fun c : ℝ ↦ ∫ t, vapnikLoss ε (t - c) ∂μ) univ 0 ∧
      ∃ h2 : MemLp (id : ℝ → ℝ) 2 μ, (0 : ℝ) ∈ vapnikStatistic μ ε (h2.toLp id) := by
  subst h; have _ := uniformOn_map_prob y; have h2 := memLp_id_map_uniformOn y
  refine ⟨hmin, h2, ?_⟩
  rw [mem_vapnikStatistic_iff, mem_quadrangleStatistic_iff, quadrangleDeviationOfError_apply]
  have hval : ∀ t : ℝ, vapnikError _ ε (h2.toLp id - Lp.const 2 _ t) =
      ((∫ z, vapnikLoss ε (z - t) ∂_ : ℝ) : EReal) := fun t ↦ by
    rw [vapnikError_apply, vapnikErrorReal_apply]; congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h2.toLp id) (Lp.const 2 _ t), h2.coeFn_toLp,
      Lp.coeFn_const (p := 2) (μ := (uniformOn (univ : Set (Fin m))).map y) (c := t)]
      with z hz1 hz2 hz3
    simp only [Pi.sub_apply] at hz1 hz3; rw [hz1, hz2, hz3]; rfl
  rw [hval 0]
  exact le_antisymm
    (le_iInf fun t ↦ (hval t).symm ▸ EReal.coe_le_coe_iff.mpr (hmin (mem_univ t)))
    ((iInf_le _ 0).trans_eq (hval 0))

private lemma condDistrib_two_fiber_uniformOn {a b : ℕ} [NeZero a] [NeZero b]
    (X : Fin (a + b) → EuclideanSpace ℝ (Fin 1)) (Y : Fin (a + b) → ℝ)
    (e₀ : EuclideanSpace ℝ (Fin 1)) (he₀ : e₀ ≠ 0) (y₀ : Fin a → ℝ) (y₁ : Fin b → ℝ)
    (hX0 : ∀ j : Fin a, X (Fin.castAdd b j) = 0) (hX1 : ∀ j : Fin b, X (Fin.natAdd a j) = e₀)
    (hY0 : ∀ j : Fin a, Y (Fin.castAdd b j) = y₀ j)
    (hY1 : ∀ j : Fin b, Y (Fin.natAdd a j) = y₁ j) :
    let P : Measure (Fin (a + b)) := uniformOn (univ : Set (Fin (a + b)))
    (P.map X).real {0} = (a : ℝ) / (a + b) ∧ (P.map X).real {e₀} = (b : ℝ) / (a + b) ∧
    (∀ᵐ x ∂(P.map X), x = 0 ∨ x = e₀) ∧
    condDistrib Y X P 0 = (uniformOn (univ : Set (Fin a))).map y₀ ∧
    condDistrib Y X P e₀ = (uniformOn (univ : Set (Fin b))).map y₁ := by
  classical
  intro P; have hX_meas : Measurable X := measurable_of_finite X
  have hab_pos : (0 : ℝ) < a + b :=
    add_pos (Nat.cast_pos.mpr (NeZero.pos a)) (Nat.cast_pos.mpr (NeZero.pos b))
  have hfilt : ∀ (x₀ : EuclideanSpace ℝ (Fin 1)) (s : Set ℝ), P.real {ω | X ω = x₀ ∧ Y ω ∈ s} =
      ((∑ j : Fin a, if 0 = x₀ ∧ y₀ j ∈ s then (1 : ℝ) else 0) +
        ∑ j : Fin b, if e₀ = x₀ ∧ y₁ j ∈ s then (1 : ℝ) else 0) / (a + b) := fun x₀ s ↦ by
    rw [show {ω : Fin (a + b) | X ω = x₀ ∧ Y ω ∈ s} =
        ((Finset.univ.filter fun ω : Fin (a + b) ↦ X ω = x₀ ∧ Y ω ∈ s :
          Finset (Fin (a + b))) : Set (Fin (a + b))) from by ext; simp,
      Finset.uniformOn_univ_real_finset, Fintype.card_fin, Finset.card_filter,
      Nat.cast_sum, Fin.sum_univ_add, Nat.cast_add]
    exact congrArg (· / ((a : ℝ) + b)) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ by rw [hX0, hY0]; split_ifs <;> norm_num)
      (Finset.sum_congr rfl fun j _ ↦ by rw [hX1, hY1]; split_ifs <;> norm_num))
  have hPX : ∀ x₀, (P.map X).real {x₀} = P.real {ω | X ω = x₀ ∧ Y ω ∈ (univ : Set ℝ)} :=
    fun x₀ ↦ by
      rw [map_measureReal_apply_of_aemeasurable hX_meas.aemeasurable (measurableSet_singleton x₀)]
      congr 1; ext; simp
  have hPX0 : (P.map X).real {0} = (a : ℝ) / (a + b) := by rw [hPX, hfilt]; simp [he₀]
  have hPX1 : (P.map X).real {e₀} = (b : ℝ) / (a + b) := by rw [hPX, hfilt]; simp [he₀.symm]
  have hae : ∀ᵐ x ∂(P.map X), x = 0 ∨ x = e₀ :=
    (ae_map_iff hX_meas.aemeasurable ((measurableSet_singleton 0).union
      (measurableSet_singleton e₀))).mpr (Eventually.of_forall fun i ↦ by
      rcases lt_or_ge i.val a with hi | hi
      · rw [show i = Fin.castAdd b ⟨i.val, hi⟩ from Fin.ext rfl, hX0]; simp
      · rw [show i = Fin.natAdd a ⟨i.val - a, by omega⟩ from
          Fin.ext (by simp [Nat.add_sub_cancel' hi]), hX1]; simp)
  have _ := uniformOn_map_prob y₀; have _ := uniformOn_map_prob y₁
  have hcond_aux : ∀ {c : ℕ} [NeZero c] {x₀} {y : Fin c → ℝ},
      (P.map X).real {x₀} = (c : ℝ) / (a + b) →
      (∀ s : Set ℝ, P.real {ω | X ω = x₀ ∧ Y ω ∈ s} =
        (∑ j : Fin c, if y j ∈ s then (1 : ℝ) else 0) / (a + b)) →
      condDistrib Y X P x₀ = (uniformOn (univ : Set (Fin c))).map y := fun {c} _ {x₀} {y} hPx hPr ↦
    condDistrib_singleton_eq_of_measureReal_pos P X Y x₀ _
      (by rw [hPx]; exact div_pos (Nat.cast_pos.mpr (NeZero.pos c)) hab_pos) fun s hs ↦ by
      have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
      rw [hPx, uniformOn_map_real_card y hs (fun _ ↦ Iff.rfl) _ rfl, Finset.card_filter,
        Nat.cast_sum, hPr s]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      field_simp [hc0]
  exact ⟨hPX0, hPX1, hae, hcond_aux hPX0 fun s ↦ by rw [hfilt 0 s]; simp [he₀],
    hcond_aux hPX1 fun s ↦ by rw [hfilt e₀ s]; simp [he₀.symm]⟩

private lemma cvarNormStatistic_zero_fin3_int (yZ : Fin 3 → ℤ)
    (h1 : (Finset.univ.filter fun j : Fin 3 ↦ yZ j < 0).card = 1)
    (h2 : (Finset.univ.filter fun j : Fin 3 ↦ yZ j ≤ 0).card = 2) :
    cvarNormStatistic
      ((uniformOn (univ : Set (Fin 3))).map (fun j ↦ (yZ j : ℝ))) 0 id = {0} := by
  let μ := (uniformOn (univ : Set (Fin 3))).map (fun j ↦ (yZ j : ℝ))
  have _ := uniformOn_map_prob (fun j ↦ (yZ j : ℝ))
  have hlo := uniformOn_map_real_card _ measurableSet_Iio (fun _ ↦ Int.cast_lt_zero) 1 h1
  have hhi := uniformOn_map_real_card _ measurableSet_Iic (fun _ ↦ Int.cast_nonpos) 2 h2
  have hq : erealQuantileInterval μ (1 / 2) = {0} := by
    ext x; rw [mem_erealQuantileInterval_iff_measureReal ⟨by norm_num, by norm_num⟩,
      mem_singleton_iff, cdf_eq_real]
    refine ⟨fun ⟨_, _⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨by linarith, by linarith⟩⟩
    rcases lt_trichotomy x 0 with hx | rfl | hx <;>
      first | rfl | linarith [measureReal_mono (μ := μ) (Iic_subset_Iio.mpr hx)]
  rw [cvarNormStatistic_def, rvQuantileInterval_def, rvQuantileInterval_def, Measure.map_id,
    show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, hq]
  ext x; simp only [mem_quantileSetScale_iff, mem_quantileSetAdd_iff, mem_singleton_iff]
  exact ⟨by rintro ⟨_, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩; norm_num,
    by rintro rfl; exact ⟨0, ⟨0, rfl, 0, rfl, by norm_num⟩, by norm_num⟩⟩

private lemma isMinOn_vapnikLoss_zero_of_cvarStat_zero {m : ℕ} [NeZero m] (y : Fin m → ℝ)
    (hstat : (0 : ℝ) ∈ cvarNormStatistic ((uniformOn (univ : Set (Fin m))).map y) 0 id) :
    IsMinOn (fun c : ℝ ↦ ∫ t, vapnikLoss 0 (t - c) ∂((uniformOn (univ : Set (Fin m))).map y))
      univ 0 := by
  let ν := (uniformOn (univ : Set (Fin m))).map y; have _ := uniformOn_map_prob y
  have hm := (isMinOn_cvarNorm_sub_iff_mem_cvarNormStatistic ν ⟨le_rfl, zero_lt_one⟩
    ((memLp_id_map_uniformOn y).integrable one_le_two)).mpr hstat
  have heq : ∀ d : ℝ, cvarNorm ν 0 (fun t : ℝ ↦ id t - d) = ∫ t, vapnikLoss 0 (t - d) ∂ν :=
    fun d ↦ by
      rw [cvarNorm_zero_eq_integral_abs (show Integrable (fun t : ℝ ↦ id t - d) ν from
        ((memLp_id_map_uniformOn y).integrable one_le_two).sub (integrable_const d))]
      simp [vapnikLoss_apply]
  exact fun c _ ↦ by simpa only [heq] using hm (mem_univ c)

private lemma sum_mul_abs_le_cvarNorm_uniformOn {m : ℕ} [NeZero m] {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (Z : Fin m → ℝ) {q : Fin m → ℝ}
    (hq_sum : ∑ i : Fin m, q i = 1 - α) (hq_bnd : ∀ i : Fin m, 0 ≤ q i ∧ q i ≤ (m : ℝ)⁻¹) :
    ∑ i : Fin m, q i * |Z i| ≤ cvarNorm (uniformOn (univ : Set (Fin m))) α Z := by
  let P : Measure (Fin m) := uniformOn (univ : Set (Fin m))
  obtain ⟨ε, _, _, heq⟩ :=
    exists_nonneg_vapnikErrorReal_add_mul_eq_cvarNorm P hα Integrable.of_finite
  have hvap : vapnikErrorReal P ε Z = (m : ℝ)⁻¹ * ∑ i : Fin m, max (|Z i| - ε) 0 := by
    rw [vapnikErrorReal_apply, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin,
      smul_eq_mul]; simp only [vapnikLoss_apply]
  have h1 : ∑ i : Fin m, q i * |Z i| - (1 - α) * ε = ∑ i : Fin m, q i * (|Z i| - ε) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum]
  have h2 : ∑ i : Fin m, q i * (|Z i| - ε) ≤ ∑ i : Fin m, (m : ℝ)⁻¹ * max (|Z i| - ε) 0 :=
    Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (le_max_left _ _) (hq_bnd i).1).trans
      (mul_le_mul_of_nonneg_right (hq_bnd i).2 (le_max_right _ _))
  rw [← Finset.mul_sum, ← hvap] at h2; linarith

private lemma fib6_abs_le (b : ℝ) : 5 + |b| ≤ |-1 - b| + |0 - b| + |4 - b| := by
  have h1p := neg_le_abs (-1 - b); have h1n := le_abs_self (-1 - b)
  have h4 := le_abs_self (4 - b)
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb, zero_sub, abs_neg, abs_of_nonneg hb]; linarith
  · rw [abs_of_nonpos hb, zero_sub, abs_neg, abs_of_nonpos hb]
    rcases le_total (-1) b with hb1 | hb1 <;> linarith

private lemma stochNuSVRObj_uniformOn_fin_zero {m : ℕ} [NeZero m]
    (X : Fin m → EuclideanSpace ℝ (Fin 1)) (Y : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin 1))
    (b : ℝ) :
    stochNuSVRObj (uniformOn (univ : Set (Fin m))) X Y 0 0 w b =
      (m : ℝ)⁻¹ * ∑ i : Fin m, |Y i - (⟪w, X i⟫ + b)| := by
  rw [stochNuSVRObj_apply, zero_div, zero_mul, add_zero,
    cvarNorm_zero_eq_integral_abs (Integrable.of_finite :
      Integrable (linearResidual X Y w b) (uniformOn (univ : Set (Fin m)))),
    TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
  simp [linearResidual_apply]

private lemma unique_min_of_two_fiber_bound {e₀ : EuclideanSpace ℝ (Fin 1)}
    (hinner : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪w, e₀⟫ = 0 → w = 0)
    (obj : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) {v₀ c : ℝ} (hc : 0 < c) (h00 : obj 0 0 = v₀)
    (hlb : ∀ w b, v₀ + (|b| + |⟪w, e₀⟫ + b|) / c ≤ obj w b) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ obj p.1 p.2) univ (0, 0) ∧
      ∀ p : EuclideanSpace ℝ (Fin 1) × ℝ, IsMinOn (fun q ↦ obj q.1 q.2) univ p → p = (0, 0) := by
  refine ⟨fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · change obj 0 0 ≤ obj p.1 p.2; rw [h00]
    linarith [hlb p.1 p.2,
      div_nonneg (add_nonneg (abs_nonneg p.2) (abs_nonneg (⟪p.1, e₀⟫ + p.2))) hc.le]
  · have hle : obj p.1 p.2 ≤ v₀ := h00 ▸ (hp (mem_univ (0, 0)) : obj p.1 p.2 ≤ obj 0 0)
    have hsum0 : |p.2| + |⟪p.1, e₀⟫ + p.2| ≤ 0 := by
      simpa only [zero_mul] using (div_le_iff₀ hc).mp
        (show (|p.2| + |⟪p.1, e₀⟫ + p.2|) / c ≤ 0 by linarith [hlb p.1 p.2])
    have hb0 : p.2 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg p.2, abs_nonneg (⟪p.1, e₀⟫ + p.2)])
    have hw0 : ⟪p.1, e₀⟫ = 0 := by
      have h1 : |⟪p.1, e₀⟫ + p.2| = 0 :=
        by linarith [abs_nonneg p.2, abs_nonneg (⟪p.1, e₀⟫ + p.2)]
      rwa [hb0, add_zero, abs_eq_zero] at h1
    exact Prod.ext (hinner p.1 hw0) hb0

private lemma fib16_nu_lower_bound {X : Fin 16 → EuclideanSpace ℝ (Fin 1)} {Y : Fin 16 → ℝ}
    {e₀ : EuclideanSpace ℝ (Fin 1)} (y₀ y₁ : Fin 8 → ℝ)
    (hy₀ : y₀ = fun j ↦ ((![-3, -2, 1, 1, 1, 1, 2, 20] : Fin 8 → ℤ) j : ℝ) / 2)
    (hy₁ : y₁ = fun j ↦ ((![-20, -20, -20, -2, 2, 3, 3, 3] : Fin 8 → ℤ) j : ℝ) / 2)
    (hX0 : ∀ j : Fin 8, X (Fin.castAdd 8 j) = 0) (hX1 : ∀ j : Fin 8, X (Fin.natAdd 8 j) = e₀)
    (hY0 : ∀ j : Fin 8, Y (Fin.castAdd 8 j) = y₀ j)
    (hY1 : ∀ j : Fin 8, Y (Fin.natAdd 8 j) = y₁ j)
    (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ) :
    3 + (|b| + |⟪w, e₀⟫ + b|) / 16 ≤
      stochNuSVRObj (uniformOn (univ : Set (Fin 16))) X Y (3 / 8) 0 w b := by
  rw [stochNuSVRObj_apply, zero_div, zero_mul, add_zero]
  let b₁ := ⟪w, e₀⟫ + b
  let q₀ : Fin 8 → ℝ := if 0 ≤ b then ![1 / 16, 1 / 16, 0, 0, 0, 0, 0, 1 / 16]
    else ![1 / 16, 0, 0, 0, 0, 0, 1 / 16, 1 / 16]
  let q₁ : Fin 8 → ℝ :=
    if 0 ≤ b₁ then ![1 / 16, 1 / 16, 1 / 16, 1 / 16, 0, 1 / 16, 1 / 16, 1 / 16]
    else ![1 / 16, 1 / 16, 1 / 16, 0, 1 / 16, 1 / 16, 1 / 16, 1 / 16]
  let q : Fin 16 → ℝ := fun i ↦ if h : i.val < 8 then q₀ ⟨i.val, h⟩ else q₁ ⟨i.val - 8, by omega⟩
  have hinv : (0 : ℝ) ≤ 1 / 16 ∧ (1 / 16 : ℝ) ≤ (16 : ℝ)⁻¹ := by norm_num
  have hzero : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (16 : ℝ)⁻¹ := by norm_num
  have hq₀_bnd : ∀ j : Fin 8, 0 ≤ q₀ j ∧ q₀ j ≤ (16 : ℝ)⁻¹ := fun j ↦ by
    dsimp [q₀]; split_ifs <;> fin_cases j <;> first | exact hinv | exact hzero
  have hq₁_bnd : ∀ j : Fin 8, 0 ≤ q₁ j ∧ q₁ j ≤ (16 : ℝ)⁻¹ := fun j ↦ by
    dsimp [q₁]; split_ifs <;> fin_cases j <;> first | exact hinv | exact hzero
  have hq_bnd : ∀ i : Fin 16, 0 ≤ q i ∧ q i ≤ (16 : ℝ)⁻¹ := fun i ↦ by
    dsimp [q]; split_ifs with h
    · exact hq₀_bnd ⟨i.val, h⟩
    · exact hq₁_bnd ⟨i.val - 8, by omega⟩
  have hq_split : ∀ f : Fin 16 → ℝ, (∑ i : Fin 16, q i * f i) =
      (∑ j : Fin 8, q₀ j * f (Fin.castAdd 8 j)) + ∑ j : Fin 8, q₁ j * f (Fin.natAdd 8 j) :=
    fun f ↦ by
      rw [Fin.sum_univ_add (a := 8) (b := 8) (fun i ↦ q i * f i)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [q])
        (Finset.sum_congr rfl fun j _ ↦ by simp [q])
  have hq₀_sum : ∑ j : Fin 8, q₀ j = 3 / 16 := by
    dsimp [q₀]; split_ifs <;> (rw [Fin.sum_univ_eight]; norm_num)
  have hq₁_sum : ∑ j : Fin 8, q₁ j = 7 / 16 := by
    dsimp [q₁]; split_ifs <;> (rw [Fin.sum_univ_eight]; norm_num)
  have hq_sum : ∑ i : Fin 16, q i = 1 - 3 / 8 := by
    have h1 := hq_split (fun _ ↦ 1); simp only [mul_one] at h1
    rw [h1, hq₀_sum, hq₁_sum]; norm_num
  have hdual := sum_mul_abs_le_cvarNorm_uniformOn (m := 16) (α := 3 / 8)
    ⟨by norm_num, by norm_num⟩ (linearResidual X Y w b) hq_sum hq_bnd
  have hfib0 : 25 / 32 + |b| / 16 ≤ ∑ j : Fin 8, q₀ j * |y₀ j - b| := by
    dsimp [q₀]; split_ifs with hb
    · rw [Fin.sum_univ_eight, abs_of_nonneg hb]; norm_num [hy₀]
      linarith [neg_le_abs (-3 / 2 - b), neg_le_abs (-1 - b), le_abs_self (10 - b)]
    · rw [Fin.sum_univ_eight, abs_of_neg (not_le.mp hb)]; norm_num [hy₀]
      linarith [neg_le_abs (-3 / 2 - b), le_abs_self (1 - b), le_abs_self (10 - b)]
  have hfib1 : 71 / 32 + |b₁| / 16 ≤ ∑ j : Fin 8, q₁ j * |y₁ j - b₁| := by
    dsimp [q₁]; split_ifs with hb
    · rw [Fin.sum_univ_eight, abs_of_nonneg hb]; norm_num [hy₁]
      linarith [neg_le_abs (-10 - b₁), neg_le_abs (-1 - b₁), le_abs_self (3 / 2 - b₁)]
    · rw [Fin.sum_univ_eight, abs_of_neg (not_le.mp hb)]; norm_num [hy₁]
      linarith [neg_le_abs (-10 - b₁), le_abs_self (1 - b₁), le_abs_self (3 / 2 - b₁)]
  rw [hq_split] at hdual
  simp only [linearResidual_apply, hX0, hY0, inner_zero_right, zero_add, hX1, hY1] at hdual
  linarith

private lemma errata_4_fin16_mins :
    let e₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let P₁₆ : Measure (Fin 16) := uniformOn (univ : Set (Fin 16))
    let X₁₆ : Fin 16 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val < 8 then 0 else e₀
    let Y₁₆ : Fin 16 → ℝ :=
      ![-3 / 2, -1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 10,
        -10, -10, -10, -1, 1, 3 / 2, 3 / 2, 3 / 2]
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ stochEpsSVRObj P₁₆ X₁₆ Y₁₆ 1 0 p.1 p.2)
      univ (0, 0) ∧
    (∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
      IsMinOn (fun q ↦ stochEpsSVRObj P₁₆ X₁₆ Y₁₆ 1 0 q.1 q.2) univ p → p = (0, 0)) ∧
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ stochNuSVRObj P₁₆ X₁₆ Y₁₆ (3 / 8) 0 p.1 p.2)
      univ (0, 0) ∧
    (∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
      IsMinOn (fun q ↦ stochNuSVRObj P₁₆ X₁₆ Y₁₆ (3 / 8) 0 q.1 q.2) univ p → p = (0, 0)) ∧
    (P₁₆.map X₁₆).real {(0 : EuclideanSpace ℝ (Fin 1))} = 1 / 2 ∧
    (P₁₆.map X₁₆).real {e₀} = 1 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun x : _ ↦ x 0) h
  have hinner_e₀ : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪w, e₀⟫ = 0 → w = 0 := fun w hw ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one] at hw; ext i; fin_cases i; simpa [e₀] using hw
  let P₁₆ : Measure (Fin 16) := uniformOn (univ : Set (Fin 16))
  let X₁₆ : Fin 16 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val < 8 then 0 else e₀
  let Y₁₆ : Fin 16 → ℝ :=
    ![-3 / 2, -1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 10, -10, -10, -10, -1, 1, 3 / 2, 3 / 2, 3 / 2]
  let y₀Z : Fin 8 → ℤ := ![-3, -2, 1, 1, 1, 1, 2, 20]
  let y₁Z : Fin 8 → ℤ := ![-20, -20, -20, -2, 2, 3, 3, 3]
  let y₀ : Fin 8 → ℝ := fun j ↦ (y₀Z j : ℝ) / 2
  let y₁ : Fin 8 → ℝ := fun j ↦ (y₁Z j : ℝ) / 2
  have hX0 : ∀ j : Fin 8, X₁₆ (Fin.castAdd 8 j) = 0 := fun j ↦ by simp [X₁₆]
  have hX1 : ∀ j : Fin 8, X₁₆ (Fin.natAdd 8 j) = e₀ := fun j ↦ by simp [X₁₆]
  have hY0 : ∀ j : Fin 8, Y₁₆ (Fin.castAdd 8 j) = y₀ j :=
    fun j ↦ by fin_cases j <;> norm_num [Y₁₆, y₀, y₀Z]
  have hY1 : ∀ j : Fin 8, Y₁₆ (Fin.natAdd 8 j) = y₁ j :=
    fun j ↦ by fin_cases j <;> norm_num [Y₁₆, y₁, y₁Z]
  obtain ⟨hPX0, hPX1, _, _, _⟩ :=
    condDistrib_two_fiber_uniformOn X₁₆ Y₁₆ e₀ he₀_ne y₀ y₁ hX0 hX1 hY0 hY1
  norm_num at hPX0 hPX1
  have heps_eq : ∀ w b, stochEpsSVRObj P₁₆ X₁₆ Y₁₆ 1 0 w b =
      (16 : ℝ)⁻¹ * ((∑ j : Fin 8, vapnikLoss 1 (y₀ j - b)) +
        ∑ j : Fin 8, vapnikLoss 1 (y₁ j - (⟪w, e₀⟫ + b))) := fun w b ↦ by
    rw [stochEpsSVRObj_apply, zero_div, zero_mul, add_zero, vapnikErrorReal_apply,
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
      Fin.sum_univ_add (a := 8) (b := 8) (fun i ↦ vapnikLoss 1 (linearResidual X₁₆ Y₁₆ w b i))]
    simp only [linearResidual_apply, hX0, hY0, inner_zero_right, zero_add, hX1, hY1,
      Nat.cast_ofNat]
  have heps_lb : ∀ w b, 19 / 8 + (|b| + |⟪w, e₀⟫ + b|) / 16 ≤
      stochEpsSVRObj P₁₆ X₁₆ Y₁₆ 1 0 w b := fun w b ↦ by
    rw [heps_eq]; simp only [Fin.sum_univ_eight, y₀, y₀Z, y₁, y₁Z, vapnikLoss_apply]; norm_num
    set b₁ := ⟪w, e₀⟫ + b
    have hnn := fun z : ℝ ↦ le_max_right (|z| - 1) 0
    have hm := fun z : ℝ ↦ le_max_left (|z| - 1) 0
    have hb0 : 19 / 2 + |b| ≤ max (|-3 / 2 - b| - 1) 0 + max (|-1 - b| - 1) 0 +
        4 * max (|1 / 2 - b| - 1) 0 + max (|1 - b| - 1) 0 + max (|10 - b| - 1) 0 := by
      rcases le_total 0 b with hb | hb <;> [rw [abs_of_nonneg hb]; rw [abs_of_nonpos hb]]
      · linarith [neg_le_abs (-3 / 2 - b), hm (-3 / 2 - b), neg_le_abs (-1 - b), hm (-1 - b),
          hnn (1 / 2 - b), hnn (1 - b), le_abs_self (10 - b), hm (10 - b)]
      · linarith [neg_le_abs (-3 / 2 - b), hm (-3 / 2 - b), hnn (-1 - b), hnn (1 / 2 - b),
          le_abs_self (1 - b), hm (1 - b), le_abs_self (10 - b), hm (10 - b)]
    have hb1 : 57 / 2 + |b₁| ≤ 3 * max (|-10 - b₁| - 1) 0 + max (|-1 - b₁| - 1) 0 +
        max (|1 - b₁| - 1) 0 + 3 * max (|3 / 2 - b₁| - 1) 0 := by
      rcases le_total 0 b₁ with hb | hb <;> [rw [abs_of_nonneg hb]; rw [abs_of_nonpos hb]]
      · linarith [neg_le_abs (-10 - b₁), hm (-10 - b₁), neg_le_abs (-1 - b₁), hm (-1 - b₁),
          hnn (1 - b₁), le_abs_self (3 / 2 - b₁), hm (3 / 2 - b₁)]
      · linarith [neg_le_abs (-10 - b₁), hm (-10 - b₁), hnn (-1 - b₁), le_abs_self (1 - b₁),
          hm (1 - b₁), le_abs_self (3 / 2 - b₁), hm (3 / 2 - b₁)]
    linarith
  have heps_00 : stochEpsSVRObj P₁₆ X₁₆ Y₁₆ 1 0 0 0 = 19 / 8 := by
    rw [heps_eq]; norm_num [Fin.sum_univ_eight, y₀, y₀Z, y₁, y₁Z, vapnikLoss_apply]
  have hnu_lb := fib16_nu_lower_bound y₀ y₁ rfl rfl hX0 hX1 hY0 hY1
  have hnu_00 : stochNuSVRObj P₁₆ X₁₆ Y₁₆ (3 / 8) 0 0 0 = 3 := by
    have hub := cvarNorm_le_vapnikErrorReal_add_mul P₁₆ (α := 3 / 8) ⟨by norm_num, by norm_num⟩
      (Integrable.of_finite : Integrable (linearResidual X₁₆ Y₁₆ 0 0) P₁₆) 1
    have hlb := hnu_lb 0 0
    rw [stochNuSVRObj_apply, zero_div, zero_mul, add_zero] at hlb ⊢
    rw [stochEpsSVRObj_apply, zero_div, zero_mul, add_zero] at heps_00
    simp only [inner_zero_left, abs_zero, add_zero, zero_div] at hlb; linarith
  have hmin_eps := unique_min_of_two_fiber_bound hinner_e₀
    (stochEpsSVRObj P₁₆ X₁₆ Y₁₆ 1 0) (by norm_num) heps_00 heps_lb
  have hmin_nu := unique_min_of_two_fiber_bound hinner_e₀
    (stochNuSVRObj P₁₆ X₁₆ Y₁₆ (3 / 8) 0) (by norm_num) hnu_00 hnu_lb
  exact ⟨hmin_eps.1, hmin_eps.2, hmin_nu.1, hmin_nu.2, hPX0, hPX1⟩

private lemma errata_4_fin16_cond :
    let e₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let P₁₆ : Measure (Fin 16) := uniformOn (univ : Set (Fin 16))
    let X₁₆ : Fin 16 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val < 8 then 0 else e₀
    let Y₁₆ : Fin 16 → ℝ :=
      ![-3 / 2, -1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 10,
        -10, -10, -10, -1, 1, 3 / 2, 3 / 2, 3 / 2]
    (∀ᵐ x ∂(P₁₆.map X₁₆),
      (0 : ℝ) ∈ vapnikShiftedQuantileStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) 1
        (if x = 0 then 1 / 2 else 1 / 4) id ∧
      IsMinOn (fun c : ℝ ↦ ∫ y, vapnikLoss 1 (y - c) ∂(condDistrib Y₁₆ X₁₆ P₁₆ x)) univ 0 ∧
      ∃ h2 : MemLp (id : ℝ → ℝ) 2 (condDistrib Y₁₆ X₁₆ P₁₆ x),
        (0 : ℝ) ∈ vapnikStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) 1 (h2.toLp id)) ∧
    (∃ (w₀ : EuclideanSpace ℝ (Fin 1)) (b₀ : ℝ), ∀ᵐ x ∂(P₁₆.map X₁₆),
      ⟪w₀, x⟫ + b₀ ∈ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) (3 / 8) id) ∧
    ∀ αStar ∈ Ico (0 : ℝ) 1,
      ((0 : ℝ) ∉ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ 0) αStar id ∨
        (0 : ℝ) ∉ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ e₀) αStar id) ∧
      ¬ ∀ᵐ x ∂(P₁₆.map X₁₆),
        ⟪(0 : EuclideanSpace ℝ (Fin 1)), x⟫ + 0 ∈
          cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) αStar id := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun x : _ ↦ x 0) h
  have he₀_norm : ⟪e₀, e₀⟫ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [e₀]
  let P₁₆ : Measure (Fin 16) := uniformOn (univ : Set (Fin 16))
  let X₁₆ : Fin 16 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val < 8 then 0 else e₀
  let Y₁₆ : Fin 16 → ℝ :=
    ![-3 / 2, -1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 10, -10, -10, -10, -1, 1, 3 / 2, 3 / 2, 3 / 2]
  let y₀Z : Fin 8 → ℤ := ![-3, -2, 1, 1, 1, 1, 2, 20]
  let y₁Z : Fin 8 → ℤ := ![-20, -20, -20, -2, 2, 3, 3, 3]
  let y₀ : Fin 8 → ℝ := fun j ↦ (y₀Z j : ℝ) / 2
  let y₁ : Fin 8 → ℝ := fun j ↦ (y₁Z j : ℝ) / 2
  have hX0 : ∀ j : Fin 8, X₁₆ (Fin.castAdd 8 j) = 0 := fun j ↦ by simp [X₁₆]
  have hX1 : ∀ j : Fin 8, X₁₆ (Fin.natAdd 8 j) = e₀ := fun j ↦ by simp [X₁₆]
  have hY0 : ∀ j : Fin 8, Y₁₆ (Fin.castAdd 8 j) = y₀ j :=
    fun j ↦ by fin_cases j <;> norm_num [Y₁₆, y₀, y₀Z]
  have hY1 : ∀ j : Fin 8, Y₁₆ (Fin.natAdd 8 j) = y₁ j :=
    fun j ↦ by fin_cases j <;> norm_num [Y₁₆, y₁, y₁Z]
  obtain ⟨hPX0, hPX1, haeX, hcond0, hcond1⟩ :=
    condDistrib_two_fiber_uniformOn X₁₆ Y₁₆ e₀ he₀_ne y₀ y₁ hX0 hX1 hY0 hY1
  norm_num at hPX0 hPX1
  let μ₀ : Measure ℝ := (uniformOn (univ : Set (Fin 8))).map y₀
  let μ₁ : Measure ℝ := (uniformOn (univ : Set (Fin 8))).map y₁
  have _ := uniformOn_map_prob y₀; have _ := uniformOn_map_prob y₁
  have hshift0 : (0 : ℝ) ∈ vapnikShiftedQuantileStatistic μ₀ 1 (1 / 2) id := by
    rw [mem_vapnikShiftedQuantileStatistic_iff, show (1 - (1 / 2 : ℝ)) / 2 = 1 / 4 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, zero_sub, zero_add]
    exact ⟨quantileInterval_half y₀Z (-2) (-1) (by norm_num) ⟨by norm_num, by norm_num⟩ 1 2
        (card_filter_eq_of_sum_eight (by simp only [y₀Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))
        (card_filter_eq_of_sum_eight (by simp only [y₀Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num)) (by norm_num),
      quantileInterval_half y₀Z 2 1 (by norm_num) ⟨by norm_num, by norm_num⟩ 6 7
        (card_filter_eq_of_sum_eight (by simp only [y₀Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))
        (card_filter_eq_of_sum_eight (by simp only [y₀Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num)) (by norm_num)⟩
  have hshift1 : (0 : ℝ) ∈ vapnikShiftedQuantileStatistic μ₁ 1 (1 / 4) id := by
    rw [mem_vapnikShiftedQuantileStatistic_iff, show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num,
      show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, zero_sub, zero_add]
    exact ⟨quantileInterval_half y₁Z (-2) (-1) (by norm_num) ⟨by norm_num, by norm_num⟩ 3 4
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num)) (by norm_num),
      quantileInterval_half y₁Z 2 1 (by norm_num) ⟨by norm_num, by norm_num⟩ 4 5
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num)) (by norm_num)⟩
  have haff0 : (1 / 2 : ℝ) ∈ cvarNormStatistic μ₀ (3 / 8) id := by
    rw [mem_cvarNormStatistic_iff, show (1 - (3 / 8 : ℝ)) / 2 = 5 / 16 by norm_num,
      show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num]
    have hq0 : ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 → (2 : ℝ) / 8 ≤ β ∧ β ≤ 6 / 8 →
        (1 / 2 : ℝ) ∈ rvQuantileInterval μ₀ β id := fun hβ hle ↦
      quantileInterval_half y₀Z 1 (1 / 2) (by norm_num) hβ 2 6
        (card_filter_eq_of_sum_eight (by simp only [y₀Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))
        (card_filter_eq_of_sum_eight (by simp only [y₀Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num)) hle
    exact ⟨1 / 2, hq0 ⟨by norm_num, by norm_num⟩ (by norm_num), 1 / 2,
      hq0 ⟨by norm_num, by norm_num⟩ (by norm_num), by norm_num⟩
  have haff1 : (-17 / 4 : ℝ) ∈ cvarNormStatistic μ₁ (3 / 8) id := by
    rw [mem_cvarNormStatistic_iff, show (1 - (3 / 8 : ℝ)) / 2 = 5 / 16 by norm_num,
      show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num]
    exact ⟨-10, quantileInterval_half y₁Z (-20) (-10) (by norm_num) ⟨by norm_num, by norm_num⟩ 0 3
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num)) (by norm_num),
      3 / 2, quantileInterval_half y₁Z 3 (3 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩ 5 8
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num)) (by norm_num),
      by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · refine haeX.mono fun x hx ↦ ?_; rcases hx with rfl | rfl
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      exact ⟨hcond0.symm ▸ hshift0, cond_vapnik_of_eq_map_uniformOn hcond0
        (isMinOn_integral_vapnikLoss_of_mem_vapnikShiftedQuantileStatistic
          ((memLp_id_map_uniformOn y₀).integrable one_le_two) zero_le_one
          ⟨by norm_num, by norm_num⟩ hshift0)⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (he₀_ne h).elim)]
      exact ⟨hcond1.symm ▸ hshift1, cond_vapnik_of_eq_map_uniformOn hcond1
        (isMinOn_integral_vapnikLoss_of_mem_vapnikShiftedQuantileStatistic
          ((memLp_id_map_uniformOn y₁).integrable one_le_two) zero_le_one
          ⟨by norm_num, by norm_num⟩ hshift1)⟩
  · refine ⟨(-19 / 4 : ℝ) • e₀, 1 / 2, haeX.mono fun x hx ↦ ?_⟩; rcases hx with rfl | rfl
    · rw [inner_zero_right, zero_add, hcond0]; exact haff0
    · rw [real_inner_smul_left, he₀_norm, mul_one,
        show (-19 / 4 : ℝ) + 1 / 2 = -17 / 4 by norm_num, hcond1]; exact haff1
  · rintro αStar ⟨hα0, hα1⟩
    have hm0_Iio : μ₀.real (Iio (1 / 2)) = 1 / 4 :=
      (map_uniformOn_half_Iio y₀Z 1 (1 / 2) (by norm_num) 2
        (card_filter_eq_of_sum_eight (by simp only [y₀Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))).trans (by norm_num)
    have hm1_m10 : μ₁.real (Iic (-10)) = 3 / 8 :=
      (map_uniformOn_half_Iic y₁Z (-20) (-10) (by norm_num) 3
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))).trans (by norm_num)
    have hm1_32 : μ₁.real (Iic (3 / 2)) = 1 :=
      (map_uniformOn_half_Iic y₁Z 3 (3 / 2) (by norm_num) 8
        (card_filter_eq_of_sum_eight (by simp only [y₁Z, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; norm_num))).trans (by norm_num)
    have hdisj : (0 : ℝ) ∉ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ 0) αStar id ∨
        (0 : ℝ) ∉ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ e₀) αStar id := by
      rw [hcond0, hcond1]; by_contra hboth; rw [not_or, not_not, not_not] at hboth
      rcases mem_cvarNormStatistic_iff.mp hboth.1 with ⟨u₀, hu₀, v₀, hv₀, _⟩
      rcases mem_cvarNormStatistic_iff.mp hboth.2 with ⟨u₁, hu₁, v₁, hv₁, _⟩
      rw [rvQuantileInterval_def, Measure.map_id, mem_erealQuantileInterval_iff_measureReal
        ⟨by linarith, by linarith⟩, cdf_eq_real] at hu₀ hu₁ hv₀ hv₁
      have hm0 : ∀ x, 1 / 4 < μ₀.real (Iic x) → 1 / 2 ≤ x := fun x hx ↦ not_lt.mp fun h ↦
        absurd (hm0_Iio ▸ measureReal_mono (μ := μ₀) (Iic_subset_Iio.mpr h)) hx.not_ge
      have hm1 : ∀ x t c, c < μ₁.real (Iic t) → μ₁.real (Iio x) ≤ c → x ≤ t :=
        fun x t c h1 h2 ↦ not_lt.mp fun h ↦
          absurd (h1.trans_le (measureReal_mono (μ := μ₁) (Iic_subset_Iio.mpr h))) h2.not_gt
      rcases lt_or_ge αStar (1 / 2) with hlt | hge
      · linarith [hm0 u₀ (by dsimp [μ₀] at hu₀ ⊢; linarith [hu₀.2]),
          hm0 v₀ (by dsimp [μ₀] at hv₀ ⊢; linarith [hv₀.2])]
      · linarith [hm1 u₁ (-10) ((1 - αStar) / 2) (by linarith) hu₁.1,
          hm1 v₁ (3 / 2) ((1 + αStar) / 2) (by linarith) hv₁.1]
    refine ⟨hdisj, fun hae ↦ ?_⟩
    have hae0 := ae_of_measureReal_singleton_pos (by rw [hPX0]; norm_num) hae
    have hae1 := ae_of_measureReal_singleton_pos (by rw [hPX1]; norm_num) hae
    simp only [inner_zero_left, zero_add] at hae0 hae1
    exact hdisj.elim (fun h ↦ h hae0) (fun h ↦ h hae1)

private lemma errata_4_fin6_part :
    let e₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let P₆ : Measure (Fin 6) := uniformOn (univ : Set (Fin 6))
    let X₆ : Fin 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val < 3 then 0 else e₀
    let Y₆ : Fin 6 → ℝ := ![-1, 0, 4, -4, 0, 1]
    let S_mean : Measure ℝ → Set ℝ := fun μ ↦ {∫ y, y ∂μ}
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ stochNuSVRObj P₆ X₆ Y₆ 0 0 p.1 p.2)
      univ (0, 0) ∧
    (∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
      IsMinOn (fun q ↦ stochNuSVRObj P₆ X₆ Y₆ 0 0 q.1 q.2) univ p → p = (0, 0)) ∧
    (∀ᵐ x ∂(P₆.map X₆),
      (0 : ℝ) ∈ cvarNormStatistic (condDistrib Y₆ X₆ P₆ x) 0 id ∧
      IsMinOn (fun c : ℝ ↦ ∫ y, vapnikLoss 0 (y - c) ∂(condDistrib Y₆ X₆ P₆ x)) univ 0 ∧
      ∃ h2 : MemLp (id : ℝ → ℝ) 2 (condDistrib Y₆ X₆ P₆ x),
        (0 : ℝ) ∈ vapnikStatistic (condDistrib Y₆ X₆ P₆ x) 0 (h2.toLp id)) ∧
    (0 : ℝ) ∈ S_mean (P₆.map (linearResidual X₆ Y₆ 0 0)) ∧
    (P₆.map X₆).real {(0 : EuclideanSpace ℝ (Fin 1))} = 1 / 2 ∧
    (P₆.map X₆).real {e₀} = 1 / 2 ∧
    S_mean (condDistrib Y₆ X₆ P₆ 0) = {1} ∧
    cvarNormStatistic (condDistrib Y₆ X₆ P₆ 0) 0 id = {0} ∧
    S_mean (condDistrib Y₆ X₆ P₆ e₀) = {-1} ∧
    cvarNormStatistic (condDistrib Y₆ X₆ P₆ e₀) 0 id = {0} ∧
    ∀ᵐ x ∂(P₆.map X₆),
      S_mean (condDistrib Y₆ X₆ P₆ x) ∩
        cvarNormStatistic (condDistrib Y₆ X₆ P₆ x) 0 id = ∅ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun x : _ ↦ x 0) h
  have hinner_e₀ : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪w, e₀⟫ = 0 → w = 0 := fun w hw ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one] at hw; ext i; fin_cases i; simpa [e₀] using hw
  let P₆ : Measure (Fin 6) := uniformOn (univ : Set (Fin 6))
  let X₆ : Fin 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val < 3 then 0 else e₀
  let Y₆ : Fin 6 → ℝ := ![-1, 0, 4, -4, 0, 1]
  let S_mean : Measure ℝ → Set ℝ := fun μ ↦ {∫ y, y ∂μ}
  let y₀Z' : Fin 3 → ℤ := ![-1, 0, 4]; let y₁Z' : Fin 3 → ℤ := ![-4, 0, 1]
  let y₀' : Fin 3 → ℝ := fun j ↦ (y₀Z' j : ℝ); let y₁' : Fin 3 → ℝ := fun j ↦ (y₁Z' j : ℝ)
  have hX0 : ∀ j : Fin 3, X₆ (Fin.castAdd 3 j) = 0 := fun j ↦ by simp [X₆]
  have hX1 : ∀ j : Fin 3, X₆ (Fin.natAdd 3 j) = e₀ := fun j ↦ by simp [X₆]
  have hY0 : ∀ j : Fin 3, Y₆ (Fin.castAdd 3 j) = y₀' j :=
    fun j ↦ by fin_cases j <;> norm_num [Y₆, y₀', y₀Z']
  have hY1 : ∀ j : Fin 3, Y₆ (Fin.natAdd 3 j) = y₁' j :=
    fun j ↦ by fin_cases j <;> norm_num [Y₆, y₁', y₁Z']
  obtain ⟨hPX0, hPX1, haeX, hcond0, hcond1⟩ :=
    condDistrib_two_fiber_uniformOn X₆ Y₆ e₀ he₀_ne y₀' y₁' hX0 hX1 hY0 hY1
  norm_num at hPX0 hPX1
  have hval₆ : ∀ w b, stochNuSVRObj P₆ X₆ Y₆ 0 0 w b =
      (6 : ℝ)⁻¹ * ((|-1 - b| + |0 - b| + |4 - b|) +
        (|-4 - (⟪w, e₀⟫ + b)| + |0 - (⟪w, e₀⟫ + b)| + |1 - (⟪w, e₀⟫ + b)|)) := fun w b ↦ by
    rw [stochNuSVRObj_uniformOn_fin_zero, Fin.sum_univ_add (a := 3) (b := 3)]
    simp only [hX0, hX1, hY0, hY1, inner_zero_right, zero_add, Fin.sum_univ_three]
    norm_num [y₀', y₁', y₀Z', y₁Z']
  have hlb₆ : ∀ w b, 5 / 3 + (|b| + |⟪w, e₀⟫ + b|) / 6 ≤
      stochNuSVRObj P₆ X₆ Y₆ 0 0 w b := fun w b ↦ by
    rw [hval₆]; have h0 := fib6_abs_le b; have h1 := fib6_abs_le (-(⟪w, e₀⟫ + b))
    rw [abs_neg, show |-1 - -(⟪w, e₀⟫ + b)| + |0 - -(⟪w, e₀⟫ + b)| + |4 - -(⟪w, e₀⟫ + b)| =
        |-4 - (⟪w, e₀⟫ + b)| + |0 - (⟪w, e₀⟫ + b)| + |1 - (⟪w, e₀⟫ + b)| by
      rw [← abs_neg (-4 - _), ← abs_neg (0 - _), ← abs_neg (1 - _)]; ring_nf] at h1
    linarith
  have hint_u : ∀ {m : ℕ} [NeZero m] (y : Fin m → ℝ),
      ∫ z, z ∂((uniformOn (univ : Set (Fin m))).map y) = (m : ℝ)⁻¹ * ∑ j, y j :=
    fun y ↦ by
      rw [integral_map (measurable_of_finite y).aemeasurable
        (f := fun z : ℝ ↦ z) aestronglyMeasurable_id,
        TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
  have hmean_Z : ∫ y, y ∂(P₆.map (linearResidual X₆ Y₆ 0 0)) = 0 := by
    rw [show linearResidual X₆ Y₆ 0 0 = Y₆ by ext i; simp, hint_u, Fin.sum_univ_six]
    norm_num [Y₆]
  let μ₀' := (uniformOn (univ : Set (Fin 3))).map y₀'
  let μ₁' := (uniformOn (univ : Set (Fin 3))).map y₁'
  have _ := uniformOn_map_prob y₀'; have _ := uniformOn_map_prob y₁'
  have hstat0' : cvarNormStatistic μ₀' 0 id = {0} :=
    cvarNormStatistic_zero_fin3_int y₀Z'
      (card_filter_eq_of_sum_three (by simp only [y₀Z', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num))
      (card_filter_eq_of_sum_three (by simp only [y₀Z', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num))
  have hstat1' : cvarNormStatistic μ₁' 0 id = {0} :=
    cvarNormStatistic_zero_fin3_int y₁Z'
      (card_filter_eq_of_sum_three (by simp only [y₁Z', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num))
      (card_filter_eq_of_sum_three (by simp only [y₁Z', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num))
  have hmean0' : ∫ y, y ∂μ₀' = 1 := by
    dsimp only [μ₀']; rw [hint_u, Fin.sum_univ_three]; norm_num [y₀', y₀Z']
  have hmean1' : ∫ y, y ∂μ₁' = -1 := by
    dsimp only [μ₁']; rw [hint_u, Fin.sum_univ_three]; norm_num [y₁', y₁Z']
  have hmin₆ := unique_min_of_two_fiber_bound hinner_e₀
    (stochNuSVRObj P₆ X₆ Y₆ 0 0) (by norm_num) (by rw [hval₆]; norm_num) hlb₆
  exact ⟨hmin₆.1, hmin₆.2, haeX.mono (by rintro x (rfl | rfl) <;>
      first | exact ⟨hcond0.symm ▸ hstat0'.symm ▸ mem_singleton 0,
          cond_vapnik_of_eq_map_uniformOn hcond0
            (isMinOn_vapnikLoss_zero_of_cvarStat_zero y₀' (hstat0' ▸ mem_singleton 0))⟩ |
        exact ⟨hcond1.symm ▸ hstat1'.symm ▸ mem_singleton 0,
          cond_vapnik_of_eq_map_uniformOn hcond1
            (isMinOn_vapnikLoss_zero_of_cvarStat_zero y₁' (hstat1' ▸ mem_singleton 0))⟩),
    by dsimp only [S_mean]; rw [mem_singleton_iff, hmean_Z], hPX0, hPX1,
    by dsimp only [S_mean]; rw [hcond0, hmean0'], by rw [hcond0, hstat0'],
    by dsimp only [S_mean]; rw [hcond1, hmean1'], by rw [hcond1, hstat1'],
    haeX.mono fun x hx ↦ by rcases hx with rfl | rfl <;> dsimp only [S_mean] <;>
      [rw [hcond0, hmean0', hstat0']; rw [hcond1, hmean1', hstat1']] <;> ext z <;> simp⟩

/-- **Errata 4 Counterexample (`main.tex:968-1013`, Property 4.1 & Lemma 4.7)**:
two `(4.10)`-compliant heteroskedastic finite-space regression problems:
1. On `Fin 16` uniform (`α = 3 / 8`, `ε = 1`, `λ = 0`), `(0, 0)` uniquely minimizes both
   `stochEpsSVRObj` (`ε = 1`) and `stochNuSVRObj` (`α = 3 / 8`), Theorem 4.6's condition `(4.10)`
   holds a.e. for both Vapnik `ε = 1` (at `(0, 0)`) and CVaR norm `α = 3 / 8` (at the affine
   predictor `w₀ = (-19 / 4) • e₀, b₀ = 1 / 2`), yet `(0, 0)` misses
   `cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) α* id` on a fiber of probability `1 / 2` for
   every `α* ∈ [0, 1)`, refuting Eq. `(4.17)` without homoskedasticity;
2. On `Fin 6` uniform (`α = 0`, `λ = 0`, `S_mean μ = {∫ y, y ∂μ}`), `(0, 0)` uniquely minimizes
   `stochNuSVRObj` and satisfies Theorem 4.6's condition `(4.10)` a.e., Eq. `(4.20)` holds
   (`0 ∈ S_mean (P₆.map Z*)`), yet `S_mean` (`{1}`, `{-1}`) and `cvarNormStatistic` (`{0}`) are
   disjoint `(P₆.map X₆)`-a.e., refuting Eq. `(4.19)` without homoskedasticity. -/
theorem errata_4_heteroskedastic_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    (let P₁₆ : Measure (Fin 16) := uniformOn (univ : Set (Fin 16))
     let X₁₆ : Fin 16 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val < 8 then 0 else e₀
     let Y₁₆ : Fin 16 → ℝ :=
       ![-3 / 2, -1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 10,
         -10, -10, -10, -1, 1, 3 / 2, 3 / 2, 3 / 2]
     IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ stochEpsSVRObj P₁₆ X₁₆ Y₁₆ 1 0 p.1 p.2)
       univ (0, 0) ∧
     (∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
       IsMinOn (fun q ↦ stochEpsSVRObj P₁₆ X₁₆ Y₁₆ 1 0 q.1 q.2) univ p → p = (0, 0)) ∧
     IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ stochNuSVRObj P₁₆ X₁₆ Y₁₆ (3 / 8) 0 p.1 p.2)
       univ (0, 0) ∧
     (∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
       IsMinOn (fun q ↦ stochNuSVRObj P₁₆ X₁₆ Y₁₆ (3 / 8) 0 q.1 q.2) univ p → p = (0, 0)) ∧
     (P₁₆.map X₁₆).real {(0 : EuclideanSpace ℝ (Fin 1))} = 1 / 2 ∧
     (P₁₆.map X₁₆).real {e₀} = 1 / 2 ∧
     (∀ᵐ x ∂(P₁₆.map X₁₆),
       (0 : ℝ) ∈ vapnikShiftedQuantileStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) 1
         (if x = 0 then 1 / 2 else 1 / 4) id ∧
       IsMinOn (fun c : ℝ ↦ ∫ y, vapnikLoss 1 (y - c) ∂(condDistrib Y₁₆ X₁₆ P₁₆ x)) univ 0 ∧
       ∃ h2 : MemLp (id : ℝ → ℝ) 2 (condDistrib Y₁₆ X₁₆ P₁₆ x),
         (0 : ℝ) ∈ vapnikStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) 1 (h2.toLp id)) ∧
     (∃ (w₀ : EuclideanSpace ℝ (Fin 1)) (b₀ : ℝ), ∀ᵐ x ∂(P₁₆.map X₁₆),
       ⟪w₀, x⟫ + b₀ ∈ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) (3 / 8) id) ∧
     ∀ αStar ∈ Ico (0 : ℝ) 1,
       ((0 : ℝ) ∉ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ 0) αStar id ∨
         (0 : ℝ) ∉ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ e₀) αStar id) ∧
       ¬ ∀ᵐ x ∂(P₁₆.map X₁₆),
         ⟪(0 : EuclideanSpace ℝ (Fin 1)), x⟫ + 0 ∈
           cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) αStar id) ∧
    (let P₆ : Measure (Fin 6) := uniformOn (univ : Set (Fin 6))
     let X₆ : Fin 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val < 3 then 0 else e₀
     let Y₆ : Fin 6 → ℝ := ![-1, 0, 4, -4, 0, 1]
     let S_mean : Measure ℝ → Set ℝ := fun μ ↦ {∫ y, y ∂μ}
     IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ stochNuSVRObj P₆ X₆ Y₆ 0 0 p.1 p.2)
       univ (0, 0) ∧
     (∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
       IsMinOn (fun q ↦ stochNuSVRObj P₆ X₆ Y₆ 0 0 q.1 q.2) univ p → p = (0, 0)) ∧
     (∀ᵐ x ∂(P₆.map X₆),
       (0 : ℝ) ∈ cvarNormStatistic (condDistrib Y₆ X₆ P₆ x) 0 id ∧
       IsMinOn (fun c : ℝ ↦ ∫ y, vapnikLoss 0 (y - c) ∂(condDistrib Y₆ X₆ P₆ x)) univ 0 ∧
       ∃ h2 : MemLp (id : ℝ → ℝ) 2 (condDistrib Y₆ X₆ P₆ x),
         (0 : ℝ) ∈ vapnikStatistic (condDistrib Y₆ X₆ P₆ x) 0 (h2.toLp id)) ∧
     (0 : ℝ) ∈ S_mean (P₆.map (linearResidual X₆ Y₆ 0 0)) ∧
     (P₆.map X₆).real {(0 : EuclideanSpace ℝ (Fin 1))} = 1 / 2 ∧
     (P₆.map X₆).real {e₀} = 1 / 2 ∧
     S_mean (condDistrib Y₆ X₆ P₆ 0) = {1} ∧
     cvarNormStatistic (condDistrib Y₆ X₆ P₆ 0) 0 id = {0} ∧
     S_mean (condDistrib Y₆ X₆ P₆ e₀) = {-1} ∧
     cvarNormStatistic (condDistrib Y₆ X₆ P₆ e₀) 0 id = {0} ∧
     ∀ᵐ x ∂(P₆.map X₆),
       S_mean (condDistrib Y₆ X₆ P₆ x) ∩
         cvarNormStatistic (condDistrib Y₆ X₆ P₆ x) 0 id = ∅) :=
  ⟨⟨errata_4_fin16_mins.1, errata_4_fin16_mins.2.1, errata_4_fin16_mins.2.2.1,
    errata_4_fin16_mins.2.2.2.1, errata_4_fin16_mins.2.2.2.2.1, errata_4_fin16_mins.2.2.2.2.2,
    errata_4_fin16_cond.1, errata_4_fin16_cond.2.1, errata_4_fin16_cond.2.2⟩, errata_4_fin6_part⟩


end HeteroskedasticCounterexamples

end Papers.arxiv_2212_09178
