module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Analysis.Real.Cardinality

/-!
# General Discrete Mixtures and Filtration Approximation

Formalization of Section 1 (`\label{sec:intro}`, Eqs. (1)–(3)), the finite-partition filtration
approximation of Section 2, and the mixture closure operations (Eqs. (8)–(9)) from Ludwig
Baringhaus and Rudolf Grübel, *Discrete mixture representations of parametric distribution families:
geometry and statistics* (`arXiv:2206.11094v1`).

## Main declarations

- **Discrete mixtures (Sec. 1 Eqs. (1)–(3) & Sec. 2 Eqs. (8)–(9))**:
  `HasDiscreteMixtureRepr`, `hasDiscreteMixtureRepr_def`, `hasDiscreteMixtureRepr_iff`,
  `measure_sum_ofReal_smul_apply`, `hasDiscreteMixtureRepr_iff_forall_apply`,
  `HasDiscreteMixtureRepr.isProbabilityMeasure`, `HasDiscreteMixtureRepr.comp`,
  `HasDiscreteMixtureRepr.of_countable_iUnion`, `HasDiscreteMixtureRepr.map`,
  `measure_bind_map`, `measure_bind_sum_ofReal_smul`, `HasDiscreteMixtureRepr.bind`,
  `hasDiscreteMixtureRepr_of_countable`, `measure_eq_bind_dirac`,
  `HasDiscreteMixtureRepr.exists_dominating_isFiniteMeasure`,
  `not_hasDiscreteMixtureRepr_dirac_real`, `rnDeriv_eq_tsum_of_discreteMixture`,
  `hasDiscreteMixtureRepr_iff_rnDeriv`.
- **Finite-partition filtration approximation (Sec. 2)**:
  `partitionDensity`, `partitionDensity_def`, `partitionLowerBound`, `partitionLowerBound_def`,
  `partitionApproxDensity`, `partitionApproxDensity_def`, `partitionApproxDensity_nonneg`,
  `partitionApproxDensity_ae_mono_le`, `filtrationCellMeasure`, `filtrationCellMeasure_def`,
  `isProbabilityMeasure_filtrationCellMeasure`, `eq_sum_filtrationCellMeasure_of_tendsto`,
  `hasDiscreteMixtureRepr_of_filtration_tendsto`.

## Source correspondence

From `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
- Sec. 1 (`\label{sec:intro}`, lines 165–235), Eqs. (1)–(3) (`\label{eq:mixdef}`,
  `\label{eq:mixgen}`, `\label{eq:mixdef0}`): `HasDiscreteMixtureRepr`,
  `hasDiscreteMixtureRepr_of_countable`, `measure_eq_bind_dirac`,
  `HasDiscreteMixtureRepr.exists_dominating_isFiniteMeasure`,
  `not_hasDiscreteMixtureRepr_dirac_real`, `rnDeriv_eq_tsum_of_discreteMixture`,
  `hasDiscreteMixtureRepr_iff_rnDeriv`.
- Sec. 2 (`lines 338–356`): `partitionDensity`, `partitionLowerBound`, `partitionApproxDensity`,
  `partitionApproxDensity_nonneg`, `partitionApproxDensity_ae_mono_le`, `filtrationCellMeasure`,
  `isProbabilityMeasure_filtrationCellMeasure`, `eq_sum_filtrationCellMeasure_of_tendsto`,
  `hasDiscreteMixtureRepr_of_filtration_tendsto`.
- Sec. 2 (`lines 438–462`), Eqs. (8)–(9) (`\label{eq:mixmix}`, `\label{eq:mixpush}`):
  `HasDiscreteMixtureRepr.comp`, `HasDiscreteMixtureRepr.of_countable_iUnion`,
  `HasDiscreteMixtureRepr.map`, `measure_bind_map`, `measure_bind_sum_ofReal_smul`,
  `HasDiscreteMixtureRepr.bind`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_11094

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

private lemma hasSum_of_tsum_ofReal {ι : Type*} {f : ι → ℝ} {r : ℝ}
    (hf_nonneg : ∀ i, 0 ≤ f i) (hr : 0 ≤ r)
    (hsum : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal r) : HasSum f r := by
  have hne : ∑' i, ((f i).toNNReal : ℝ≥0∞) ≠ ⊤ := by
    simpa [ENNReal.ofReal] using hsum ▸ ENNReal.ofReal_ne_top
  have hreal : Summable f :=
    (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr
      fun i ↦ Real.coe_toNNReal (f i) (hf_nonneg i)
  have htsum : ∑' i, f i = r := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nonneg) hr,
      ENNReal.ofReal_tsum_of_nonneg hf_nonneg hreal, hsum]
  exact htsum ▸ hreal.hasSum

private lemma tsum_ofReal_eq_one_of_hasSum {ι : Type*} {f : ι → ℝ}
    (hf_nonneg : ∀ i, 0 ≤ f i) (hf_sum : HasSum f 1) : ∑' i, ENNReal.ofReal (f i) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum.summable, hf_sum.tsum_eq, ENNReal.ofReal_one]

/-! ### General discrete mixture representations (Sections 1–2) -/

/-- A family of probability measures `P : Θ → Measure S` has a discrete mixture representation if
there exist a countable index type `E`, probability measures `Q : E → Measure S`, and nonnegative
weights `w : Θ → E → ℝ` summing to `1` such that `P θ = ∑' i, w θ i • Q i` for every `θ`. -/
def HasDiscreteMixtureRepr {Θ S : Type*} [MeasurableSpace S] (P : Θ → Measure S) : Prop :=
  ∃ (E : Type) (_ : Countable E) (Q : E → Measure S) (w : Θ → E → ℝ),
    (∀ i, IsProbabilityMeasure (Q i)) ∧ (∀ θ i, 0 ≤ w θ i) ∧ (∀ θ, HasSum (w θ) 1) ∧
    ∀ θ, P θ = Measure.sum (fun i ↦ ENNReal.ofReal (w θ i) • Q i)

/-- Definitional unfolding for `HasDiscreteMixtureRepr`. -/
theorem hasDiscreteMixtureRepr_def {Θ S : Type*} [MeasurableSpace S] (P : Θ → Measure S) :
    HasDiscreteMixtureRepr P =
      ∃ (E : Type) (_ : Countable E) (Q : E → Measure S) (w : Θ → E → ℝ),
        (∀ i, IsProbabilityMeasure (Q i)) ∧ (∀ θ i, 0 ≤ w θ i) ∧ (∀ θ, HasSum (w θ) 1) ∧
        ∀ θ, P θ = Measure.sum (fun i ↦ ENNReal.ofReal (w θ i) • Q i) := rfl

/-- Characterization of `HasDiscreteMixtureRepr`. -/
theorem hasDiscreteMixtureRepr_iff {Θ S : Type*} [MeasurableSpace S] (P : Θ → Measure S) :
    HasDiscreteMixtureRepr P ↔
      ∃ (E : Type) (_ : Countable E) (Q : E → Measure S) (w : Θ → E → ℝ),
        (∀ i, IsProbabilityMeasure (Q i)) ∧ (∀ θ i, 0 ≤ w θ i) ∧ (∀ θ, HasSum (w θ) 1) ∧
        ∀ θ, P θ = Measure.sum (fun i ↦ ENNReal.ofReal (w θ i) • Q i) := Iff.rfl

/-- Setwise evaluation of a nonnegative discrete mixture of measures on a measurable set. -/
theorem measure_sum_ofReal_smul_apply {E S : Type*} [MeasurableSpace S]
    (Q : E → Measure S) (w : E → ℝ) {A : Set S} (hA : MeasurableSet A) :
    Measure.sum (fun i ↦ ENNReal.ofReal (w i) • Q i) A = ∑' i, ENNReal.ofReal (w i) * Q i A := by
  simp [Measure.sum_apply _ hA, smul_eq_mul]

/-- Setwise characterization of `HasDiscreteMixtureRepr`. -/
theorem hasDiscreteMixtureRepr_iff_forall_apply {Θ S : Type*} [MeasurableSpace S]
    (P : Θ → Measure S) :
    HasDiscreteMixtureRepr P ↔
      ∃ (E : Type) (_ : Countable E) (Q : E → Measure S) (w : Θ → E → ℝ),
        (∀ i, IsProbabilityMeasure (Q i)) ∧ (∀ θ i, 0 ≤ w θ i) ∧ (∀ θ, HasSum (w θ) 1) ∧
        ∀ θ (A : Set S), MeasurableSet A → P θ A = ∑' i, ENNReal.ofReal (w θ i) * Q i A := by
  simp only [hasDiscreteMixtureRepr_iff]
  exact ⟨fun ⟨E, hE, Q, w, hQ, hw0, hws, hP⟩ ↦ ⟨E, hE, Q, w, hQ, hw0, hws,
      fun θ A hA ↦ by rw [hP θ, measure_sum_ofReal_smul_apply Q (w θ) hA]⟩,
    fun ⟨E, hE, Q, w, hQ, hw0, hws, hP⟩ ↦ ⟨E, hE, Q, w, hQ, hw0, hws, fun θ ↦ by
      ext A hA; rw [hP θ A hA, measure_sum_ofReal_smul_apply Q (w θ) hA]⟩⟩

/-- Every member of a family admitting a discrete mixture representation is a probability
measure. -/
theorem HasDiscreteMixtureRepr.isProbabilityMeasure {Θ S : Type*} [MeasurableSpace S]
    {P : Θ → Measure S} (hP : HasDiscreteMixtureRepr P) (θ : Θ) :
    IsProbabilityMeasure (P θ) := by
  rcases hP with ⟨E, _, Q, w, hQ, hw0, hws, hrepr⟩; refine ⟨?_⟩
  rw [hrepr θ, measure_sum_ofReal_smul_apply Q (w θ) MeasurableSet.univ]
  simp_rw [fun i ↦ (hQ i).measure_univ, mul_one]
  exact tsum_ofReal_eq_one_of_hasSum (hw0 θ) (hws θ)

/-- Discrete mixture representations pull back along arbitrary reparametrizations (in particular,
subfamilies). -/
theorem HasDiscreteMixtureRepr.comp {Θ Θ' S : Type*} [MeasurableSpace S]
    {P : Θ → Measure S} (hP : HasDiscreteMixtureRepr P) (f : Θ' → Θ) :
    HasDiscreteMixtureRepr (fun θ' ↦ P (f θ')) := by
  rcases hP with ⟨E, hE, Q, w, hQ, hw0, hws, hrepr⟩
  exact ⟨E, hE, Q, fun θ' i ↦ w (f θ') i, hQ, fun θ' i ↦ hw0 (f θ') i,
    fun θ' ↦ hws (f θ'), fun θ' ↦ hrepr (f θ')⟩

/-- A countable union of families each admitting a discrete mixture representation again admits a
discrete mixture representation. -/
theorem HasDiscreteMixtureRepr.of_countable_iUnion {Θ S ι : Type*} [MeasurableSpace S]
    [Countable ι] {P : Θ → Measure S} {s : ι → Set Θ} (hs : ⋃ i, s i = Set.univ)
    (hP : ∀ i, HasDiscreteMixtureRepr (fun θ : s i ↦ P θ.1)) :
    HasDiscreteMixtureRepr P := by
  classical
  rcases isEmpty_or_nonempty Θ with hΘ | hΘne
  · exact ⟨Empty, inferInstance, Empty.elim, fun _ ↦ Empty.elim, fun i ↦ i.elim,
      fun θ ↦ (hΘ.false θ).elim, fun θ ↦ (hΘ.false θ).elim, fun θ ↦ (hΘ.false θ).elim⟩
  obtain ⟨θ₀⟩ := hΘne
  choose idx hidx using fun θ : Θ ↦ Set.mem_iUnion.mp (hs.symm ▸ Set.mem_univ θ)
  choose E hE Q w hQ hw0 hws hrepr using hP
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  choose g hg using fun i : ι ↦ @Countable.exists_injective_nat (E i) (hE i)
  have hne₀ : Nonempty (E (idx θ₀)) := by
    by_contra hmt; have hem := not_nonempty_iff.mp hmt
    have h0 : HasSum (w (idx θ₀) ⟨θ₀, hidx θ₀⟩) 0 := by
      rw [show w (idx θ₀) ⟨θ₀, hidx θ₀⟩ = 0 from funext fun x ↦ (hem.false x).elim]
      exact hasSum_zero
    exact zero_ne_one (h0.unique (hws (idx θ₀) ⟨θ₀, hidx θ₀⟩))
  let fallback : Measure S := Q (idx θ₀) hne₀.some
  let Q' : ℕ × ℕ → Measure S := fun km ↦
    if h1 : ∃ i : ι, f i = km.1 then
      if h2 : ∃ e : E h1.choose, g h1.choose e = km.2 then Q h1.choose h2.choose else fallback
    else fallback
  let w' : Θ → ℕ × ℕ → ℝ := fun θ km ↦
    if km.1 = f (idx θ) then
      if h2 : ∃ e : E (idx θ), g (idx θ) e = km.2 then w (idx θ) ⟨θ, hidx θ⟩ h2.choose else 0
    else 0
  have h_emb : ∀ θ : Θ, Function.Injective (fun e : E (idx θ) ↦ (f (idx θ), g (idx θ) e)) :=
    fun θ _ _ h ↦ hg (idx θ) (Prod.ext_iff.mp h).2
  have hw'_eq : ∀ θ (e : E (idx θ)),
      w' θ (f (idx θ), g (idx θ) e) = w (idx θ) ⟨θ, hidx θ⟩ e := fun θ e ↦ by
    have h2 : ∃ e', g (idx θ) e' = g (idx θ) e := ⟨e, rfl⟩
    simp [w', h2, hg (idx θ) h2.choose_spec]
  have hw'_zero : ∀ θ km, km ∉ Set.range (fun e : E (idx θ) ↦ (f (idx θ), g (idx θ) e)) →
      w' θ km = 0 := fun θ km hkm ↦ by
    dsimp [w']; split_ifs with h1 h2
    exacts [(hkm ⟨h2.choose, Prod.ext h1.symm h2.choose_spec⟩).elim, rfl, rfl]
  have hQ'_eq : ∀ θ (e : E (idx θ)), Q' (f (idx θ), g (idx θ) e) = Q (idx θ) e := fun θ e ↦ by
    have h1 : ∃ i, f i = f (idx θ) := ⟨idx θ, rfl⟩
    dsimp [Q']; simp only [h1, ↓reduceDIte]
    suffices ∀ i, i = idx θ →
        (if h2 : ∃ e', g i e' = g (idx θ) e then Q i h2.choose else fallback) = Q (idx θ) e from
      this h1.choose (hf h1.choose_spec)
    rintro _ rfl; have h2 : ∃ e', g (idx θ) e' = g (idx θ) e := ⟨e, rfl⟩
    simp only [h2, ↓reduceDIte, hg (idx θ) h2.choose_spec]
  refine ⟨ℕ × ℕ, inferInstance, Q', w', fun km ↦ by dsimp [Q']; split_ifs <;> exact hQ _ _,
    fun θ km ↦ by dsimp [w']; split_ifs; exacts [hw0 _ _ _, le_rfl, le_rfl], fun θ ↦ ?_,
    fun θ ↦ ?_⟩
  · rw [← (h_emb θ).hasSum_iff (hw'_zero θ),
      show w' θ ∘ (fun e ↦ (f (idx θ), g (idx θ) e)) = w (idx θ) ⟨θ, hidx θ⟩ from
        funext (hw'_eq θ)]
    exact hws (idx θ) ⟨θ, hidx θ⟩
  · ext A hA
    have hPθ : P θ =
        Measure.sum fun i ↦ ENNReal.ofReal (w (idx θ) ⟨θ, hidx θ⟩ i) • Q (idx θ) i :=
      hrepr (idx θ) ⟨θ, hidx θ⟩
    rw [hPθ, measure_sum_ofReal_smul_apply _ _ hA, measure_sum_ofReal_smul_apply Q' (w' θ) hA,
      ← (h_emb θ).tsum_eq fun km hkm ↦ by
        by_contra hnr
        exact hkm (by dsimp only; rw [hw'_zero θ km hnr, ENNReal.ofReal_zero, zero_mul])]
    exact tsum_congr fun e ↦ by rw [hw'_eq θ e, hQ'_eq θ e]

/-- Pushforward of a discrete mixture representation along a measurable map. -/
theorem HasDiscreteMixtureRepr.map {Θ S S' : Type*} [MeasurableSpace S] [MeasurableSpace S']
    {P : Θ → Measure S} (hP : HasDiscreteMixtureRepr P) {T : S → S'} (hT : Measurable T) :
    HasDiscreteMixtureRepr (fun θ ↦ (P θ).map T) := by
  rcases hP with ⟨E, hE, Q, w, hQ, hw0, hws, hrepr⟩
  refine ⟨E, hE, fun i ↦ (Q i).map T, w, fun i ↦ ⟨by
    rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, (hQ i).measure_univ]⟩,
    hw0, hws, fun θ ↦ ?_⟩
  dsimp only
  rw [hrepr θ, Measure.map_sum (aemeasurable_sum_measure_iff.mpr fun _ ↦ hT.aemeasurable)]
  congr 1; ext i; rw [Measure.map_smul _ hT.aemeasurable]

/-- Pushforward of a general (possibly non-discrete) mixture along a measurable map. -/
theorem measure_bind_map {E S S' : Type*} [MeasurableSpace E] [MeasurableSpace S]
    [MeasurableSpace S'] (μ : Measure E) {Q : E → Measure S} {T : S → S'}
    (hQ : AEMeasurable Q μ) (hT : Measurable T) :
    (μ.bind Q).map T = μ.bind (fun y ↦ (Q y).map T) :=
  Measure.map_bind hQ hT.aemeasurable

/-- Explicit mixture-of-mixtures formula: integrating a measurable family of discrete mixtures
against probability measures preserves the mixing components `Q` and averages the weights. -/
theorem measure_bind_sum_ofReal_smul {Θ S I E : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    [Countable E] (Q : E → Measure S) (w : Θ → E → ℝ) (hw0 : ∀ θ i, 0 ≤ w θ i)
    (hws : ∀ θ, HasSum (w θ) 1) (hwm : ∀ i, Measurable (fun θ ↦ w θ i))
    {P : Θ → Measure S} (hP : ∀ θ, P θ = Measure.sum (fun i ↦ ENNReal.ofReal (w θ i) • Q i))
    (τ : I → Measure Θ) (hτ : ∀ j, IsProbabilityMeasure (τ j)) :
    (∀ j i, 0 ≤ ∫ θ, w θ i ∂(τ j)) ∧ (∀ j, HasSum (fun i ↦ ∫ θ, w θ i ∂(τ j)) 1) ∧
    (∀ j, (τ j).bind P = Measure.sum (fun i ↦ ENNReal.ofReal (∫ θ, w θ i ∂(τ j)) • Q i)) := by
  have hPmeas : Measurable P := Measure.measurable_measure.mpr fun A hA ↦ by
    have hfun : (fun θ ↦ P θ A) = fun θ ↦ ∑' i, ENNReal.ofReal (w θ i) * Q i A := by
      ext θ; rw [hP θ, measure_sum_ofReal_smul_apply Q (w θ) hA]
    exact hfun ▸ Measurable.tsum fun i ↦ (hwm i).ennreal_ofReal.mul_const _
  have hw_int : ∀ j i, Integrable (fun θ ↦ w θ i) (τ j) := fun j i ↦ by
    have := hτ j
    refine Integrable.of_bound (hwm i).aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (hw0 θ i)]; exact le_hasSum (hws θ) i (fun k _ ↦ hw0 θ k)
  have hlin_int : ∀ j i,
      ∫⁻ θ, ENNReal.ofReal (w θ i) ∂(τ j) = ENNReal.ofReal (∫ θ, w θ i ∂(τ j)) := fun j i ↦
    (ofReal_integral_eq_lintegral_ofReal (hw_int j i) (ae_of_all _ fun θ ↦ hw0 θ i)).symm
  have hw'0 : ∀ j i, 0 ≤ ∫ θ, w θ i ∂(τ j) := fun j i ↦ integral_nonneg fun θ ↦ hw0 θ i
  refine ⟨hw'0, fun j ↦ ?_, fun j ↦ ?_⟩
  · have := hτ j; refine hasSum_of_tsum_ofReal (hw'0 j) zero_le_one ?_; rw [ENNReal.ofReal_one]
    calc ∑' i, ENNReal.ofReal (∫ θ, w θ i ∂(τ j))
        = ∑' i, ∫⁻ θ, ENNReal.ofReal (w θ i) ∂(τ j) := tsum_congr fun i ↦ (hlin_int j i).symm
      _ = ∫⁻ θ, ∑' i, ENNReal.ofReal (w θ i) ∂(τ j) :=
            (lintegral_tsum fun i ↦ (hwm i).ennreal_ofReal.aemeasurable).symm
      _ = ∫⁻ _θ, (1 : ℝ≥0∞) ∂(τ j) :=
            lintegral_congr fun θ ↦ tsum_ofReal_eq_one_of_hasSum (hw0 θ) (hws θ)
      _ = 1 := by simp
  · ext A hA; rw [Measure.bind_apply hA hPmeas.aemeasurable, measure_sum_ofReal_smul_apply Q _ hA]
    calc ∫⁻ θ, P θ A ∂(τ j)
        = ∫⁻ θ, ∑' i, ENNReal.ofReal (w θ i) * Q i A ∂(τ j) :=
            lintegral_congr fun θ ↦ by rw [hP θ, measure_sum_ofReal_smul_apply Q (w θ) hA]
      _ = ∑' i, ∫⁻ θ, ENNReal.ofReal (w θ i) * Q i A ∂(τ j) :=
            lintegral_tsum fun i ↦ ((hwm i).ennreal_ofReal.mul_const _).aemeasurable
      _ = ∑' i, ENNReal.ofReal (∫ θ, w θ i ∂(τ j)) * Q i A := tsum_congr fun i ↦ by
            rw [lintegral_mul_const _ (hwm i).ennreal_ofReal, hlin_int j i]

/-- Mixing a measurable discrete mixture family against probability measures yields a discrete
mixture representation with the same component family `Q`. -/
theorem HasDiscreteMixtureRepr.bind {Θ S I : Type*} {E : Type} [MeasurableSpace Θ]
    [MeasurableSpace S] [Countable E] (Q : E → Measure S)
    (hQ : ∀ i, IsProbabilityMeasure (Q i)) (w : Θ → E → ℝ) (hw0 : ∀ θ i, 0 ≤ w θ i)
    (hws : ∀ θ, HasSum (w θ) 1) (hwm : ∀ i, Measurable (fun θ ↦ w θ i))
    {P : Θ → Measure S} (hP : ∀ θ, P θ = Measure.sum (fun i ↦ ENNReal.ofReal (w θ i) • Q i))
    (τ : I → Measure Θ) (hτ : ∀ j, IsProbabilityMeasure (τ j)) :
    HasDiscreteMixtureRepr (fun j ↦ (τ j).bind P) := by
  obtain ⟨hw'0, hw's, hbind⟩ := measure_bind_sum_ofReal_smul Q w hw0 hws hwm hP τ hτ
  exact ⟨E, inferInstance, Q, fun j i ↦ ∫ θ, w θ i ∂(τ j), hQ, hw'0, hw's, hbind⟩

/-- Every family of probability measures on a countable measurable space with measurable singletons
admits a discrete mixture representation by point-mass Dirac measures. -/
theorem hasDiscreteMixtureRepr_of_countable {Θ S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S] {P : Θ → Measure S}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) :
    HasDiscreteMixtureRepr P := by
  classical
  rcases isEmpty_or_nonempty S with hS | hSne
  · rcases isEmpty_or_nonempty Θ with hΘ | hΘne
    · exact ⟨Empty, inferInstance, Empty.elim, fun _ ↦ Empty.elim, fun i ↦ i.elim,
        fun θ ↦ (hΘ.false θ).elim, fun θ ↦ (hΘ.false θ).elim, fun θ ↦ (hΘ.false θ).elim⟩
    · obtain ⟨θ₀⟩ := hΘne
      exact absurd (by simpa [Set.univ_eq_empty_iff.mpr hS] using (hP θ₀).measure_univ)
        (zero_ne_one : (0 : ℝ≥0∞) ≠ 1)
  obtain ⟨s₀⟩ := hSne
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let y : ℕ → S := fun k ↦ if h : ∃ s : S, f s = k then h.choose else s₀
  have hy_eq : ∀ s : S, y (f s) = s := fun s ↦ by
    have h : ∃ s' : S, f s' = f s := ⟨s, rfl⟩
    dsimp [y]; rw [dite_eq_left h]; exact hf h.choose_spec
  let Q : ℕ → Measure S := fun k ↦ Measure.dirac (y k)
  let w : Θ → ℕ → ℝ := fun θ k ↦ if h : ∃ s : S, f s = k then (P θ {h.choose}).toReal else 0
  have hw_eq : ∀ θ (s : S), w θ (f s) = (P θ {s}).toReal := fun θ s ↦ by
    have h : ∃ s' : S, f s' = f s := ⟨s, rfl⟩
    dsimp [w]; rw [dite_eq_left h]
    exact congrArg (fun u ↦ (P θ {u}).toReal) (hf h.choose_spec)
  have hw_zero : ∀ θ k, k ∉ Set.range f → w θ k = 0 := fun θ k hk ↦ by
    dsimp [w]; exact dite_eq_right hk
  refine ⟨ℕ, inferInstance, Q, w, fun _ ↦ inferInstance,
    fun θ k ↦ by dsimp [w]; split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl],
    fun θ ↦ ?_, fun θ ↦ ?_⟩
  · have h_univ : ∑' s : S, P θ {s} = 1 := by
      have h0 : ∑' s : S, P θ {s} =
          (Measure.sum fun s : S ↦ P θ {s} • Measure.dirac s) Set.univ := by
        rw [Measure.sum_apply _ MeasurableSet.univ]
        refine tsum_congr fun s ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_apply, ite_eq_left (Set.mem_univ _), Pi.one_apply, mul_one]
      rw [h0, Measure.sum_smul_dirac, (hP θ).measure_univ]
    have hsum_enn : ∑' s : S, ENNReal.ofReal ((P θ {s}).toReal) = ENNReal.ofReal 1 := by
      have hne : ∀ s : S, P θ {s} ≠ ⊤ := fun s ↦ by have := hP θ; exact measure_ne_top _ _
      simp_rw [ENNReal.ofReal_toReal (hne _), h_univ, ENNReal.ofReal_one]
    rw [← hf.hasSum_iff (hw_zero θ),
      show w θ ∘ f = fun s ↦ (P θ {s}).toReal from funext (hw_eq θ)]
    exact hasSum_of_tsum_ofReal (fun _ ↦ ENNReal.toReal_nonneg) zero_le_one hsum_enn
  · ext A hA
    have hne : ∀ s : S, P θ {s} ≠ ⊤ := fun s ↦ by have := hP θ; exact measure_ne_top _ _
    conv_lhs => rw [← Measure.sum_smul_dirac (P θ)]
    rw [Measure.sum_apply _ hA, measure_sum_ofReal_smul_apply Q (w θ) hA,
      ← hf.tsum_eq fun k hk ↦ by
        by_contra hnr
        exact hk (by dsimp only; rw [hw_zero θ k hnr, ENNReal.ofReal_zero, zero_mul])]
    exact tsum_congr fun s ↦ by simp [hw_eq θ s, Q, hy_eq s, ENNReal.ofReal_toReal (hne s)]

/-- Every measure equals the mixture of the Dirac point-mass kernel against itself. -/
theorem measure_eq_bind_dirac {S : Type*} [MeasurableSpace S]
    (P : Measure S) : P = P.bind Measure.dirac := by
  classical
  ext A hA
  rw [Measure.bind_apply hA Measure.measurable_dirac.aemeasurable]
  simp_rw [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]
  have heq : (fun a : S ↦ if a ∈ A then (1 : ℝ≥0∞) else 0) = A.indicator (fun _ ↦ 1) :=
    funext fun _ ↦ rfl
  rw [heq, lintegral_indicator hA, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

/-- Any family of measures admitting a discrete mixture representation is dominated by a single
finite measure. -/
theorem HasDiscreteMixtureRepr.exists_dominating_isFiniteMeasure {Θ S : Type*}
    [MeasurableSpace S] {P : Θ → Measure S} (hP : HasDiscreteMixtureRepr P) :
    ∃ ν : Measure S, IsFiniteMeasure ν ∧ ∀ θ, P θ ≪ ν := by
  rcases hP with ⟨E, _, Q, w, hQ, _, _, hrepr⟩
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat E
  let ν : Measure S := Measure.sum fun i : E ↦ ((2 : ℝ≥0∞)⁻¹ ^ (f i + 1)) • Q i
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, (hQ _).measure_univ, mul_one]
    have hgeom : ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
      simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    exact (CompleteLattice.summable.tsum_le_tsum_of_inj f hf (fun _ _ ↦ by positivity)
      (fun _ ↦ le_rfl) CompleteLattice.summable).trans_lt (hgeom ▸ ENNReal.one_lt_top)⟩
  refine ⟨ν, hν_fin, fun θ ↦ Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_⟩
  rw [Measure.sum_apply _ hA] at hνA
  have hQ0 : ∀ i : E, Q i A = 0 := fun i ↦
    (mul_eq_zero.mp (tsum_eq_zero_iff.mp hνA i)).resolve_left
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  rw [hrepr θ, measure_sum_ofReal_smul_apply Q (w θ) hA]; simp [hQ0]

/-- The family of all Dirac point-mass measures on `ℝ` does not admit a discrete mixture
representation, because it is not dominated by any finite (or σ-finite) measure. -/
theorem not_hasDiscreteMixtureRepr_dirac_real :
    ¬ HasDiscreteMixtureRepr (fun x : ℝ ↦ Measure.dirac x) := by
  intro hrepr; obtain ⟨ν, _, hdom⟩ := hrepr.exists_dominating_isFiniteMeasure
  have hpos : ∀ x : ℝ, 0 < ν {x} := fun x ↦ by
    by_contra hle; have hdir := hdom x (nonpos_iff_eq_zero.mp (not_lt.mp hle)); simp at hdir
  have hcount : Set.Countable {x : ℝ | 0 < ν {x}} :=
    Measure.countable_meas_level_set_pos (μ := ν) measurable_id
  exact Cardinal.not_countable_real ((show {x : ℝ | 0 < ν {x}} = Set.univ from by
    ext x; simp [hpos x]) ▸ hcount)

/-- For a discrete mixture `μ = ∑' i, w i • Q i` and a σ-finite dominating measure `ν`, the
Radon–Nikodym derivative `μ.rnDeriv ν` equals `∑' i, w i * (Q i).rnDeriv ν` `ν`-almost
everywhere (both in `ℝ≥0∞` and in `ℝ`). -/
theorem rnDeriv_eq_tsum_of_discreteMixture {S E : Type*} [MeasurableSpace S] [Countable E]
    (Q : E → Measure S) (hQ : ∀ i, IsProbabilityMeasure (Q i))
    (w : E → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hws : HasSum w 1)
    {μ ν : Measure S} [SigmaFinite ν]
    (hμ : μ = Measure.sum (fun i ↦ ENNReal.ofReal (w i) • Q i)) :
    μ.rnDeriv ν =ᵐ[ν] (fun x ↦ ∑' i, ENNReal.ofReal (w i) * (Q i).rnDeriv ν x) ∧
    (fun x ↦ (μ.rnDeriv ν x).toReal) =ᵐ[ν]
      (fun x ↦ ∑' i, w i * ((Q i).rnDeriv ν x).toReal) := by
  have h_leb : μ = Measure.sum (fun i ↦ ENNReal.ofReal (w i) • (Q i).singularPart ν) +
      ν.withDensity (fun x ↦ ∑' i, ENNReal.ofReal (w i) * (Q i).rnDeriv ν x) := by
    have hw_smul : ∀ i, ENNReal.ofReal (w i) • ν.withDensity ((Q i).rnDeriv ν) =
        ν.withDensity (fun x ↦ ENNReal.ofReal (w i) * (Q i).rnDeriv ν x) := fun i ↦ by
      rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]; rfl
    have hts : Measure.sum (fun i ↦
          ν.withDensity (fun x ↦ ENNReal.ofReal (w i) * (Q i).rnDeriv ν x)) =
        ν.withDensity (fun x ↦ ∑' i, ENNReal.ofReal (w i) * (Q i).rnDeriv ν x) := by
      have hm : ∀ i, Measurable (fun x ↦ ENNReal.ofReal (w i) * (Q i).rnDeriv ν x) :=
        fun i ↦ measurable_const.mul (Measure.measurable_rnDeriv _ _)
      rw [← withDensity_tsum hm]; congr 1; ext x; exact ENNReal.tsum_apply
    calc μ = Measure.sum (fun i ↦ ENNReal.ofReal (w i) •
            ((Q i).singularPart ν + ν.withDensity ((Q i).rnDeriv ν))) := by
            rw [hμ]; congr 1; ext i; rw [Measure.singularPart_add_rnDeriv]
      _ = Measure.sum (fun i ↦ ENNReal.ofReal (w i) • (Q i).singularPart ν +
            ν.withDensity (fun x ↦ ENNReal.ofReal (w i) * (Q i).rnDeriv ν x)) := by
            congr 1; ext i; rw [smul_add, hw_smul]
      _ = Measure.sum (fun i ↦ ENNReal.ofReal (w i) • (Q i).singularPart ν) +
            ν.withDensity (fun x ↦ ∑' i, ENNReal.ofReal (w i) * (Q i).rnDeriv ν x) := by
            rw [← Measure.sum_add_sum, hts]
  have hsing : Measure.sum (fun i ↦ ENNReal.ofReal (w i) • (Q i).singularPart ν) ⟂ₘ ν :=
    Measure.MutuallySingular.sum_left.mpr fun i ↦
      ((Measure.mutuallySingular_singularPart (Q i) ν).smul (w i).toNNReal).mono
        (by simp [ENNReal.ofReal]) le_rfl
  have hae_enn : μ.rnDeriv ν =ᵐ[ν] fun x ↦ ∑' i, ENNReal.ofReal (w i) * (Q i).rnDeriv ν x :=
    (Measure.eq_rnDeriv
      (Measurable.tsum fun i ↦ measurable_const.mul (Measure.measurable_rnDeriv _ _))
      hsing h_leb).symm
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [hμ, measure_sum_ofReal_smul_apply Q w MeasurableSet.univ]
    simp_rw [fun i ↦ (hQ i).measure_univ, mul_one]
    exact tsum_ofReal_eq_one_of_hasSum hw0 hws⟩
  have hae_Q_lt : ∀ᵐ x ∂ν, ∀ i, (Q i).rnDeriv ν x < ⊤ :=
    ae_all_iff.mpr fun i ↦ by have := hQ i; exact Measure.rnDeriv_lt_top (Q i) ν
  refine ⟨hae_enn, ?_⟩
  filter_upwards [hae_enn, Measure.rnDeriv_lt_top μ ν, hae_Q_lt] with x hx hx_lt hxQ_lt
  have h_eq : ∑' i, ENNReal.ofReal (w i * ((Q i).rnDeriv ν x).toReal) =
      ENNReal.ofReal (μ.rnDeriv ν x).toReal := by
    rw [ENNReal.ofReal_toReal hx_lt.ne, hx]
    exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_mul (hw0 i), ENNReal.ofReal_toReal (hxQ_lt i).ne]
  exact (hasSum_of_tsum_ofReal (fun i ↦ mul_nonneg (hw0 i) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg h_eq).tsum_eq.symm

/-- Density-series characterization of `HasDiscreteMixtureRepr` for a family of probability
measures dominated by a σ-finite measure `ν`. -/
theorem hasDiscreteMixtureRepr_iff_rnDeriv {Θ S : Type*} [MeasurableSpace S]
    {P : Θ → Measure S} {ν : Measure S} [SigmaFinite ν] (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (hdom : ∀ θ, P θ ≪ ν) :
    HasDiscreteMixtureRepr P ↔
      ∃ (E : Type) (_ : Countable E) (Q : E → Measure S) (w : Θ → E → ℝ),
        (∀ i, IsProbabilityMeasure (Q i)) ∧ (∀ i, Q i ≪ ν) ∧ (∀ θ i, 0 ≤ w θ i) ∧
        (∀ θ, HasSum (w θ) 1) ∧
        ∀ θ, (fun x ↦ ((P θ).rnDeriv ν x).toReal) =ᵐ[ν]
          fun x ↦ ∑' i, w θ i * ((Q i).rnDeriv ν x).toReal := by
  constructor
  · rintro ⟨E, _, Q, w, hQ, hw0, hws, hrepr⟩
    classical
    rcases isEmpty_or_nonempty Θ with hΘ | _
    · exact ⟨Empty, inferInstance, Empty.elim, fun θ ↦ (hΘ.false θ).elim, fun i ↦ i.elim,
        fun i ↦ i.elim, fun θ ↦ (hΘ.false θ).elim, fun θ ↦ (hΘ.false θ).elim,
        fun θ ↦ (hΘ.false θ).elim⟩
    let E' := {i : E // ∃ θ, 0 < w θ i}
    have hQ' : ∀ i : E', Q i.1 ≪ ν := fun ⟨i, θ, hwi⟩ ↦
      Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ by
        have hPA : P θ A = 0 := hdom θ hνA
        rw [hrepr θ, measure_sum_ofReal_smul_apply Q (w θ) hA] at hPA
        exact (mul_eq_zero.mp (tsum_eq_zero_iff.mp hPA i)).resolve_left
          (ENNReal.ofReal_pos.mpr hwi).ne'
    let w' : Θ → E' → ℝ := fun θ i ↦ w θ i.1
    have hw'_zero : ∀ θ (i : E), i ∉ Set.range (Subtype.val : E' → E) → w θ i = 0 :=
      fun θ i hi ↦ le_antisymm
        (by by_contra hgt; push Not at hgt; exact hi ⟨⟨i, θ, hgt⟩, rfl⟩) (hw0 θ i)
    have hws' : ∀ θ, HasSum (w' θ) 1 := fun θ ↦
      (Subtype.val_injective.hasSum_iff (hw'_zero θ)).mpr (hws θ)
    refine ⟨E', inferInstance, fun i ↦ Q i.1, w', fun i ↦ hQ i.1, hQ',
      fun θ i ↦ hw0 θ i.1, hws', fun θ ↦ ?_⟩
    have hrepr' : P θ = Measure.sum (fun i : E' ↦ ENNReal.ofReal (w' θ i) • Q i.1) := by
      ext A hA
      rw [hrepr θ, measure_sum_ofReal_smul_apply Q (w θ) hA,
        measure_sum_ofReal_smul_apply (fun i : E' ↦ Q i.1) (w' θ) hA]
      rw [← Subtype.val_injective.tsum_eq fun i hi ↦ ?_]
      by_contra hnr; exact hi (by dsimp only; rw [hw'_zero θ i hnr, ENNReal.ofReal_zero, zero_mul])
    exact (rnDeriv_eq_tsum_of_discreteMixture (fun i : E' ↦ Q i.1) (fun i ↦ hQ i.1) (w' θ)
      (fun i ↦ hw0 θ i.1) (hws' θ) hrepr').2
  · rintro ⟨E, hE, Q, w, hQ, hQ_ac, hw0, hws, hdens⟩
    refine ⟨E, hE, Q, w, hQ, hw0, hws, fun θ ↦ ?_⟩
    let μ := Measure.sum (fun i ↦ ENNReal.ofReal (w θ i) • Q i)
    have hμ_ac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ by
      rw [measure_sum_ofReal_smul_apply Q (w θ) hA]; simp [fun i ↦ hQ_ac i hνA]
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      rw [measure_sum_ofReal_smul_apply Q (w θ) MeasurableSet.univ]
      simp_rw [fun i ↦ (hQ i).measure_univ, mul_one]
      exact tsum_ofReal_eq_one_of_hasSum (hw0 θ) (hws θ)⟩
    have hμ_rn := (rnDeriv_eq_tsum_of_discreteMixture (ν := ν) Q hQ (w θ) (hw0 θ) (hws θ) rfl).2
    have hrn_eq : (P θ).rnDeriv ν =ᵐ[ν] μ.rnDeriv ν := by
      have hPθ := hP θ
      filter_upwards [hdens θ, hμ_rn, Measure.rnDeriv_lt_top (P θ) ν,
        Measure.rnDeriv_lt_top μ ν] with x h1 h2 hlt1 hlt2
      rw [← ENNReal.ofReal_toReal hlt1.ne, ← ENNReal.ofReal_toReal hlt2.ne, h1, h2]
    change P θ = μ
    rw [← Measure.withDensity_rnDeriv_eq (P θ) ν (hdom θ),
      ← Measure.withDensity_rnDeriv_eq μ ν hμ_ac]
    exact withDensity_congr_ae hrn_eq

/-! ### Finite-partition filtration subprobability approximation (Section 2) -/

/-- Normalized indicator density `ν(F)⁻¹ · 1_F` of a set `F` with respect to `ν` (returning `0`
when `ν(F) = 0` or `ν(F) = ⊤`). -/
def partitionDensity {S : Type*} [MeasurableSpace S] (ν : Measure S) (F : Set S) (x : S) : ℝ :=
  if 0 < ν F ∧ ν F < ⊤ then
    let _ := Classical.propDecidable (x ∈ F); if x ∈ F then (ν F).toReal⁻¹ else 0
  else 0

/-- Unfolding lemma for `partitionDensity`. -/
theorem partitionDensity_def {S : Type*} [MeasurableSpace S] (ν : Measure S) (F : Set S) (x : S) :
    partitionDensity ν F x =
      if 0 < ν F ∧ ν F < ⊤ then
        let _ := Classical.propDecidable (x ∈ F); if x ∈ F then (ν F).toReal⁻¹ else 0
      else 0 := rfl

private lemma partitionDensity_nonneg {S : Type*} [MeasurableSpace S] (ν : Measure S) (F : Set S)
    (x : S) : 0 ≤ partitionDensity ν F x := by
  classical
  rw [partitionDensity_def]; split_ifs
  exacts [inv_nonneg.mpr ENNReal.toReal_nonneg, le_rfl, le_rfl]

private lemma measurable_partitionDensity {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {F : Set S} (hF : MeasurableSet F) : Measurable (partitionDensity ν F) := by
  classical
  have heq : partitionDensity ν F = fun x ↦
      if 0 < ν F ∧ ν F < ⊤ then if x ∈ F then (ν F).toReal⁻¹ else 0 else 0 :=
    funext fun _ ↦ rfl
  rw [heq]
  by_cases h : 0 < ν F ∧ ν F < ⊤
  · simp_rw [ite_eq_left h]
    exact measurable_const.ite hF measurable_const
  · simp_rw [ite_eq_right h]
    exact measurable_const

/-- Subprobability coefficient `sup {t ≥ 0 | ν {x ∈ F | f x < t * ν(F)⁻¹} = 0}` for a cell `F`
with positive finite `ν`-measure. -/
def partitionLowerBound {S : Type*} [MeasurableSpace S] (ν : Measure S) (f : S → ℝ) (F : Set S) :
    ℝ :=
  if 0 < ν F ∧ ν F < ⊤ then
    sSup {t : ℝ | 0 ≤ t ∧ ν {x ∈ F | f x < t * (ν F).toReal⁻¹} = 0}
  else 0

/-- Unfolding lemma for `partitionLowerBound`. -/
theorem partitionLowerBound_def {S : Type*} [MeasurableSpace S] (ν : Measure S) (f : S → ℝ)
    (F : Set S) :
    partitionLowerBound ν f F =
      if 0 < ν F ∧ ν F < ⊤ then
        sSup {t : ℝ | 0 ≤ t ∧ ν {x ∈ F | f x < t * (ν F).toReal⁻¹} = 0}
      else 0 := rfl

/-- Stepwise subprobability density approximation `∑ j, a_{n, j} * g_{n, j}` at filtration level
`n`. -/
def partitionApproxDensity {S : Type*} [MeasurableSpace S] (ν : Measure S) (f : S → ℝ)
    (k : ℕ → ℕ) (F : ∀ n, Fin (k n) → Set S) (n : ℕ) (x : S) : ℝ :=
  ∑ j : Fin (k n), partitionLowerBound ν f (F n j) * partitionDensity ν (F n j) x

/-- Unfolding lemma for `partitionApproxDensity`. -/
theorem partitionApproxDensity_def {S : Type*} [MeasurableSpace S] (ν : Measure S) (f : S → ℝ)
    (k : ℕ → ℕ) (F : ∀ n, Fin (k n) → Set S) (n : ℕ) (x : S) :
    partitionApproxDensity ν f k F n x =
      ∑ j : Fin (k n), partitionLowerBound ν f (F n j) * partitionDensity ν (F n j) x := rfl

private lemma partitionLowerBound_bdd {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {f : S → ℝ} (hf1 : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1)
    {F : Set S} (hFm : MeasurableSet F) (hFpos : 0 < ν F) {t : ℝ} (ht0 : 0 ≤ t)
    (hnull : ν {x ∈ F | f x < t * (ν F).toReal⁻¹} = 0) : t ≤ 1 := by
  have hFlt : ν F < ⊤ := measure_lt_top ν F
  have hcpos : 0 < (ν F).toReal := ENNReal.toReal_pos hFpos.ne' hFlt.ne
  have hae : ∀ᵐ x ∂ν, x ∈ F → ENNReal.ofReal (t * (ν F).toReal⁻¹) ≤ ENNReal.ofReal (f x) := by
    have hnull' : ∀ᵐ x ∂ν, ¬(x ∈ F ∧ f x < t * (ν F).toReal⁻¹) := by
      rw [ae_iff]; simpa only [Set.mem_ofPred_eq, not_not] using hnull
    filter_upwards [hnull'] with x hx hxF
    exact ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ hx ⟨hxF, hlt⟩)
  have hle1 : ENNReal.ofReal t ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    calc ENNReal.ofReal t = ENNReal.ofReal (t * (ν F).toReal⁻¹) * ν F := by
          rw [ENNReal.ofReal_mul ht0, ENNReal.ofReal_inv_of_pos hcpos,
            ENNReal.ofReal_toReal hFlt.ne, mul_assoc, ENNReal.inv_mul_cancel hFpos.ne' hFlt.ne,
            mul_one]
      _ = ∫⁻ _ in F, ENNReal.ofReal (t * (ν F).toReal⁻¹) ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in F, ENNReal.ofReal (f x) ∂ν := setLIntegral_mono_ae' hFm hae
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := setLIntegral_le_lintegral _ _
      _ = 1 := hf1
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle1

private lemma partitionLowerBound_props {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1) {F : Set S} (hFm : MeasurableSet F) :
    0 ≤ partitionLowerBound ν f F ∧ partitionLowerBound ν f F ≤ 1 ∧
      ∀ᵐ x ∂ν, partitionLowerBound ν f F * partitionDensity ν F x ≤ f x := by
  classical
  by_cases hFpos : 0 < ν F
  · have hFlt : ν F < ⊤ := measure_lt_top ν F
    have hcond : 0 < ν F ∧ ν F < ⊤ := ⟨hFpos, hFlt⟩
    have hcpos : 0 < (ν F).toReal := ENNReal.toReal_pos hFpos.ne' hFlt.ne
    let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ ν {x ∈ F | f x < t * (ν F).toReal⁻¹} = 0}
    have h0A : 0 ∈ A := ⟨le_rfl, by simp [zero_mul, not_lt.mpr (hf0 _)]⟩
    have h_bdd : ∀ t ∈ A, t ≤ 1 := fun t ⟨ht0, hnull⟩ ↦
      partitionLowerBound_bdd hf1 hFm hFpos ht0 hnull
    have ha_nn : 0 ≤ partitionLowerBound ν f F := by
      rw [partitionLowerBound_def, ite_eq_left hcond]; exact le_csSup ⟨1, h_bdd⟩ h0A
    have ha_le1 : partitionLowerBound ν f F ≤ 1 := by
      rw [partitionLowerBound_def, ite_eq_left hcond]; exact csSup_le ⟨0, h0A⟩ h_bdd
    have ha_null : ν {x ∈ F | f x < partitionLowerBound ν f F * (ν F).toReal⁻¹} = 0 := by
      let a := partitionLowerBound ν f F
      have ha_eq : a = sSup A := by dsimp [a]; rw [partitionLowerBound_def, ite_eq_left hcond]
      have hsub : {x ∈ F | f x < a * (ν F).toReal⁻¹} ⊆
          ⋃ n : ℕ, {x ∈ F | f x < (a - (n + 1 : ℝ)⁻¹) * (ν F).toReal⁻¹} := by
        intro x ⟨hxF, hxlt⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos (sub_pos.mpr hxlt) hcpos)
        refine Set.mem_iUnion.mpr ⟨n, hxF, ?_⟩
        rw [one_div] at hn; have hn' := (div_lt_iff₀ hcpos).mpr hn
        rw [div_eq_mul_inv] at hn'; rw [sub_mul]; linarith
      refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
      by_cases hn_pos : a - (n + 1 : ℝ)⁻¹ ≤ 0
      · have : {x ∈ F | f x < (a - (n + 1 : ℝ)⁻¹) * (ν F).toReal⁻¹} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
          exact fun _ ↦ le_trans (mul_nonpos_of_nonpos_of_nonneg hn_pos
            (inv_nonneg.mpr hcpos.le)) (hf0 x)
        rw [this, measure_empty]
      · have ha_gt : a - ((n : ℝ) + 1)⁻¹ < sSup A := by
          rw [← ha_eq]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
        obtain ⟨t, htA, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ ha_gt
        refine measure_mono_null (fun x hx ↦ ?_) htA.2
        exact ⟨hx.1, lt_trans hx.2 (mul_lt_mul_of_pos_right ht_gt (inv_pos.mpr hcpos))⟩
    refine ⟨ha_nn, ha_le1, ?_⟩
    have ha_null' : ∀ᵐ x ∂ν, ¬(x ∈ F ∧ f x < partitionLowerBound ν f F * (ν F).toReal⁻¹) := by
      rw [ae_iff]; simp only [not_not]; exact ha_null
    filter_upwards [ha_null'] with x hx
    rw [partitionDensity_def, ite_eq_left hcond]
    by_cases hxF : x ∈ F
    · rw [ite_eq_left hxF]; exact not_lt.mp fun hlt ↦ hx ⟨hxF, hlt⟩
    · rw [ite_eq_right hxF, mul_zero]; exact hf0 x
  · rw [partitionLowerBound_def, ite_eq_right (fun h ↦ hFpos h.1)]
    exact ⟨le_rfl, zero_le_one, ae_of_all _ fun x ↦ by rw [zero_mul]; exact hf0 x⟩

/-- Nonnegativity of `partitionApproxDensity`. -/
theorem partitionApproxDensity_nonneg {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1) {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S}
    (hFm : ∀ n j, MeasurableSet (F n j)) (n : ℕ) (x : S) :
    0 ≤ partitionApproxDensity ν f k F n x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (partitionLowerBound_props hf0 hf1 (hFm n j)).1 (partitionDensity_nonneg ν (F n j) x)

private lemma partitionLowerBound_mono_of_subset {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1) {F₁ F₂ : Set S} (hF₁m : MeasurableSet F₁)
    (hF₂m : MeasurableSet F₂) (hsub : F₂ ⊆ F₁) (hF₂pos : 0 < ν F₂) :
    partitionLowerBound ν f F₁ * (ν F₁).toReal⁻¹ ≤
      partitionLowerBound ν f F₂ * (ν F₂).toReal⁻¹ := by
  classical
  have hF₁pos : 0 < ν F₁ := hF₂pos.trans_le (measure_mono hsub)
  have hc₁ : 0 < (ν F₁).toReal := ENNReal.toReal_pos hF₁pos.ne' (measure_lt_top ν F₁).ne
  have hc₂ : 0 < (ν F₂).toReal := ENNReal.toReal_pos hF₂pos.ne' (measure_lt_top ν F₂).ne
  let t : ℝ := (partitionLowerBound ν f F₁ * (ν F₁).toReal⁻¹) * (ν F₂).toReal
  have ht0 : 0 ≤ t := mul_nonneg
    (mul_nonneg (partitionLowerBound_props hf0 hf1 hF₁m).1 (inv_nonneg.mpr hc₁.le)) hc₂.le
  have hnull₁ : ν {x ∈ F₁ | f x < partitionLowerBound ν f F₁ * (ν F₁).toReal⁻¹} = 0 := by
    have hle := (partitionLowerBound_props hf0 hf1 hF₁m).2.2; rw [ae_iff] at hle
    refine measure_mono_null (fun x ⟨hxF₁, hxlt⟩ ↦ ?_) hle
    have hpd : partitionDensity ν F₁ x = (ν F₁).toReal⁻¹ := by
      rw [partitionDensity_def, ite_eq_left ⟨hF₁pos, measure_lt_top ν F₁⟩, ite_eq_left hxF₁]
    simp only [Set.mem_ofPred_eq, not_le, hpd]; exact hxlt
  have hnull₂ : ν {x ∈ F₂ | f x < t * (ν F₂).toReal⁻¹} = 0 := by
    rw [show t * (ν F₂).toReal⁻¹ = partitionLowerBound ν f F₁ * (ν F₁).toReal⁻¹ by
      dsimp [t]; rw [mul_assoc, mul_inv_cancel₀ hc₂.ne', mul_one]]
    exact measure_mono_null (fun x ⟨hxF₂, hxlt⟩ ↦ by exact ⟨hsub hxF₂, hxlt⟩) hnull₁
  have ht_le : t ≤ partitionLowerBound ν f F₂ := by
    rw [partitionLowerBound_def, ite_eq_left ⟨hF₂pos, measure_lt_top ν F₂⟩]
    exact le_csSup ⟨1, fun _ ⟨hu0, hunull⟩ ↦ partitionLowerBound_bdd hf1 hF₂m hF₂pos hu0 hunull⟩
      ⟨ht0, hnull₂⟩
  calc partitionLowerBound ν f F₁ * (ν F₁).toReal⁻¹ = t * (ν F₂).toReal⁻¹ := by
        dsimp [t]; rw [mul_assoc, mul_inv_cancel₀ hc₂.ne', mul_one]
    _ ≤ partitionLowerBound ν f F₂ * (ν F₂).toReal⁻¹ :=
        mul_le_mul_of_nonneg_right ht_le (inv_nonneg.mpr hc₂.le)

private lemma sum_mul_partitionDensity_eq {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {m : ℕ} {G : Fin m → Set S}
    (hdisj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (c : Fin m → ℝ) {x : S} {j₀ : Fin m} (hx : x ∈ G j₀) (hpos : 0 < ν (G j₀)) :
    (∑ j : Fin m, c j * partitionDensity ν (G j) x) = c j₀ * (ν (G j₀)).toReal⁻¹ := by
  classical
  rw [Finset.sum_eq_single j₀]
  · simp [partitionDensity_def, hpos, measure_lt_top ν (G j₀), hx]
  · intro j _ hj
    have hnot : x ∉ G j := fun h ↦ (hdisj hj).le_bot ⟨h, hx⟩
    simp [partitionDensity_def, hnot]
  · intro hm; exact (hm (Finset.mem_univ j₀)).elim

private lemma ae_mem_cell_pos {S : Type*} [MeasurableSpace S] (ν : Measure S) {m : ℕ}
    (G : Fin m → Set S) : ∀ᵐ x ∂ν, ∀ j : Fin m, x ∈ G j → 0 < ν (G j) := by
  rw [ae_all_iff]; intro j
  by_cases hj : ν (G j) = 0
  · rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hj
    simp only [Set.mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hx; exact hx.1
  · exact ae_of_all _ fun _ _ ↦ pos_iff_ne_zero.mpr hj

/-- Along a nested sequence of measurable finite partitions, `partitionApproxDensity` forms a
monotone nondecreasing sequence bounded above almost everywhere by `f`. -/
theorem partitionApproxDensity_ae_mono_le {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1) {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S}
    (hFm : ∀ n j, MeasurableSet (F n j))
    (hF_disj : ∀ n, Pairwise (fun i j ↦ Disjoint (F n i) (F n j)))
    (hF_cover : ∀ n, ⋃ j, F n j = Set.univ)
    (hF_nested : ∀ n (j : Fin (k (n + 1))), ∃ i : Fin (k n), F (n + 1) j ⊆ F n i) (n : ℕ) :
    partitionApproxDensity ν f k F n ≤ᵐ[ν] partitionApproxDensity ν f k F (n + 1) ∧
      partitionApproxDensity ν f k F n ≤ᵐ[ν] f := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_mem_cell_pos ν (F (n + 1))] with x hxpos
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((hF_cover (n + 1)).symm ▸ Set.mem_univ x)
    obtain ⟨i, hsub⟩ := hF_nested n j
    have hj_pos : 0 < ν (F (n + 1) j) := hxpos j hj
    rw [partitionApproxDensity_def, sum_mul_partitionDensity_eq (hF_disj n) _ (hsub hj)
        (hj_pos.trans_le (measure_mono hsub)),
      partitionApproxDensity_def, sum_mul_partitionDensity_eq (hF_disj (n + 1)) _ hj hj_pos]
    exact partitionLowerBound_mono_of_subset hf0 hf1 (hFm n i) (hFm (n + 1) j) hsub hj_pos
  · classical
    filter_upwards [ae_all_iff.mpr fun j ↦ (partitionLowerBound_props hf0 hf1 (hFm n j)).2.2]
      with x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((hF_cover n).symm ▸ Set.mem_univ x)
    rw [partitionApproxDensity_def, Finset.sum_eq_single j (fun j' _ hj' ↦ by
      have hnot : x ∉ F n j' := fun h ↦ (hF_disj n hj').le_bot ⟨h, hj⟩
      simp [partitionDensity_def, hnot]) (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
    exact hx j

/-- Positive-measure cell distribution `Q_{(n, j)} = ν.withDensity (ofReal ∘ g_{n, j})` indexed
by `E(ν) = {(n, j) | ν(F_{n, j}) > 0}` along a sequence of finite partitions `F`. -/
def filtrationCellMeasure {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {k : ℕ → ℕ} (F : ∀ n, Fin (k n) → Set S)
    (p : {p : Σ n : ℕ, Fin (k n) // 0 < ν (F p.1 p.2)}) : Measure S :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (partitionDensity ν (F p.1.1 p.1.2) x))

/-- Unfolding lemma for `filtrationCellMeasure`. -/
theorem filtrationCellMeasure_def {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {k : ℕ → ℕ} (F : ∀ n, Fin (k n) → Set S)
    (p : {p : Σ n : ℕ, Fin (k n) // 0 < ν (F p.1 p.2)}) :
    filtrationCellMeasure ν F p =
      ν.withDensity (fun x ↦ ENNReal.ofReal (partitionDensity ν (F p.1.1 p.1.2) x)) := rfl

/-- Every positive-measure cell distribution `filtrationCellMeasure ν F p` for a finite measure
`ν` and measurable partition cells is a probability measure. -/
theorem isProbabilityMeasure_filtrationCellMeasure {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S}
    (hFm : ∀ n j, MeasurableSet (F n j))
    (p : {p : Σ n : ℕ, Fin (k n) // 0 < ν (F p.1 p.2)}) :
    IsProbabilityMeasure (filtrationCellMeasure ν F p) := by
  rcases p with ⟨⟨n, j⟩, hjpos⟩
  refine ⟨?_⟩
  classical
  have hjlt : ν (F n j) < ⊤ := measure_lt_top ν (F n j)
  rw [filtrationCellMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : (fun x ↦ ENNReal.ofReal (partitionDensity ν (F n j) x)) =
      (F n j).indicator (fun _ ↦ ENNReal.ofReal (ν (F n j)).toReal⁻¹) := by
    ext x; rw [partitionDensity_def, ite_eq_left ⟨hjpos, hjlt⟩]; by_cases hx : x ∈ F n j
    · simp [hx]
    · simp [hx]
  rw [heq, lintegral_indicator (hFm n j), lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hjpos.ne' hjlt.ne),
    ENNReal.ofReal_toReal hjlt.ne, ENNReal.inv_mul_cancel hjpos.ne' hjlt.ne]

/-- If the `L¹(ν)` approximation error `∫ x, f x - f_n x ∂ν` converges to `0` along a nested
finite-partition filtration, then `μ = ν.withDensity (ofReal ∘ f)` decomposes explicitly as a
discrete probability mixture over the cell distributions `filtrationCellMeasure ν F`. -/
theorem eq_sum_filtrationCellMeasure_of_tendsto {S : Type*} [MeasurableSpace S]
    {ν μ : Measure S} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f)
    (hμ : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S}
    (hFm : ∀ n j, MeasurableSet (F n j))
    (hF_disj : ∀ n, Pairwise (fun i j ↦ Disjoint (F n i) (F n j)))
    (hF_cover : ∀ n, ⋃ j, F n j = Set.univ)
    (hF_nested : ∀ n (j : Fin (k (n + 1))), ∃ i : Fin (k n), F (n + 1) j ⊆ F n i)
    (htend : Tendsto (fun n ↦ ∫ x, f x - partitionApproxDensity ν f k F n x ∂ν) atTop (𝓝 0)) :
    ∃ d : {p : Σ n : ℕ, Fin (k n) // 0 < ν (F p.1 p.2)} → ℝ,
      (∀ p, 0 ≤ d p) ∧ HasSum d 1 ∧
        μ = Measure.sum (fun p ↦ ENNReal.ofReal (d p) • filtrationCellMeasure ν F p) := by
  have hf1 : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1 := by
    have hu := (‹IsProbabilityMeasure μ›).measure_univ
    rwa [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hf_int : Integrable f ν := ⟨hfm.aestronglyMeasurable, by
    have hae : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 x)]
    change (∫⁻ x, ‖f x‖ₑ ∂ν) < ⊤
    rw [hae, hf1]; exact ENNReal.one_lt_top⟩
  have hfn_meas : ∀ n, Measurable (partitionApproxDensity ν f k F n) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_partitionDensity ν (hFm n j))
  have hfn_nn := partitionApproxDensity_nonneg hf0 hf1 hFm
  have hfn_mono_le := partitionApproxDensity_ae_mono_le hf0 hf1 hFm hF_disj hF_cover hF_nested
  have hfn_int : ∀ n, Integrable (partitionApproxDensity ν f k F n) ν := fun n ↦
    hf_int.mono' (hfn_meas n).aestronglyMeasurable ((hfn_mono_le n).2.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (hfn_nn n x)]; exact hx)
  let E := {p : Σ n : ℕ, Fin (k n) // 0 < ν (F p.1 p.2)}
  let Q : E → Measure S := filtrationCellMeasure ν F
  have hQ : ∀ p : E, IsProbabilityMeasure (Q p) := isProbabilityMeasure_filtrationCellMeasure ν hFm
  classical
  let parent : ∀ n (j : Fin (k (n + 1))), Fin (k n) := fun n j ↦ (hF_nested n j).choose
  let d : E → ℝ := fun ⟨⟨n, j⟩, _⟩ ↦ match n with
    | 0 => partitionLowerBound ν f (F 0 j)
    | m + 1 => partitionLowerBound ν f (F (m + 1) j) -
        (partitionLowerBound ν f (F m (parent m j)) * (ν (F m (parent m j))).toReal⁻¹) *
          (ν (F (m + 1) j)).toReal
  have hd0 : ∀ p : E, 0 ≤ d p := fun ⟨⟨n, j⟩, hjpos⟩ ↦ by
    cases n with
    | zero => exact (partitionLowerBound_props hf0 hf1 (hFm 0 j)).1
    | succ m =>
      have hc : 0 < (ν (F (m + 1) j)).toReal :=
        ENNReal.toReal_pos hjpos.ne' (measure_lt_top ν (F (m + 1) j)).ne
      have hmul := mul_le_mul_of_nonneg_right (partitionLowerBound_mono_of_subset hf0 hf1
        (hFm m (parent m j)) (hFm (m + 1) j) (hF_nested m j).choose_spec hjpos) hc.le
      change 0 ≤ partitionLowerBound ν f (F (m + 1) j) -
        (partitionLowerBound ν f (F m (parent m j)) * (ν (F m (parent m j))).toReal⁻¹) *
          (ν (F (m + 1) j)).toReal
      rw [mul_assoc (partitionLowerBound ν f (F (m + 1) j)), inv_mul_cancel₀ hc.ne', mul_one]
        at hmul
      exact sub_nonneg.mpr hmul
  have hstep_eq : ∀ m, (fun x ↦ ∑ j : Fin (k (m + 1)), if h : 0 < ν (F (m + 1) j) then
        d ⟨⟨m + 1, j⟩, h⟩ * partitionDensity ν (F (m + 1) j) x else 0) =ᵐ[ν]
      fun x ↦ partitionApproxDensity ν f k F (m + 1) x - partitionApproxDensity ν f k F m x :=
    fun m ↦ by
      filter_upwards [ae_mem_cell_pos ν (F (m + 1))] with x hxpos
      obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp ((hF_cover (m + 1)).symm ▸ Set.mem_univ x)
      have hj₀pos : 0 < ν (F (m + 1) j₀) := hxpos j₀ hj₀
      have hc₀ : 0 < (ν (F (m + 1) j₀)).toReal :=
        ENNReal.toReal_pos hj₀pos.ne' (measure_lt_top ν (F (m + 1) j₀)).ne
      have h_lhs : (∑ j : Fin (k (m + 1)), if h : 0 < ν (F (m + 1) j) then
            d ⟨⟨m + 1, j⟩, h⟩ * partitionDensity ν (F (m + 1) j) x else 0) =
          d ⟨⟨m + 1, j₀⟩, hj₀pos⟩ * (ν (F (m + 1) j₀)).toReal⁻¹ := by
        have h_ite : ∀ j, (if h : 0 < ν (F (m + 1) j) then
            d ⟨⟨m + 1, j⟩, h⟩ * partitionDensity ν (F (m + 1) j) x else 0) =
            (if h : 0 < ν (F (m + 1) j) then d ⟨⟨m + 1, j⟩, h⟩ else 0) *
              partitionDensity ν (F (m + 1) j) x := fun j ↦ by split_ifs <;> simp
        simp_rw [h_ite]
        have heq := sum_mul_partitionDensity_eq (hF_disj (m + 1))
          (fun j ↦ if h : 0 < ν (F (m + 1) j) then d ⟨⟨m + 1, j⟩, h⟩ else 0) hj₀ hj₀pos
        simpa only [hj₀pos, ↓reduceDIte] using heq
      rw [h_lhs, partitionApproxDensity_def, partitionApproxDensity_def,
        sum_mul_partitionDensity_eq (hF_disj (m + 1)) _ hj₀ hj₀pos,
        sum_mul_partitionDensity_eq (hF_disj m) _ ((hF_nested m j₀).choose_spec hj₀)
          (hj₀pos.trans_le (measure_mono (hF_nested m j₀).choose_spec))]
      dsimp only [d]
      rw [sub_mul, mul_assoc _ (ν (F (m + 1) j₀)).toReal, mul_inv_cancel₀ hc₀.ne', mul_one]
  let box : ℕ → Finset E := fun N ↦
    ((Finset.range (N + 1)).sigma fun n ↦ Finset.univ).subtype
      fun p : Σ n : ℕ, Fin (k n) ↦ 0 < ν (F p.1 p.2)
  have hbox_sum : ∀ (N : ℕ) {A : Set S}, MeasurableSet A →
      ∑ p ∈ box N, ENNReal.ofReal (d p) * Q p A =
        ∫⁻ x in A, ENNReal.ofReal (partitionApproxDensity ν f k F N x) ∂ν := fun N {A} hA ↦ by
    have hlayer : ∀ n : ℕ, (∑ j : Fin (k n), if h : 0 < ν (F n j) then
          ENNReal.ofReal (d ⟨⟨n, j⟩, h⟩) * Q ⟨⟨n, j⟩, h⟩ A else 0) =
        ∫⁻ x in A, ENNReal.ofReal (∑ j : Fin (k n), if h : 0 < ν (F n j) then
          d ⟨⟨n, j⟩, h⟩ * partitionDensity ν (F n j) x else 0) ∂ν := fun n ↦ by
      have hterm : ∀ j : Fin (k n), (if h : 0 < ν (F n j) then
            ENNReal.ofReal (d ⟨⟨n, j⟩, h⟩) * Q ⟨⟨n, j⟩, h⟩ A else 0) =
          ∫⁻ x in A, ENNReal.ofReal (if h : 0 < ν (F n j) then
            d ⟨⟨n, j⟩, h⟩ * partitionDensity ν (F n j) x else 0) ∂ν := fun j ↦ by
        by_cases hj : 0 < ν (F n j)
        · simp only [hj, ↓reduceDIte, Q, filtrationCellMeasure_def, withDensity_apply _ hA]
          rw [← lintegral_const_mul _ (measurable_partitionDensity ν (hFm n j)).ennreal_ofReal]
          exact setLIntegral_congr_fun hA fun x _ ↦ by rw [ENNReal.ofReal_mul (hd0 ⟨⟨n, j⟩, hj⟩)]
        · simp [hj]
      simp_rw [hterm]
      rw [← lintegral_finsetSum Finset.univ (fun j _ ↦ by
        split_ifs
        exacts [((measurable_partitionDensity ν (hFm n j)).const_mul _).ennreal_ofReal,
          measurable_const])]
      refine setLIntegral_congr_fun hA fun x _ ↦ (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ ?_).symm
      split_ifs with hj
      exacts [mul_nonneg (hd0 ⟨⟨n, j⟩, hj⟩) (partitionDensity_nonneg ν (F n j) x), le_rfl]
    have hsum_eq : ∀ M : ℕ, ∑ p ∈ box M, ENNReal.ofReal (d p) * Q p A =
        ∑ n ∈ Finset.range (M + 1), ∑ j : Fin (k n),
          if h : 0 < ν (F n j) then ENNReal.ofReal (d ⟨⟨n, j⟩, h⟩) * Q ⟨⟨n, j⟩, h⟩ A else 0 :=
      fun M ↦ by
        dsimp only [box]
        have heq1 : ∑ p ∈ ((Finset.range (M + 1)).sigma fun n ↦ Finset.univ).subtype
            (fun p : Σ n : ℕ, Fin (k n) ↦ 0 < ν (F p.1 p.2)), ENNReal.ofReal (d p) * Q p A =
            ∑ p ∈ (Finset.range (M + 1)).sigma (fun n ↦ Finset.univ) with 0 < ν (F p.1 p.2),
              if h : 0 < ν (F p.1 p.2) then ENNReal.ofReal (d ⟨p, h⟩) * Q ⟨p, h⟩ A else 0 := by
          rw [← Finset.sum_subtype_eq_sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [dite_eq_left p.2]
        rw [heq1, Finset.sum_filter]
        rw [Finset.sum_sigma (s := Finset.range (M + 1)) (t := fun _ ↦ Finset.univ)
          (f := fun p : Σ n : ℕ, Fin (k n) ↦ if 0 < ν (F p.1 p.2) then
            if h : 0 < ν (F p.1 p.2) then ENNReal.ofReal (d ⟨p, h⟩) * Q ⟨p, h⟩ A else 0
          else 0)]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 0 < ν (F n j)
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj, dite_eq_right hj]
    rw [hsum_eq N]; simp_rw [hlayer]
    induction N with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton]
      refine setLIntegral_congr_fun hA fun x _ ↦ congrArg ENNReal.ofReal ?_
      rw [partitionApproxDensity_def]
      exact Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hj
        exacts [rfl, by simp [partitionDensity_def, hj]]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← lintegral_add_left (hfn_meas m).ennreal_ofReal]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (hstep_eq m), ae_restrict_of_ae
        ((hfn_mono_le m).1.mono fun _ hx ↦ sub_nonneg.mpr hx)] with x hx1 hx2
      rw [hx1, ← ENNReal.ofReal_add (hfn_nn m x) hx2, add_sub_cancel]
  let μ' : Measure S := Measure.sum fun p : E ↦ ENNReal.ofReal (d p) • Q p
  have hμ'_apply : ∀ {A : Set S}, MeasurableSet A →
      μ' A = ⨆ N, ∑ p ∈ box N, ENNReal.ofReal (d p) * Q p A := fun hA ↦ by
    rw [measure_sum_ofReal_smul_apply Q d hA]
    exact tsum_eq_iSup_sum' box fun s ↦ ⟨s.sup fun p : E ↦ p.1.1, fun p hp ↦ by
      rw [Finset.mem_subtype, Finset.mem_sigma, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun q : E ↦ q.1.1) hp), Finset.mem_univ _⟩⟩
  have hμ'_le : ∀ {A : Set S}, MeasurableSet A → μ' A ≤ μ A := fun {A} hA ↦ by
    rw [hμ'_apply hA]; refine iSup_le fun N ↦ ?_
    rw [hbox_sum N hA, hμ, withDensity_apply _ hA]
    exact setLIntegral_mono_ae' hA ((hfn_mono_le N).2.mono fun _ hx _ ↦ ENNReal.ofReal_le_ofReal hx)
  have hμ'_univ : μ' Set.univ = 1 := by
    have hf_eq1 : ∫ x, f x ∂ν = 1 := by
      have h1 : ENNReal.ofReal (∫ x, f x ∂ν) = ENNReal.ofReal 1 := by
        rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf0), hf1, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf0) zero_le_one).mp h1
    have h_tend : Tendsto (fun N ↦ ∑ p ∈ box N, ENNReal.ofReal (d p) * Q p Set.univ)
        atTop (𝓝 1) := by
      have hfn_t : Tendsto (fun n ↦ ∫ x, partitionApproxDensity ν f k F n x ∂ν) atTop (𝓝 1) := by
        have hsub : (fun n ↦ ∫ x, partitionApproxDensity ν f k F n x ∂ν) =
            fun n ↦ 1 - ∫ x, f x - partitionApproxDensity ν f k F n x ∂ν := by
          ext n; rw [integral_sub hf_int (hfn_int n), hf_eq1]; ring
        rw [hsub]; simpa using tendsto_const_nhds.sub htend
      rw [← ENNReal.ofReal_one]
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hfn_t).congr fun N ↦ ?_
      rw [Function.comp_apply, hbox_sum N MeasurableSet.univ, Measure.restrict_univ,
        ofReal_integral_eq_lintegral_ofReal (hfn_int N) (ae_of_all _ (hfn_nn N))]
    refine le_antisymm ((hμ'_le MeasurableSet.univ).trans_eq measure_univ) ?_
    rw [hμ'_apply MeasurableSet.univ]
    exact le_of_tendsto' h_tend fun N ↦ le_iSup
      (fun M ↦ ∑ p ∈ box M, ENNReal.ofReal (d p) * Q p Set.univ) N
  have hsum_d1 : HasSum d 1 := by
    refine hasSum_of_tsum_ofReal hd0 zero_le_one ?_
    have hu := hμ'_univ
    rw [measure_sum_ofReal_smul_apply Q d MeasurableSet.univ] at hu
    simp_rw [fun p ↦ (hQ p).measure_univ, mul_one] at hu
    rwa [ENNReal.ofReal_one]
  refine ⟨d, hd0, hsum_d1, ?_⟩
  ext A hA; change μ A = μ' A; refine le_antisymm ?_ (hμ'_le hA)
  by_contra hlt; push Not at hlt
  have h1 : μ' A + μ' Aᶜ < μ A + μ Aᶜ :=
    ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp [hμ'_univ])
      (measure_mono (Set.subset_univ Aᶜ))) hlt (hμ'_le hA.compl)
  rw [measure_add_measure_compl hA (μ := μ'), measure_add_measure_compl hA (μ := μ),
    hμ'_univ, (‹IsProbabilityMeasure μ›).measure_univ] at h1
  exact lt_irrefl 1 h1

/-- Any parametric family `P : Θ → Measure S` of probability measures `P θ = ν.withDensity
(ofReal ∘ f θ)` whose `L¹(ν)` approximation error along a common nested finite-partition
filtration `(F n)` converges to `0` admits a discrete mixture representation over
`filtrationCellMeasure ν F`. -/
theorem hasDiscreteMixtureRepr_of_filtration_tendsto {Θ S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν]
    {P : Θ → Measure S} (hP : ∀ θ, IsProbabilityMeasure (P θ))
    {f : Θ → S → ℝ} (hf0 : ∀ θ x, 0 ≤ f θ x) (hfm : ∀ θ, Measurable (f θ))
    (hP_eq : ∀ θ, P θ = ν.withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S}
    (hFm : ∀ n j, MeasurableSet (F n j))
    (hF_disj : ∀ n, Pairwise (fun i j ↦ Disjoint (F n i) (F n j)))
    (hF_cover : ∀ n, ⋃ j, F n j = Set.univ)
    (hF_nested : ∀ n (j : Fin (k (n + 1))), ∃ i : Fin (k n), F (n + 1) j ⊆ F n i)
    (htend : ∀ θ,
      Tendsto (fun n ↦ ∫ x, f θ x - partitionApproxDensity ν (f θ) k F n x ∂ν) atTop (𝓝 0)) :
    HasDiscreteMixtureRepr P := by
  have hex : ∀ θ, ∃ d : {p : Σ n : ℕ, Fin (k n) // 0 < ν (F p.1 p.2)} → ℝ,
      (∀ p, 0 ≤ d p) ∧ HasSum d 1 ∧
        P θ = Measure.sum (fun p ↦ ENNReal.ofReal (d p) • filtrationCellMeasure ν F p) :=
    fun θ ↦ @eq_sum_filtrationCellMeasure_of_tendsto S _ ν (P θ) _ (hP θ) (f θ) (hf0 θ)
      (hfm θ) (hP_eq θ) k F hFm hF_disj hF_cover hF_nested (htend θ)
  choose w hw0 hw1 hw_eq using hex
  exact ⟨{p : Σ n : ℕ, Fin (k n) // 0 < ν (F p.1 p.2)}, inferInstance,
    filtrationCellMeasure ν F, w, isProbabilityMeasure_filtrationCellMeasure ν hFm,
    hw0, hw1, hw_eq⟩

end Papers.arxiv_2206_11094
