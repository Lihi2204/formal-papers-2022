module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10309.Defs

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Empirical Count Multisets, Chernoff Half-Space Covers, and $L^\infty$ Grid Discretization

This module develops the probabilistic discretization and empirical covering machinery for positive
empirical processes in Jinyoung Park and Huy Tuan Pham, *On a conjecture of Talagrand on selector
processes and a consequence on positive empirical processes*
(`main.tex`), all inside `namespace Papers.arxiv_2204_10309`
without `[DecidableEq]` or spurious measurable-space assumptions on finite bin types in public
signatures:

1. **Empirical count multisets and multinomial pushforwards**: coordinatewise multiplicities
   `Papers.arxiv_2204_10309.empiricalCount` on `Fin N → X`, equivalence invariance
   `Papers.arxiv_2204_10309.empiricalCount_comp_equiv`, total and weighted fiber-sum identities
   (`Papers.arxiv_2204_10309.sum_empiricalCount`,
   `Papers.arxiv_2204_10309.sum_empiricalCount_mul`), the finite-fiber probability simplex
   `Papers.arxiv_2204_10309.pushforwardSimplex`, and
   `Papers.arxiv_2204_10309.hasLaw_empiricalCount_comp_of_iIndepFun`.
2. **Log-likelihood Chernoff half-space covers**: the single-multiset empirical half-space
   witness `Papers.arxiv_2204_10309.exists_empirical_halfspace_of_pruned_multiset` (guarding
   zero-mass cells so $t > 0$ holds strictly without totalized `Real.log 0 = 0`), lifted via
   pruning to
   `Papers.arxiv_2204_10309.exists_empirical_halfspace_cover_of_hasMultisetCoverOfCostLe`.
3. **Symmetric tuple witness sets**: the multiset fiber tuple set
   `Papers.arxiv_2204_10309.multisetTupleSet` on `Fin k → 𝕋`, symmetry
   `Papers.arxiv_2204_10309.isSymmetricTupleSet_multisetTupleSet`, measurability
   `Papers.arxiv_2204_10309.measurableSet_multisetTupleSet`, strictly monotone subtuple extraction
   `Papers.arxiv_2204_10309.exists_strictMono_mem_multisetTupleSet`, and exact product-measure
   probability `Papers.arxiv_2204_10309.measureReal_pi_multisetTupleSet`.
4. **$L^\infty(\nu)$ $\varepsilon$-grid discretization and `[Nontrivial]` witnesses**: the uniform
   measurable $\varepsilon$-grid reduction
   `Papers.arxiv_2204_10309.exists_measurable_grid_discretization` for finite nonempty families of
   nonnegative $L^\infty(\nu)$ functions, plus concrete `[Nontrivial]` positive and negative
   witnesses on `Fin 2`.

## Main declarations

- `Papers.arxiv_2204_10309.empiricalCount`, `Papers.arxiv_2204_10309.empiricalCount_def`,
  `Papers.arxiv_2204_10309.empiricalCount_eq_zero_iff`,
  `Papers.arxiv_2204_10309.empiricalCount_ne_zero_iff`,
  `Papers.arxiv_2204_10309.empiricalCount_comp_equiv`,
  `Papers.arxiv_2204_10309.sum_empiricalCount`,
  `Papers.arxiv_2204_10309.sum_empiricalCount_mul`.
- `Papers.arxiv_2204_10309.pushforwardSimplex`,
  `Papers.arxiv_2204_10309.pushforwardSimplex_def`,
  `Papers.arxiv_2204_10309.pushforwardSimplex_weights_coe`,
  `Papers.arxiv_2204_10309.pushforwardSimplex_weights_ennreal`,
  `Papers.arxiv_2204_10309.hasLaw_empiricalCount_comp_of_iIndepFun`.
- `Papers.arxiv_2204_10309.exists_empirical_halfspace_of_pruned_multiset`,
  `Papers.arxiv_2204_10309.exists_empirical_halfspace_cover_of_hasMultisetCoverOfCostLe`.
- `Papers.arxiv_2204_10309.multisetTupleSet`, `Papers.arxiv_2204_10309.multisetTupleSet_def`,
  `Papers.arxiv_2204_10309.mem_multisetTupleSet_iff`,
  `Papers.arxiv_2204_10309.isSymmetricTupleSet_multisetTupleSet`,
  `Papers.arxiv_2204_10309.measurableSet_multisetTupleSet`,
  `Papers.arxiv_2204_10309.exists_strictMono_mem_multisetTupleSet`,
  `Papers.arxiv_2204_10309.measureReal_pi_multisetTupleSet`.
- `Papers.arxiv_2204_10309.exists_measurable_grid_discretization`,
  `Papers.arxiv_2204_10309.empiricalCount_id_fin_two`,
  `Papers.arxiv_2204_10309.empiricalCount_const_zero_fin_two`,
  `Papers.arxiv_2204_10309.mem_multisetTupleSet_id_fin_two`,
  `Papers.arxiv_2204_10309.not_mem_multisetTupleSet_const_zero_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.1–3.2 (`lines 626–630, 655–658`): `Papers.arxiv_2204_10309.empiricalCount`,
  `Papers.arxiv_2204_10309.empiricalCount_comp_equiv`,
  `Papers.arxiv_2204_10309.sum_empiricalCount`,
  `Papers.arxiv_2204_10309.sum_empiricalCount_mul`,
  `Papers.arxiv_2204_10309.pushforwardSimplex`,
  `Papers.arxiv_2204_10309.hasLaw_empiricalCount_comp_of_iIndepFun`.
- Section 3.2 (`lines 668–707`, `\eqref{eq:tildeH}`, `\eqref{eq:E}`,
  `\eqref{eq.final-H}`): `Papers.arxiv_2204_10309.exists_empirical_halfspace_of_pruned_multiset`,
  `Papers.arxiv_2204_10309.exists_empirical_halfspace_cover_of_hasMultisetCoverOfCostLe`.
- Section 3.2 (`lines 723–729`): `Papers.arxiv_2204_10309.multisetTupleSet`,
  `Papers.arxiv_2204_10309.isSymmetricTupleSet_multisetTupleSet`,
  `Papers.arxiv_2204_10309.measurableSet_multisetTupleSet`,
  `Papers.arxiv_2204_10309.exists_strictMono_mem_multisetTupleSet`,
  `Papers.arxiv_2204_10309.measureReal_pi_multisetTupleSet`.
- Section 3.2 (`lines 649–654, 709–716`, `\eqref{bound-eps}`):
  `Papers.arxiv_2204_10309.exists_measurable_grid_discretization`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal

/-! ### 1. Empirical Count Multisets and Multinomial Pushforward Laws -/

section EmpiricalCount

/-- Empirical multiplicity of $a \in X$ in a sample tuple $x : \mathrm{Fin}\;N \to X$, defined as
the cardinality $\{i : \mathrm{Fin}\;N \mid x(i) = a\}.\mathrm{ncard}$ without `[DecidableEq X]`. -/
def empiricalCount {X : Type*} {N : ℕ} (x : Fin N → X) (a : X) : ℕ :=
  {i : Fin N | x i = a}.ncard
/-- Definitional expansion of `empiricalCount`. -/
lemma empiricalCount_def {X : Type*} {N : ℕ} (x : Fin N → X) (a : X) :
    empiricalCount x a = {i : Fin N | x i = a}.ncard := by rfl

/-- The empirical count of $a$ in $x$ is zero if and only if $x(i) \ne a$ for all indices $i$. -/
@[simp, grind =]
theorem empiricalCount_eq_zero_iff {X : Type*} {N : ℕ} {x : Fin N → X} {a : X} :
    empiricalCount x a = 0 ↔ ∀ i : Fin N, x i ≠ a := by
  rw [empiricalCount_def, Set.ncard_eq_zero (s := {i : Fin N | x i = a}) (Set.toFinite _),
    Set.eq_empty_iff_forall_notMem]
  simp
/-- The empirical count of $a$ in $x$ is nonzero if and only if $a$ occurs at some index $i$. -/
theorem empiricalCount_ne_zero_iff {X : Type*} {N : ℕ} {x : Fin N → X} {a : X} :
    empiricalCount x a ≠ 0 ↔ ∃ i : Fin N, x i = a := by
  rw [ne_eq, empiricalCount_eq_zero_iff]; push Not; rfl

/-- Precomposing a sample tuple with any index equivalence $\sigma : \mathrm{Fin}\;M \simeq
\mathrm{Fin}\;N$ preserves `empiricalCount`. -/
@[simp, grind =]
theorem empiricalCount_comp_equiv {X : Type*} {M N : ℕ} (x : Fin N → X) (σ : Fin M ≃ Fin N) :
    empiricalCount (x ∘ σ) = empiricalCount x := by
  funext a
  rw [empiricalCount_def, empiricalCount_def]
  have himg : (⇑σ '' {i : Fin M | x (σ i) = a}) = {j : Fin N | x j = a} := by
    ext j
    refine ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩⟩
    simpa [Set.mem_ofPred_eq] using hj
  rw [← himg, Set.ncard_image_of_injective _ σ.injective]; rfl

/-- On a finite type $X$, the coordinates of `empiricalCount x` sum to the sample size $N$. -/
theorem sum_empiricalCount {X : Type*} [Fintype X] {N : ℕ} (x : Fin N → X) :
    ∑ a : X, empiricalCount x a = N := by
  classical
  have hcard : ∀ a : X, empiricalCount x a = #(Finset.univ.filter fun i : Fin N ↦ x i = a) := by
    intro a; rw [empiricalCount_def, ← Set.ncard_coe_finset]; congr 1; ext i; simp
  simp_rw [hcard]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset X)) (f := x)
    (fun i _ ↦ Finset.mem_univ (x i))
  simpa using hfib.symm

/-- Weighted fiber sum identity: summing `(empiricalCount x a : ℝ) * w a` over $a \in X$ equals the
sample sum $\sum_{i : \mathrm{Fin}\;N} w(x(i))$. -/
theorem sum_empiricalCount_mul {X : Type*} [Fintype X] {N : ℕ} (x : Fin N → X) (w : X → ℝ) :
    ∑ a : X, (empiricalCount x a : ℝ) * w a = ∑ i : Fin N, w (x i) := by
  classical
  have hcard : ∀ a : X, (empiricalCount x a : ℝ) * w a =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i = a), w (x i) := by
    intro a
    have hnc : empiricalCount x a = #(Finset.univ.filter fun i : Fin N ↦ x i = a) := by
      rw [empiricalCount_def, ← Set.ncard_coe_finset]; congr 1; ext i; simp
    rw [hnc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hcard]
  exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (x i)) _

end EmpiricalCount

section PushforwardSimplex

private lemma measurable_of_measurableSet_preimage_singleton {𝕋 X : Type*}
    [MeasurableSpace 𝕋] [Finite X] [MeasurableSpace X] {π : 𝕋 → X}
    (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) : Measurable π := by
  intro s _
  have hs : π ⁻¹' s = ⋃ a ∈ s.toFinite.toFinset, π ⁻¹' {a} := by ext y; simp
  rw [hs]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ hπ a

/-- Probability simplex vector on a finite type $X$ induced by pushing forward a probability
measure $\nu$ on $\mathbb{T}$ along a map $\pi : \mathbb{T} \to X$ with measurable fibers. -/
def pushforwardSimplex {𝕋 X : Type*} [MeasurableSpace 𝕋] [Fintype X]
    (ν : Measure 𝕋) [IsProbabilityMeasure ν] (π : 𝕋 → X)
    (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) : Convexity.StdSimplex ℝ≥0 X where
  weights := Finsupp.equivFunOnFinite.symm fun a : X ↦ (ν (π ⁻¹' {a})).toNNReal
  nonneg := fun _ ↦ bot_le
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply ENNReal.coe_injective
    push_cast
    simp only [ENNReal.coe_toNNReal (measure_ne_top ν _)]
    rw [← measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_iff.mpr fun y ⟨ha, hb⟩ ↦ hab (ha.symm.trans hb))
      (fun a _ ↦ hπ a)]
    have huniv : (⋃ a ∈ (Finset.univ : Finset X), π ⁻¹' {a}) = Set.univ := by ext y; simp
    rw [huniv, measure_univ]
/-- Definitional characterization of the `ℝ≥0` weights of `pushforwardSimplex`. -/
lemma pushforwardSimplex_def {𝕋 X : Type*} [MeasurableSpace 𝕋] [Fintype X]
    (ν : Measure 𝕋) [IsProbabilityMeasure ν] (π : 𝕋 → X)
    (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) (a : X) :
    (pushforwardSimplex ν π hπ).weights a = (ν (π ⁻¹' {a})).toNNReal := by
  simp [pushforwardSimplex]
/-- Real coercion of the $a$-th weight of `pushforwardSimplex ν π hπ` equals
$\nu.\mathrm{real}(\pi^{-1}(\{a\}))$. -/
@[simp, grind =]
theorem pushforwardSimplex_weights_coe {𝕋 X : Type*} [MeasurableSpace 𝕋] [Fintype X]
    (ν : Measure 𝕋) [IsProbabilityMeasure ν] (π : 𝕋 → X)
    (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) (a : X) :
    ((pushforwardSimplex ν π hπ).weights a : ℝ) = ν.real (π ⁻¹' {a}) := by
  rw [pushforwardSimplex_def]; rfl
/-- Extended nonnegative real coercion of the $a$-th weight of `pushforwardSimplex ν π hπ` equals
$\nu(\pi^{-1}(\{a\}))$. -/
@[simp, grind =]
theorem pushforwardSimplex_weights_ennreal {𝕋 X : Type*} [MeasurableSpace 𝕋] [Fintype X]
    (ν : Measure 𝕋) [IsProbabilityMeasure ν] (π : 𝕋 → X)
    (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) (a : X) :
    ((pushforwardSimplex ν π hπ).weights a : ℝ≥0∞) = ν (π ⁻¹' {a}) := by
  rw [pushforwardSimplex_def, ENNReal.coe_toNNReal (measure_ne_top ν _)]

private lemma hasLaw_comp_categoricalMeasure_of_hasLaw {Ω₀ 𝕋 X : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Measure Ω₀} {ν : Measure 𝕋} [IsProbabilityMeasure ν]
    {Z : Ω₀ → 𝕋} (hZ : HasLaw Z ν P) {π : 𝕋 → X}
    (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) :
    HasLaw (fun ω ↦ π (Z ω))
      (TauCeti.Probability.categoricalMeasure (pushforwardSimplex ν π hπ)) P := by
  have hmeas_π : Measurable π := measurable_of_measurableSet_preimage_singleton hπ
  have hmap_π : ν.map π = TauCeti.Probability.categoricalMeasure (pushforwardSimplex ν π hπ) := by
    refine Measure.ext_of_singleton fun a ↦ ?_
    rw [Measure.map_apply hmeas_π (measurableSet_singleton a),
      TauCeti.Probability.categoricalMeasure_singleton, pushforwardSimplex_weights_ennreal]
  exact HasLaw.comp ⟨hmeas_π.aemeasurable, hmap_π⟩ hZ

/-- For an independent family $Y : \mathrm{Fin}\;N \to \Omega_0 \to \mathbb{T}$ with common law
$\nu$ under $P$ and any finite-valued map $\pi : \mathbb{T} \to X$ with measurable fibers, the
empirical count vector $\omega \mapsto \mathrm{empiricalCount}(i \mapsto \pi(Y_i(\omega)))$ has law
`TauCeti.Probability.multinomialMeasure N (pushforwardSimplex ν π hπ)`. -/
theorem hasLaw_empiricalCount_comp_of_iIndepFun {Ω₀ 𝕋 X : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] [Fintype X]
    {P : Measure Ω₀} {ν : Measure 𝕋} [IsProbabilityMeasure ν] {N : ℕ}
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {π : 𝕋 → X} (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) :
    HasLaw (fun ω ↦ empiricalCount (fun i : Fin N ↦ π (Y i ω)))
      (TauCeti.Probability.multinomialMeasure N (pushforwardSimplex ν π hπ)) P := by
  classical
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hmeas_π : Measurable π := measurable_of_measurableSet_preimage_singleton hπ
  have hind_X : iIndepFun (fun i ω ↦ π (Y i ω)) P := hind.comp (fun _ ↦ π) (fun _ ↦ hmeas_π)
  have hX_law : ∀ i : Fin N, HasLaw (fun ω ↦ π (Y i ω))
      (TauCeti.Probability.categoricalMeasure (pushforwardSimplex ν π hπ)) P :=
    fun i ↦ hasLaw_comp_categoricalMeasure_of_hasLaw (hY i) hπ
  have hmult := hind_X.hasLaw_card_filter_multinomialMeasure hX_law (Finset.univ : Finset (Fin N))
  have hcardN : #(Finset.univ : Finset (Fin N)) = N := by simp
  rw [hcardN] at hmult
  have hfun : (fun ω a ↦ #(Finset.univ.filter fun i : Fin N ↦ π (Y i ω) = a)) =
      (fun ω ↦ empiricalCount (fun i : Fin N ↦ π (Y i ω))) := by
    funext ω a; rw [empiricalCount_def, ← Set.ncard_coe_finset]; congr 1; ext i; simp
  rwa [hfun] at hmult

end PushforwardSimplex

/-! ### 2. Log-Likelihood Chernoff Half-Space Cover Construction -/

section ChernoffCover

private lemma chernoff_categorical_pi_tail_le {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {N : ℕ} (hN : 1 ≤ N)
    (μ : Convexity.StdSimplex ℝ≥0 X) (G : X → ℕ)
    (hpos : ∀ a : X, G a ≠ 0 → μ.weights a ≠ 0) :
    let h : X → ℝ := fun a ↦
      if G a = 0 then 0 else Real.log ((G a : ℝ) / ((N : ℝ) * (μ.weights a : ℝ)))
    (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.categoricalMeasure μ).real
      {x : Fin N → X | (∑ a : X, (G a : ℝ) * h a) ≤ ∑ i : Fin N, h (x i)} ≤
      multisetTermWeight (fun a : X ↦ Real.exp 1 * (N : ℝ) * (μ.weights a : ℝ)) G := by
  classical
  intro h
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let t : ℝ := ∑ a : X, (G a : ℝ) * h a
  let Q : Measure (Fin N → X) :=
    Measure.pi fun _ : Fin N ↦ TauCeti.Probability.categoricalMeasure μ
  let S : Set (Fin N → X) := {x : Fin N → X | t ≤ ∑ i : Fin N, h (x i)}
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  let F : (Fin N → X) → ℝ := fun x ↦ Real.exp (∑ i : Fin N, h (x i))
  have hmarkov : Q.real S * Real.exp t ≤ ∫ x, F x ∂Q := by
    have hind_le : S.indicator (fun _ ↦ Real.exp t) ≤ F := fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, F]; exact Real.exp_le_exp.mpr hx
      · simp only [Set.indicator_of_notMem hx, F]; exact (Real.exp_pos _).le
    have hle := integral_mono (μ := Q) Integrable.of_finite Integrable.of_finite hind_le
    rwa [integral_indicator_const _ hS_meas, smul_eq_mul] at hle
  have hF_int : ∫ x, F x ∂Q = (∑ a : X, (μ.weights a : ℝ) * Real.exp (h a)) ^ N := by
    have hF_prod : ∀ x : Fin N → X, F x = ∏ i : Fin N, Real.exp (h (x i)) :=
      fun x ↦ Real.exp_sum Finset.univ fun i ↦ h (x i)
    simp_rw [hF_prod]
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin N) (a : X) ↦ Real.exp (h a))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      TauCeti.Probability.integral_categoricalMeasure, smul_eq_mul]
  have h1d_le : ∑ a : X, (μ.weights a : ℝ) * Real.exp (h a) ≤
      1 + (∑ a : X, (G a : ℝ)) / (N : ℝ) := by
    have hterm : ∀ a : X,
        (μ.weights a : ℝ) * Real.exp (h a) ≤ (μ.weights a : ℝ) + (G a : ℝ) / (N : ℝ) := by
      intro a
      by_cases hGa : G a = 0
      · simp [h, hGa]
      · have hμ_pos : 0 < (μ.weights a : ℝ) :=
          NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hpos a hGa))
        have hratio_pos : 0 < (G a : ℝ) / ((N : ℝ) * (μ.weights a : ℝ)) :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hGa)) (mul_pos hN_pos hμ_pos)
        simp only [h, hGa, ↓reduceIte, Real.exp_log hratio_pos]
        have hcancel : (μ.weights a : ℝ) * ((G a : ℝ) / ((N : ℝ) * (μ.weights a : ℝ))) =
            (G a : ℝ) / (N : ℝ) := by
          have hμ_ne : (μ.weights a : ℝ) ≠ 0 := hμ_pos.ne'; field_simp
        linarith [hcancel, (μ.weights a).2]
    have htot : ∑ a : X, (μ.weights a : ℝ) = 1 := by exact_mod_cast μ.total_of_fintype
    calc ∑ a : X, (μ.weights a : ℝ) * Real.exp (h a)
        ≤ ∑ a : X, ((μ.weights a : ℝ) + (G a : ℝ) / (N : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ hterm a
      _ = 1 + (∑ a : X, (G a : ℝ)) / (N : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, htot]
  have hF_le_exp : ∫ x, F x ∂Q ≤ ∏ a : X, Real.exp 1 ^ G a := by
    rw [hF_int]
    have hsum_nn : 0 ≤ ∑ a : X, (μ.weights a : ℝ) * Real.exp (h a) :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (μ.weights a).2 (Real.exp_pos _).le
    have h1_le_exp : 1 + (∑ a : X, (G a : ℝ)) / (N : ℝ) ≤
        Real.exp ((∑ a : X, (G a : ℝ)) / (N : ℝ)) := by
      linarith [Real.add_one_le_exp ((∑ a : X, (G a : ℝ)) / (N : ℝ))]
    calc (∑ a : X, (μ.weights a : ℝ) * Real.exp (h a)) ^ N
        ≤ (1 + (∑ a : X, (G a : ℝ)) / (N : ℝ)) ^ N := pow_le_pow_left₀ hsum_nn h1d_le N
      _ ≤ Real.exp ((∑ a : X, (G a : ℝ)) / (N : ℝ)) ^ N :=
          pow_le_pow_left₀ (by positivity) h1_le_exp N
      _ = ∏ a : X, Real.exp 1 ^ G a := by
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hN_ne, Real.exp_sum]
          exact Finset.prod_congr rfl fun a _ ↦ by rw [← Real.exp_nat_mul, mul_one]
  have hexp_t : Real.exp t = ∏ a : X, Real.exp (h a) ^ G a := by
    dsimp [t]; rw [Real.exp_sum]; exact Finset.prod_congr rfl fun a _ ↦ Real.exp_nat_mul (h a) (G a)
  refine ((le_div_iff₀ (Real.exp_pos t)).mpr (hmarkov.trans hF_le_exp)).trans ?_
  rw [hexp_t, ← Finset.prod_div_distrib, multisetTermWeight_def]
  refine Finset.prod_le_prod₀
    (fun a _ ↦ div_nonneg (pow_nonneg (Real.exp_pos 1).le _) (pow_nonneg (Real.exp_pos _).le _))
    fun a _ ↦ ?_
  by_cases hGa : G a = 0
  · simp [hGa]
  · have hμ_pos : 0 < (μ.weights a : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hpos a hGa))
    have hratio_pos : 0 < (G a : ℝ) / ((N : ℝ) * (μ.weights a : ℝ)) :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hGa)) (mul_pos hN_pos hμ_pos)
    simp only [h, hGa, ↓reduceIte, Real.exp_log hratio_pos, ← div_pow]
    rw [div_div_eq_mul_div, ← mul_assoc]
    exact div_pow_le_pow_div_factorial
      (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hN_pos.le) (μ.weights a).2) (G a)

/-- Single-multiset empirical half-space witness: if $N \ge 1$ and $G : X \to \mathbb{N}$ is a
nonzero multiset satisfying $2 N \mu(a) \le G(a)$ on its support (where $\mu =
\mathrm{pushforwardSimplex}\;\nu\;\pi\;h\pi$), there exist a measurable nonnegative function
$g : \mathbb{T} \to \mathbb{R}$ and a strictly positive threshold $t > 0$ whose empirical half-space
$\{\omega \mid t \le \frac{1}{N}\sum_{i=1}^N g(Y_i(\omega))\}$ contains the multiset upset event
$\{\omega \mid G \le \mathrm{empiricalCount}(i \mapsto \pi(Y_i(\omega)))\}$ and has probability at
most $\mathrm{multisetTermWeight}(a \mapsto e N \mu(a), G)$. -/
theorem exists_empirical_halfspace_of_pruned_multiset {Ω₀ 𝕋 X : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] [Fintype X]
    {P : Measure Ω₀} {ν : Measure 𝕋} [IsProbabilityMeasure ν]
    {N : ℕ} (hN : 1 ≤ N) {Y : Fin N → Ω₀ → 𝕋}
    (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {π : 𝕋 → X} (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a}))
    {G : X → ℕ} (hG_ne : G ≠ 0)
    (hG_lb : ∀ a : X, G a ≠ 0 →
      2 * (N : ℝ) * ((pushforwardSimplex ν π hπ).weights a : ℝ) ≤ (G a : ℝ)) :
    ∃ (g : 𝕋 → ℝ) (t : ℝ), Measurable g ∧ (∀ y : 𝕋, 0 ≤ g y) ∧ 0 < t ∧
      {ω : Ω₀ | G ≤ empiricalCount (fun i : Fin N ↦ π (Y i ω))} ⊆
        {ω : Ω₀ | t ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g (Y i ω)} ∧
      P.real {ω : Ω₀ | t ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g (Y i ω)} ≤
        multisetTermWeight
          (fun a : X ↦ Real.exp 1 * (N : ℝ) * ((pushforwardSimplex ν π hπ).weights a : ℝ)) G := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set μ := pushforwardSimplex ν π hπ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hwt_nn : 0 ≤ multisetTermWeight
      (fun a : X ↦ Real.exp 1 * (N : ℝ) * (μ.weights a : ℝ)) G :=
    multisetTermWeight_nonneg
      (fun a ↦ mul_nonneg (mul_nonneg (Real.exp_pos 1).le hN_pos.le) (μ.weights a).2) G
  by_cases hzero_cell : ∃ a₀ : X, G a₀ ≠ 0 ∧ μ.weights a₀ = 0
  · obtain ⟨a₀, hGa₀, hμa₀⟩ := hzero_cell
    let g : 𝕋 → ℝ := (π ⁻¹' {a₀}).indicator fun _ ↦ (N : ℝ)
    refine ⟨g, 1, measurable_const.indicator (hπ a₀),
      fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hN_pos.le) y, zero_lt_one, ?_, ?_⟩
    · intro ω hω
      have hle : G a₀ ≤ empiricalCount (fun i : Fin N ↦ π (Y i ω)) a₀ := hω a₀
      have hcnt_ne : empiricalCount (fun i : Fin N ↦ π (Y i ω)) a₀ ≠ 0 := by omega
      obtain ⟨i₀, hi₀⟩ := empiricalCount_ne_zero_iff.mp hcnt_ne
      have hgi₀ : g (Y i₀ ω) = (N : ℝ) := Set.indicator_of_mem hi₀ _
      have hsum_ge : (N : ℝ) ≤ ∑ i : Fin N, g (Y i ω) := by
        rw [← hgi₀]
        exact Finset.single_le_sum
          (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hN_pos.le) (Y i ω)) (Finset.mem_univ i₀)
      simp only [Set.mem_ofPred_eq]
      calc (1 : ℝ) = (1 / (N : ℝ)) * (N : ℝ) := by field_simp
        _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g (Y i ω) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    · have hsub : {ω : Ω₀ | 1 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g (Y i ω)} ⊆
          ⋃ i : Fin N, (Y i) ⁻¹' (π ⁻¹' {a₀}) := by
        intro ω hω; by_contra hnot
        have hsum0 : ∑ i : Fin N, g (Y i ω) = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            Set.indicator_of_notMem (s := π ⁻¹' {a₀})
              (fun hmem ↦ hnot (Set.mem_iUnion.mpr ⟨i, hmem⟩)) _
        simp only [Set.mem_ofPred_eq, hsum0, mul_zero] at hω; linarith
      have hν0 : ν (π ⁻¹' {a₀}) = 0 := by
        rw [← pushforwardSimplex_weights_ennreal ν π hπ a₀, hμa₀]; rfl
      have hP_union : P (⋃ i : Fin N, (Y i) ⁻¹' (π ⁻¹' {a₀})) = 0 := by
        refine measure_iUnion_null fun i ↦ ?_
        rw [← Measure.map_apply_of_aemeasurable (hY i).aemeasurable (hπ a₀), (hY i).map_eq, hν0]
      rw [measureReal_def, measure_mono_null hsub hP_union, ENNReal.toReal_zero]
      exact hwt_nn
  · push Not at hzero_cell
    classical
    let _ : MeasurableSpace X := ⊤
    have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
    have hmeas_π : Measurable π := measurable_of_measurableSet_preimage_singleton hπ
    let h : X → ℝ := fun a ↦
      if G a = 0 then 0 else Real.log ((G a : ℝ) / ((N : ℝ) * (μ.weights a : ℝ)))
    let g : 𝕋 → ℝ := fun y ↦ (N : ℝ) * h (π y)
    let t : ℝ := ∑ a : X, (G a : ℝ) * h a
    have hh_pos : ∀ a : X, G a ≠ 0 → 0 < h a := by
      intro a hGa
      have hμ_pos : 0 < (μ.weights a : ℝ) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hzero_cell a hGa))
      have h2_le : 2 ≤ (G a : ℝ) / ((N : ℝ) * (μ.weights a : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hN_pos hμ_pos)]; linarith [hG_lb a hGa]
      have hlog : Real.log 2 ≤ h a := by
        simp only [h, hGa, ↓reduceIte]; exact Real.log_le_log (by norm_num) h2_le
      exact (Real.log_pos one_lt_two).trans_le hlog
    have hh_nn : ∀ a : X, 0 ≤ h a := fun a ↦ by
      by_cases hGa : G a = 0
      · simp [h, hGa]
      · exact (hh_pos a hGa).le
    have ht_pos : 0 < t := by
      obtain ⟨a₁, ha₁⟩ : ∃ a₁ : X, G a₁ ≠ 0 := by
        by_contra hall; push Not at hall; exact hG_ne (funext hall)
      exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha₁)) (hh_pos a₁ ha₁)).trans_le
        (Finset.single_le_sum
          (fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (hh_nn a)) (Finset.mem_univ a₁))
    have havg_eq : ∀ ω : Ω₀,
        (1 / (N : ℝ)) * ∑ i : Fin N, g (Y i ω) = ∑ i : Fin N, h (π (Y i ω)) := fun ω ↦ by
      simp only [g, ← Finset.mul_sum]; field_simp
    refine ⟨g, t, measurable_const.mul ((measurable_of_finite h).comp hmeas_π),
      fun y ↦ mul_nonneg hN_pos.le (hh_nn (π y)), ht_pos, ?_, ?_⟩
    · intro ω hω
      simp only [Set.mem_ofPred_eq]; rw [havg_eq ω, ← sum_empiricalCount_mul _ h]
      exact Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hω a)) (hh_nn a)
    · let Z : Ω₀ → (Fin N → X) := fun ω i ↦ π (Y i ω)
      let Q : Measure (Fin N → X) :=
        Measure.pi fun _ : Fin N ↦ TauCeti.Probability.categoricalMeasure μ
      have hind_X : iIndepFun (fun i ω ↦ π (Y i ω)) P := hind.comp (fun _ ↦ π) (fun _ ↦ hmeas_π)
      have hX_law : ∀ i : Fin N,
          HasLaw (fun ω ↦ π (Y i ω)) (TauCeti.Probability.categoricalMeasure μ) P :=
        fun i ↦ hasLaw_comp_categoricalMeasure_of_hasLaw (hY i) hπ
      have hZ_aemeas : AEMeasurable Z P :=
        aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
      have hZ_map : P.map Z = Q := by
        rw [hind_X.map_fun_eq_pi_map (fun i ↦ (hX_law i).aemeasurable)]
        exact congrArg Measure.pi (funext fun i ↦ (hX_law i).map_eq)
      let S : Set (Fin N → X) := {x : Fin N → X | t ≤ ∑ i : Fin N, h (x i)}
      have hpre : {ω : Ω₀ | t ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g (Y i ω)} = Z ⁻¹' S := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Z]; rw [havg_eq ω]
      rw [hpre, measureReal_def,
        ← Measure.map_apply_of_aemeasurable hZ_aemeas (Set.toFinite S).measurableSet,
        hZ_map, ← measureReal_def]
      exact chernoff_categorical_pi_tail_le hN μ G hzero_cell

/-- Empirical half-space cover theorem: whenever a multiset family $\mathcal{F}_M$ admits a cover
of `multisetTermWeight` cost at most $c \in [0, 1)$ at coordinate weights
$a \mapsto e N \mu(a)$ (with $\mu = \mathrm{pushforwardSimplex}\;\nu\;\pi\;h\pi$ and $N \ge 1$),
there exists a collection $\mathcal{C} \subseteq (\mathbb{T} \to \mathbb{R}) \times \mathbb{R}$ of
measurable nonnegative functions and strictly positive thresholds whose empirical half-spaces cover
$\{\omega \mid \mathrm{empiricalCount}(i \mapsto \pi(Y_i(\omega))) \in \mathcal{F}_M\}$ with total
probability at most $c$ (in both `ℝ≥0∞` and summable real `tsum` forms). -/
theorem exists_empirical_halfspace_cover_of_hasMultisetCoverOfCostLe {Ω₀ 𝕋 X : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] [Fintype X]
    {P : Measure Ω₀} {ν : Measure 𝕋} [IsProbabilityMeasure ν]
    {N : ℕ} (hN : 1 ≤ N) {Y : Fin N → Ω₀ → 𝕋}
    (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {π : 𝕋 → X} (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a}))
    {c : ℝ} (hc : 0 ≤ c) (hc_lt : c < 1) {ℱ_M : Set (X → ℕ)}
    (hcov_M : HasMultisetCoverOfCostLe
      (fun a : X ↦ Real.exp 1 * (N : ℝ) * ((pushforwardSimplex ν π hπ).weights a : ℝ)) c ℱ_M) :
    ∃ 𝒞 : Set ((𝕋 → ℝ) × ℝ),
      (∀ p ∈ 𝒞, Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2) ∧
      {ω : Ω₀ | empiricalCount (fun i : Fin N ↦ π (Y i ω)) ∈ ℱ_M} ⊆
        ⋃ p ∈ 𝒞, {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
      (∑' p : 𝒞, P {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤
        ENNReal.ofReal c ∧
      Summable (fun p : 𝒞 ↦
        P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ∧
      (∑' p : 𝒞, P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ c := by
  classical
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set μ := pushforwardSimplex ν π hπ
  let ν_wt : X → ℝ := fun a ↦ Real.exp 1 * (N : ℝ) * (μ.weights a : ℝ)
  let m_wt : X → ℝ := fun a ↦ 2 * (N : ℝ) * (μ.weights a : ℝ)
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hν_nn : ∀ a : X, 0 ≤ ν_wt a :=
    fun a ↦ mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg N)) (μ.weights a).2
  have hm_le : ∀ a : X, m_wt a ≤ ν_wt a := fun a ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2_le_e (Nat.cast_nonneg N)) (μ.weights a).2
  obtain ⟨𝒢, h𝒢_cov, h𝒢_cost, h𝒢_pruned⟩ :=
    exists_pruned_multisetCover_of_hasMultisetCoverOfCostLe hν_nn hm_le hcov_M
  have hG_ne : ∀ G : 𝒢, G.1 ≠ 0 := by
    rintro ⟨G, hG⟩ rfl
    have h1 : (1 : ℝ≥0∞) ≤ ∑' H : 𝒢, ENNReal.ofReal (multisetTermWeight ν_wt H.1) := by
      have h0 : ENNReal.ofReal (multisetTermWeight ν_wt (⟨0, hG⟩ : 𝒢).1) = 1 := by simp
      rw [← h0]
      exact le_tsum (fun H : 𝒢 ↦ ENNReal.ofReal (multisetTermWeight ν_wt H.1)) (⟨0, hG⟩ : 𝒢)
    exact not_lt_of_ge (h1.trans h𝒢_cost) (ENNReal.ofReal_lt_one.mpr hc_lt)
  have hwit : ∀ G : 𝒢, ∃ p : (𝕋 → ℝ) × ℝ,
      Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2 ∧
      {ω : Ω₀ | G.1 ≤ empiricalCount (fun i : Fin N ↦ π (Y i ω))} ⊆
        {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
      P.real {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ≤
        multisetTermWeight ν_wt G.1 := fun G ↦ by
    obtain ⟨g, t, hg_m, hg_nn, ht_pos, hsub, hprob⟩ :=
      exists_empirical_halfspace_of_pruned_multiset hN hind hY hπ (hG_ne G) (h𝒢_pruned G.1 G.2)
    exact ⟨(g, t), hg_m, hg_nn, ht_pos, hsub, hprob⟩
  choose φ hφ_meas hφ_nn hφ_pos hφ_sub hφ_prob using hwit
  let 𝒞 : Set ((𝕋 → ℝ) × ℝ) := Set.range φ
  let E : (𝕋 → ℝ) × ℝ → Set Ω₀ := fun p ↦
    {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)}
  have htsum_ennreal : (∑' p : 𝒞, P (E p.1)) ≤ ENNReal.ofReal c := by
    let sec : 𝒞 → 𝒢 := fun p ↦ p.2.choose
    have hsec : ∀ p : 𝒞, φ (sec p) = p.1 := fun p ↦ p.2.choose_spec
    have hsec_inj : Function.Injective sec := fun p₁ p₂ hEq ↦
      Subtype.ext (by rw [← hsec p₁, ← hsec p₂, hEq])
    let wG : 𝒢 → ℝ≥0∞ := fun G ↦ ENNReal.ofReal (multisetTermWeight ν_wt G.1)
    calc (∑' p : 𝒞, P (E p.1))
        ≤ ∑' p : 𝒞, wG (sec p) := tsum_le_tsum fun p ↦ by
          rw [← hsec p, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal (hφ_prob (sec p))
      _ ≤ ∑' G : 𝒢, wG G := tsum_comp_le_tsum_of_injective hsec_inj wG
      _ ≤ ENNReal.ofReal c := h𝒢_cost
  have hpeq : (fun p : 𝒞 ↦ ENNReal.ofReal (P.real (E p.1))) = fun p : 𝒞 ↦ P (E p.1) := by
    funext p; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hsum_real : Summable (fun p : 𝒞 ↦ P.real (E p.1)) := by
    have hne_top : (∑' p : 𝒞, ENNReal.ofReal (P.real (E p.1))) ≠ ⊤ := by
      rw [hpeq]; exact (htsum_ennreal.trans_lt ENNReal.ofReal_lt_top).ne
    have hnn_sum : Summable (fun p : 𝒞 ↦ (P.real (E p.1)).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [ENNReal.ofReal] using hne_top)
    exact (NNReal.summable_coe.mpr hnn_sum).congr fun p ↦
      Real.coe_toNNReal _ measureReal_nonneg
  have htsum_real : (∑' p : 𝒞, P.real (E p.1)) ≤ c :=
    (ENNReal.ofReal_le_ofReal_iff hc).mp
      (by rwa [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real, hpeq])
  refine ⟨𝒞, ?_, ?_, htsum_ennreal, hsum_real, htsum_real⟩
  · rintro p ⟨G, rfl⟩; exact ⟨hφ_meas G, hφ_nn G, hφ_pos G⟩
  · intro ω hω
    obtain ⟨G, hG, hle⟩ := (isMultisetCover_def _ _).mp h𝒢_cov _ hω
    exact Set.mem_biUnion (x := φ ⟨G, hG⟩) ⟨⟨G, hG⟩, rfl⟩ (hφ_sub ⟨G, hG⟩ hle)

end ChernoffCover

/-! ### 3. Symmetric Tuple Witness Sets -/

section MultisetTupleSet

/-- The set of $k$-tuples $y : \mathrm{Fin}\;k \to \mathbb{T}$ whose projected empirical count
multiset $\mathrm{empiricalCount}(\pi \circ y)$ equals $G$. -/
def multisetTupleSet {𝕋 X : Type*} (π : 𝕋 → X) (G : X → ℕ) (k : ℕ) : Set (Fin k → 𝕋) :=
  {y : Fin k → 𝕋 | empiricalCount (π ∘ y) = G}
/-- Definitional expansion of `multisetTupleSet`. -/
lemma multisetTupleSet_def {𝕋 X : Type*} (π : 𝕋 → X) (G : X → ℕ) (k : ℕ) :
    multisetTupleSet π G k = {y : Fin k → 𝕋 | empiricalCount (π ∘ y) = G} := by rfl
/-- Membership characterization for `multisetTupleSet`. -/
@[simp, grind =]
theorem mem_multisetTupleSet_iff {𝕋 X : Type*} {π : 𝕋 → X} {G : X → ℕ} {k : ℕ}
    {y : Fin k → 𝕋} :
    y ∈ multisetTupleSet π G k ↔ empiricalCount (π ∘ y) = G := by rfl

/-- Every `multisetTupleSet π G k` is invariant under coordinate permutations of `Fin k`. -/
theorem isSymmetricTupleSet_multisetTupleSet {𝕋 X : Type*} (π : 𝕋 → X) (G : X → ℕ) (k : ℕ) :
    IsSymmetricTupleSet (multisetTupleSet π G k) := by
  rw [isSymmetricTupleSet_def]; intro σ y
  have hcomp : π ∘ (y ∘ σ) = (π ∘ y) ∘ σ := rfl
  simp [hcomp]

/-- When $\pi : \mathbb{T} \to X$ has measurable singleton fibers on a finite type $X$,
`multisetTupleSet π G k` is measurable in the product measurable space on $\mathrm{Fin}\;k \to
\mathbb{T}$. -/
theorem measurableSet_multisetTupleSet {𝕋 X : Type*} [MeasurableSpace 𝕋] [Finite X]
    {π : 𝕋 → X} (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) (G : X → ℕ) (k : ℕ) :
    MeasurableSet (multisetTupleSet π G k) := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hmeas_π : Measurable π := measurable_of_measurableSet_preimage_singleton hπ
  let Φ : (Fin k → 𝕋) → (Fin k → X) := fun y i ↦ π (y i)
  have hmeas_Φ : Measurable Φ := Measurable.of_eval fun i ↦ hmeas_π.comp (measurable_pi_apply i)
  exact ((Set.toFinite {x : Fin k → X | empiricalCount x = G}).measurableSet).preimage hmeas_Φ

/-- Subtuple extraction: if $y : \mathrm{Fin}\;N \to \mathbb{T}$ satisfies $G \le
\mathrm{empiricalCount}(\pi \circ y)$ and $\sum_{a \in X} G(a) = k$, there exists a strictly
increasing embedding $\iota : \mathrm{Fin}\;k \to \mathrm{Fin}\;N$ with $y \circ \iota \in
\mathrm{multisetTupleSet}\;\pi\;G\;k$. -/
theorem exists_strictMono_mem_multisetTupleSet {𝕋 X : Type*} [Fintype X] {N k : ℕ}
    {π : 𝕋 → X} {y : Fin N → 𝕋} {G : X → ℕ}
    (hG_le : G ≤ empiricalCount (π ∘ y)) (hG_sum : ∑ a : X, G a = k) :
    ∃ ι : Fin k → Fin N, StrictMono ι ∧ (y ∘ ι) ∈ multisetTupleSet π G k := by
  classical
  let F : X → Finset (Fin N) := fun a ↦ Finset.univ.filter fun i : Fin N ↦ π (y i) = a
  have hF_card : ∀ a : X, G a ≤ #(F a) := fun a ↦ by
    have hnc : empiricalCount (π ∘ y) a = #(F a) := by
      rw [empiricalCount_def, ← Set.ncard_coe_finset]; congr 1; ext i; simp [F]
    exact hnc ▸ hG_le a
  choose S hS_sub hS_card using fun a : X ↦ Finset.exists_subset_card_eq (hF_card a)
  have hdisj : Pairwise fun a b : X ↦ Disjoint (S a) (S b) := fun a b hab ↦
    Disjoint.mono (hS_sub a) (hS_sub b) (Finset.disjoint_left.mpr fun i hia hib ↦
      hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2))
  let s : Finset (Fin N) := Finset.univ.biUnion S
  have hs_card : #s = k := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab)]; simpa only [hS_card] using hG_sum
  let e : Fin k ↪o Fin N := s.orderEmbOfFin hs_card
  refine ⟨e, e.strictMono, ?_⟩
  rw [mem_multisetTupleSet_iff]; funext a
  rw [empiricalCount_def, ← Set.ncard_image_of_injective _ e.injective]
  have himg : (⇑e '' {j : Fin k | (π ∘ (y ∘ ⇑e)) j = a}) = (S a : Set (Fin N)) := by
    ext i; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj_eq, rfl⟩
      obtain ⟨b, -, hjb⟩ := Finset.mem_biUnion.mp (s.orderEmbOfFin_mem hs_card j)
      exact ((Finset.mem_filter.mp (hS_sub b hjb)).2.symm.trans hj_eq) ▸ hjb
    · intro hiSa
      have hi_s : i ∈ (s : Set (Fin N)) :=
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hiSa⟩)
      rw [← Finset.range_orderEmbOfFin s hs_card] at hi_s
      obtain ⟨j, rfl⟩ := hi_s
      exact ⟨j, (Finset.mem_filter.mp (hS_sub a hiSa)).2, rfl⟩
  rw [himg, Set.ncard_coe_finset, hS_card a]

/-- Exact product-measure probability of `multisetTupleSet π G k`: when $\sum_{a \in X} G(a) = k$,
the real measure of `multisetTupleSet π G k` under $\nu^{\otimes k}$ equals
$k! \cdot \mathrm{multisetTermWeight}(\mu, G)$. -/
theorem measureReal_pi_multisetTupleSet {𝕋 X : Type*} [MeasurableSpace 𝕋] [Fintype X]
    (ν : Measure 𝕋) [IsProbabilityMeasure ν] {π : 𝕋 → X}
    (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) {G : X → ℕ} {k : ℕ}
    (hG_sum : ∑ a : X, G a = k) :
    (Measure.pi fun _ : Fin k ↦ ν).real (multisetTupleSet π G k) =
      (k.factorial : ℝ) *
        multisetTermWeight (fun a : X ↦ ((pushforwardSimplex ν π hπ).weights a : ℝ)) G := by
  let P_k : Measure (Fin k → 𝕋) := Measure.pi fun _ : Fin k ↦ ν
  have hind : iIndepFun (fun (i : Fin k) (y : Fin k → 𝕋) ↦ y i) P_k :=
    iIndepFun_pi (μ := fun _ : Fin k ↦ ν) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord : ∀ i : Fin k, HasLaw (fun y : Fin k → 𝕋 ↦ y i) ν P_k :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ ν) i).hasLaw
  have hlaw := hasLaw_empiricalCount_comp_of_iIndepFun hind hcoord hπ
  have hpre : multisetTupleSet π G k =
      (fun y : Fin k → 𝕋 ↦ empiricalCount (fun i : Fin k ↦ π (y i))) ⁻¹' ({G} : Set (X → ℕ)) :=
    rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton G),
    hlaw.map_eq, TauCeti.Probability.multinomialMeasure_singleton]
  simp only [hG_sum, ↓reduceIte, TauCeti.Probability.multinomialWeight_toReal,
    multinomialWeightReal_eq_factorial_mul_multisetTermWeight]

end MultisetTupleSet

/-! ### 4. $L^\infty(\nu)$ $\varepsilon$-Grid Discretization -/

section GridDiscretization

private lemma empirical_sup_grid_law_approx {𝕋 X : Type*} [MeasurableSpace 𝕋] [Fintype X]
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {ℱ : Set (𝕋 → ℝ)}
    (hℱ_fin : ℱ.Finite) (hℱ_ne : ℱ.Nonempty)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y)
    {B₀ : Set 𝕋} (hB₀_meas : MeasurableSet B₀) (hB₀_null : ν B₀ = 0)
    {U : ℝ} (hU : ∀ f ∈ ℱ, ∀ y : 𝕋, y ∉ B₀ → f y ≤ U)
    {π : 𝕋 → X} (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a}))
    {Λ : Set (X → ℝ)} {ε : ℝ}
    (hdet : ∀ {N : ℕ}, 1 ≤ N → ∀ y : Fin N → 𝕋, (∀ i : Fin N, y i ∉ B₀) →
      |sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ) -
        (1 / (N : ℝ)) * sSup ((fun lam ↦ ∑ a, (empiricalCount (π ∘ y) a : ℝ) * lam a) '' Λ)| ≤ ε)
    {N : ℕ} (hN : 1 ≤ N) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P) :
    P {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ B₀} = 0 ∧
      Integrable (fun ω : Ω₀ ↦
        sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)) P ∧
      |(∫ ω : Ω₀,
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) -
        (1 / (N : ℝ)) * ∫ W, sSup ((fun lam ↦ ∑ a, (W a : ℝ) * lam a) '' Λ)
          ∂TauCeti.Probability.multinomialMeasure N (pushforwardSimplex ν π hπ)| ≤ ε := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hP_B₀ : P {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ B₀} = 0 := by
    have hunion : {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ B₀} = ⋃ i : Fin N, (Y i) ⁻¹' B₀ := by
      ext ω; simp
    rw [hunion]
    refine measure_iUnion_null fun i ↦ ?_
    rw [← Measure.map_apply_of_aemeasurable (hY i).aemeasurable hB₀_meas, (hY i).map_eq, hB₀_null]
  have hae_not_B₀ : ∀ᵐ ω ∂P, ∀ i : Fin N, Y i ω ∉ B₀ := by
    rw [ae_iff]; convert hP_B₀ using 2; ext ω; simp
  have : Countable ℱ := hℱ_fin.countable
  let Z_sup : Ω₀ → ℝ := fun ω ↦
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)
  have hZ_eq_iSup : Z_sup = fun ω ↦ ⨆ f : ℱ, (1 / (N : ℝ)) * ∑ i : Fin N, f.1 (Y i ω) := by
    funext ω; dsimp [Z_sup]; rw [← sSup_range]; congr 1; ext r; simp
  have hZ_aemeas : AEMeasurable Z_sup P := by
    rw [hZ_eq_iSup]
    refine AEMeasurable.iSup fun f ↦ aemeasurable_const.mul ?_
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (hmeas f.1 f.2).comp_aemeasurable (hY i).aemeasurable
  have hZ_bound : ∀ᵐ ω ∂P, ‖Z_sup ω‖ ≤ U := by
    filter_upwards [hae_not_B₀] with ω hω
    have hZ_nn : 0 ≤ Z_sup ω := by
      obtain ⟨f₀, hf₀⟩ := hℱ_ne
      exact (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ hnn f₀ hf₀ (Y i ω))).trans
        (le_csSup (hℱ_fin.image _).bddAbove ⟨f₀, hf₀, rfl⟩)
    have hZ_le_U : Z_sup ω ≤ U := by
      refine csSup_le (hℱ_ne.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      have hsum_U : ∑ i : Fin N, f (Y i ω) ≤ (N : ℝ) * U := by
        calc ∑ i : Fin N, f (Y i ω)
            ≤ ∑ _i : Fin N, U := Finset.sum_le_sum fun i _ ↦ hU f hf (Y i ω) (hω i)
          _ = (N : ℝ) * U := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)
          ≤ (1 / (N : ℝ)) * ((N : ℝ) * U) := mul_le_mul_of_nonneg_left hsum_U (by positivity)
        _ = U := by field_simp
    rw [Real.norm_of_nonneg hZ_nn]; exact hZ_le_U
  have hZ_int : Integrable Z_sup P :=
    (memLp_top_of_bound hZ_aemeas.aestronglyMeasurable U hZ_bound).integrable le_top
  let g_mult : (X → ℕ) → ℝ := fun W ↦ sSup ((fun lam ↦ ∑ a, (W a : ℝ) * lam a) '' Λ)
  have hg_meas : Measurable g_mult := measurable_of_countable g_mult
  have hW_law := hasLaw_empiricalCount_comp_of_iIndepFun hind hY hπ
  have hW_int_M : Integrable g_mult
      (TauCeti.Probability.multinomialMeasure N (pushforwardSimplex ν π hπ)) :=
    TauCeti.Probability.integrable_multinomialMeasure g_mult N (pushforwardSimplex ν π hπ)
  have hW_int_P : Integrable (fun ω : Ω₀ ↦ (1 / (N : ℝ)) *
      g_mult (empiricalCount (fun i : Fin N ↦ π (Y i ω)))) P := by
    refine Integrable.const_mul ?_ (1 / (N : ℝ))
    rw [← hW_law.map_eq] at hW_int_M
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hW_law.aemeasurable).mp hW_int_M
  have hW_eq_int : (1 / (N : ℝ)) * ∫ W, g_mult W
      ∂TauCeti.Probability.multinomialMeasure N (pushforwardSimplex ν π hπ) =
      ∫ ω : Ω₀, (1 / (N : ℝ)) * g_mult (empiricalCount (fun i : Fin N ↦ π (Y i ω))) ∂P := by
    rw [← hW_law.map_eq, integral_map hW_law.aemeasurable hg_meas.aestronglyMeasurable,
      ← integral_const_mul]
  refine ⟨hP_B₀, hZ_int, ?_⟩
  rw [hW_eq_int, ← integral_sub hZ_int hW_int_P, ← Real.norm_eq_abs]
  calc ‖∫ ω : Ω₀, (Z_sup ω - (1 / (N : ℝ)) *
        g_mult (empiricalCount (fun i : Fin N ↦ π (Y i ω)))) ∂P‖
      ≤ ∫ ω : Ω₀, ‖Z_sup ω - (1 / (N : ℝ)) *
          g_mult (empiricalCount (fun i : Fin N ↦ π (Y i ω)))‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ω : Ω₀, ε ∂P := by
        refine integral_mono_ae (hZ_int.sub hW_int_P).norm (integrable_const ε) ?_
        filter_upwards [hae_not_B₀] with ω hω
        rw [Real.norm_eq_abs]; exact hdet hN (fun i ↦ Y i ω) hω
    _ = ε := by rw [integral_const, probReal_univ, one_smul]

/-- Uniform measurable $\varepsilon$-grid discretization for a finite nonempty family $\mathcal{F}$
of measurable nonnegative $L^\infty(\nu)$ functions on a probability space $(\mathbb{T}, \nu)$:
constructs a $\nu$-null measurable exceptional set $B_0$, a positive grid size $B$, a finite-fiber
measurable projection $\pi : \mathbb{T} \to (\mathrm{Fin}\;m \to \mathrm{Fin}\;B)$ (with
$m = |\mathcal{F}|$), and a finite nonempty nonnegative weight family $\Lambda$ approximating both
deterministic sample suprema outside $B_0$ and i.i.d. expected suprema within $\varepsilon$. -/
theorem exists_measurable_grid_discretization {𝕋 : Type*} [MeasurableSpace 𝕋]
    (ν : Measure 𝕋) [IsProbabilityMeasure ν] {ℱ : Set (𝕋 → ℝ)}
    (hℱ_fin : ℱ.Finite) (hℱ_ne : ℱ.Nonempty)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y)
    (hLinf : ∀ f ∈ ℱ, MemLp f ⊤ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B₀ : Set 𝕋) (B : ℕ), NeZero B ∧
      ∃ (π : 𝕋 → (Fin hℱ_fin.toFinset.card → Fin B))
        (hπ : ∀ a : Fin hℱ_fin.toFinset.card → Fin B, MeasurableSet (π ⁻¹' {a}))
        (Λ : Set ((Fin hℱ_fin.toFinset.card → Fin B) → ℝ)),
        Λ.Finite ∧ Λ.Nonempty ∧
        (∀ lam ∈ Λ, ∀ a : Fin hℱ_fin.toFinset.card → Fin B, 0 ≤ lam a) ∧
        MeasurableSet B₀ ∧ ν B₀ = 0 ∧
        (∀ {N : ℕ}, 1 ≤ N → ∀ y : Fin N → 𝕋, (∀ i : Fin N, y i ∉ B₀) →
          |sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ) -
            (1 / (N : ℝ)) * sSup ((fun lam ↦
              ∑ a, (empiricalCount (π ∘ y) a : ℝ) * lam a) '' Λ)| ≤ ε) ∧
        (∀ {N : ℕ}, 1 ≤ N → ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
          {Y : Fin N → Ω₀ → 𝕋}, iIndepFun Y P → (∀ i : Fin N, HasLaw (Y i) ν P) →
          P {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ B₀} = 0 ∧
          Integrable (fun ω : Ω₀ ↦
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)) P ∧
          |(∫ ω : Ω₀,
              sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) -
            (1 / (N : ℝ)) * ∫ W, sSup ((fun lam ↦ ∑ a, (W a : ℝ) * lam a) '' Λ)
              ∂TauCeti.Probability.multinomialMeasure N (pushforwardSimplex ν π hπ)| ≤ ε) := by
  classical
  set m : ℕ := hℱ_fin.toFinset.card
  have hm_pos : 0 < m := Finset.card_pos.mpr (hℱ_fin.toFinset_nonempty.mpr hℱ_ne)
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  let eF : Fin m ≃ hℱ_fin.toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe hℱ_fin.toFinset)).symm
  let f_idx : Fin m → 𝕋 → ℝ := fun j ↦ (eF j).1
  have hf_mem : ∀ j : Fin m, f_idx j ∈ ℱ := fun j ↦ hℱ_fin.mem_toFinset.mp (eF j).2
  have hℱ_range : ℱ = Set.range f_idx := by
    ext f; refine ⟨fun hf ↦ ⟨eF.symm ⟨f, hℱ_fin.mem_toFinset.mpr hf⟩, by simp [f_idx]⟩, ?_⟩
    rintro ⟨j, rfl⟩; exact hf_mem j
  let U_j : Fin m → ℝ := fun j ↦ (eLpNorm (f_idx j) ⊤ ν).toReal
  let U : ℝ := ∑ j : Fin m, U_j j
  have hUj_le : ∀ j : Fin m, U_j j ≤ U :=
    fun j ↦ Finset.single_le_sum (f := U_j) (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)
  let B₀ : Set 𝕋 := ⋃ j : Fin m, {y : 𝕋 | U < f_idx j y}
  have hB₀_meas : MeasurableSet B₀ :=
    MeasurableSet.iUnion fun j ↦ measurableSet_Ioi.preimage (hmeas (f_idx j) (hf_mem j))
  have hB₀_null : ν B₀ = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    have hLp : MemLp (f_idx j) ⊤ ν := hLinf (f_idx j) (hf_mem j)
    have hae : ∀ᵐ y ∂ν, f_idx j y ≤ U := by
      filter_upwards [ae_le_eLpNormEssSup (f := f_idx j) (μ := ν)] with y hy
      have hen : (‖f_idx j y‖₊ : ℝ≥0∞) ≤ eLpNorm (f_idx j) ⊤ ν := by
        rwa [eLpNorm_exponent_top hLp.aestronglyMeasurable]
      have htr := ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne hen
      have hy_le : f_idx j y ≤ U_j j := by
        simpa [Real.nnNorm_of_nonneg (hnn (f_idx j) (hf_mem j) y), U_j] using htr
      exact hy_le.trans (hUj_le j)
    exact measure_mono_null (fun y (hy : U < f_idx j y) ↦ hy.not_ge) (ae_iff.mp hae)
  have hU_bound : ∀ f ∈ ℱ, ∀ y : 𝕋, y ∉ B₀ → f y ≤ U := by
    intro f hf y hy; rw [hℱ_range] at hf; obtain ⟨j, rfl⟩ := hf
    by_contra hgt; exact hy (Set.mem_iUnion.mpr ⟨j, lt_of_not_ge hgt⟩)
  let K : ℕ := Nat.floor (U / ε)
  let B : ℕ := K + 1
  have hB : NeZero B := ⟨Nat.succ_ne_zero K⟩
  let clamp : ℕ → Fin B := fun n ↦ ⟨min n K, Nat.lt_succ_of_le (Nat.min_le_right n K)⟩
  let π : 𝕋 → (Fin m → Fin B) := fun y j ↦ clamp (Nat.floor (f_idx j y / ε))
  have hmeas_π : Measurable π :=
    Measurable.of_eval fun j ↦
      (measurable_of_countable clamp).comp (((hmeas (f_idx j) (hf_mem j)).div_const ε).nat_floor)
  have hπ : ∀ a : Fin m → Fin B, MeasurableSet (π ⁻¹' {a}) :=
    fun a ↦ (measurableSet_singleton a).preimage hmeas_π
  let lam_idx : Fin m → ((Fin m → Fin B) → ℝ) := fun j a ↦ ((a j : ℕ) : ℝ) * ε
  let Λ : Set ((Fin m → Fin B) → ℝ) := Set.range lam_idx
  have hΛ_fin : Λ.Finite := Set.finite_range lam_idx
  have hΛ_ne : Λ.Nonempty := Set.range_nonempty lam_idx
  have hΛ_nn : ∀ lam ∈ Λ, ∀ a : Fin m → Fin B, 0 ≤ lam a := by
    rintro _ ⟨j, rfl⟩ a; exact mul_nonneg (Nat.cast_nonneg _) hε.le
  have hpointwise : ∀ y : 𝕋, y ∉ B₀ → ∀ j : Fin m,
      lam_idx j (π y) ≤ f_idx j y ∧ f_idx j y ≤ lam_idx j (π y) + ε := by
    intro y hy j
    have hy_le : f_idx j y ≤ U := hU_bound (f_idx j) (hf_mem j) y hy
    have hy_nn : 0 ≤ f_idx j y := hnn (f_idx j) (hf_mem j) y
    have hπ_val : ((π y j : Fin B) : ℕ) = Nat.floor (f_idx j y / ε) :=
      Nat.min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right hy_le hε.le))
    have hlam_eq : lam_idx j (π y) = (Nat.floor (f_idx j y / ε) : ℝ) * ε := by
      simp [lam_idx, hπ_val]
    rw [hlam_eq]
    refine ⟨(le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg hy_nn hε.le)), ?_⟩
    linarith [(div_le_iff₀ hε).mp (Nat.lt_floor_add_one (f_idx j y / ε)).le]
  have hdet : ∀ {N : ℕ}, 1 ≤ N → ∀ y : Fin N → 𝕋, (∀ i : Fin N, y i ∉ B₀) →
      |sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ) -
        (1 / (N : ℝ)) * sSup ((fun lam ↦
          ∑ a, (empiricalCount (π ∘ y) a : ℝ) * lam a) '' Λ)| ≤ ε := by
    intro N hN y hy
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    let sF : Set ℝ := (fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ
    let sL : Set ℝ := (fun lam ↦ ∑ a, (empiricalCount (π ∘ y) a : ℝ) * lam a) '' Λ
    have hsF_bdd : BddAbove sF := (hℱ_fin.image _).bddAbove
    have hsL_bdd : BddAbove sL := (hΛ_fin.image _).bddAbove
    have hlb : (1 / (N : ℝ)) * sSup sL ≤ sSup sF := by
      have hL_le : sSup sL ≤ (N : ℝ) * sSup sF := by
        refine csSup_le (hΛ_ne.image _) ?_
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; dsimp only; rw [sum_empiricalCount_mul (π ∘ y) (lam_idx j)]
        calc ∑ i : Fin N, lam_idx j (π (y i))
            ≤ ∑ i : Fin N, f_idx j (y i) :=
              Finset.sum_le_sum fun i _ ↦ (hpointwise (y i) (hy i) j).1
          _ = (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, f_idx j (y i)) := by field_simp
          _ ≤ (N : ℝ) * sSup sF :=
              mul_le_mul_of_nonneg_left (le_csSup hsF_bdd ⟨f_idx j, hf_mem j, rfl⟩) hN_pos.le
      calc (1 / (N : ℝ)) * sSup sL
          ≤ (1 / (N : ℝ)) * ((N : ℝ) * sSup sF) := mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ = sSup sF := by field_simp
    have hub : sSup sF ≤ (1 / (N : ℝ)) * sSup sL + ε := by
      refine csSup_le (hℱ_ne.image _) ?_
      rintro _ ⟨f, hf, rfl⟩; rw [hℱ_range] at hf; obtain ⟨j, rfl⟩ := hf
      have hsum_le : ∑ i : Fin N, f_idx j (y i) ≤
          (∑ a, (empiricalCount (π ∘ y) a : ℝ) * lam_idx j a) + (N : ℝ) * ε := by
        rw [sum_empiricalCount_mul (π ∘ y) (lam_idx j)]
        calc ∑ i : Fin N, f_idx j (y i)
            ≤ ∑ i : Fin N, (lam_idx j (π (y i)) + ε) :=
              Finset.sum_le_sum fun i _ ↦ (hpointwise (y i) (hy i) j).2
          _ = (∑ i : Fin N, lam_idx j (π (y i))) + (N : ℝ) * ε := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
      calc (1 / (N : ℝ)) * ∑ i : Fin N, f_idx j (y i)
          ≤ (1 / (N : ℝ)) *
              ((∑ a, (empiricalCount (π ∘ y) a : ℝ) * lam_idx j a) + (N : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (1 / (N : ℝ)) * (∑ a, (empiricalCount (π ∘ y) a : ℝ) * lam_idx j a) + ε := by
            field_simp
        _ ≤ (1 / (N : ℝ)) * sSup sL + ε :=
            add_le_add_left
              (mul_le_mul_of_nonneg_left (le_csSup hsL_bdd ⟨lam_idx j, ⟨j, rfl⟩, rfl⟩)
                (by positivity)) ε
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨B₀, B, hB, π, hπ, Λ, hΛ_fin, hΛ_ne, hΛ_nn, hB₀_meas, hB₀_null, hdet, ?_⟩
  intro N hN Ω₀ instΩ₀ P Y hind hY
  exact empirical_sup_grid_law_approx hℱ_fin hℱ_ne hmeas hnn hB₀_meas hB₀_null hU_bound hπ hdet
    hN hind hY

end GridDiscretization

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete evaluation of `empiricalCount` on `id : Fin 2 → Fin 2`: each element of `Fin 2`
appears with multiplicity $1$. -/
theorem empiricalCount_id_fin_two :
    empiricalCount (id : Fin 2 → Fin 2) = fun _ : Fin 2 ↦ 1 := by
  funext a; rw [empiricalCount_def]
  have hset : {i : Fin 2 | id i = a} = {a} := by ext i; simp
  rw [hset, Set.ncard_singleton]

/-- Concrete evaluation of `empiricalCount` on the constant-zero sample `Fin 2 → Fin 2`: `0` has
multiplicity $2$ and `1` has multiplicity $0$. -/
theorem empiricalCount_const_zero_fin_two :
    empiricalCount (fun _ : Fin 2 ↦ (0 : Fin 2)) 0 = 2 ∧
      empiricalCount (fun _ : Fin 2 ↦ (0 : Fin 2)) 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [empiricalCount_def]
    have huniv : {i : Fin 2 | (0 : Fin 2) = 0} = Set.univ := by ext i; simp
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [empiricalCount_eq_zero_iff]; intro i; decide

/-- Positive `[Nontrivial]` witness for `multisetTupleSet` on `Fin 2`: the identity tuple belongs
to `multisetTupleSet id (fun _ ↦ 1) 2`. -/
theorem mem_multisetTupleSet_id_fin_two :
    (id : Fin 2 → Fin 2) ∈ multisetTupleSet (id : Fin 2 → Fin 2) (fun _ ↦ 1) 2 := by
  rw [mem_multisetTupleSet_iff]
  exact empiricalCount_id_fin_two

/-- Negative `[Nontrivial]` witness for `multisetTupleSet` on `Fin 2`: the constant-zero tuple does
not belong to `multisetTupleSet id (fun _ ↦ 1) 2`. -/
theorem not_mem_multisetTupleSet_const_zero_fin_two :
    (fun _ : Fin 2 ↦ (0 : Fin 2)) ∉ multisetTupleSet (id : Fin 2 → Fin 2) (fun _ ↦ 1) 2 := by
  rw [mem_multisetTupleSet_iff]
  intro hEq
  have h1 := congr_fun hEq 1
  have h0 := empiricalCount_const_zero_fin_two.2
  dsimp at h1
  omega

end Witnesses

end Papers.arxiv_2204_10309
