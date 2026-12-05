module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. L. S. Prakasa Rao, "Remarks on some conditional generalized Borel-Cantelli lemmas",
arXiv:2211.15964 (2022-11-29), https://arxiv.org/abs/2211.15964.
Original paper copyright (c) 2022 B. L. S. Prakasa Rao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.BorelCantelli.Subsigma
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.PSeries

/-!
# Formalization Counterexamples for `arXiv:2211.15964`

Self-contained counterexamples on genuine probability spaces (`[IsProbabilityMeasure P]`,
measurable event sequences, and sub-$\sigma$-algebras `ℱ ≤ mΩ`) documenting each statement
discrepancy in `main.tex`:

- `Papers.arxiv_2211_15964.counterexample_theorem_1_2`
  (`main.tex:231`, Theorem 1.2): convergent sum hypothesis in place of divergent sum.
- `Papers.arxiv_2211_15964.counterexample_eq_1_1_theorem_3_4`
  (`main.tex:234–237, 407–411`, Eq. (1.1) and Theorem 3.4): prefix-only conditional independence
  versus full finite-subset conditional independence.
- `Papers.arxiv_2211_15964.counterexample_theorem_2_1_converse` and
  `Papers.arxiv_2211_15964.counterexample_theorem_2_1_converse_lebesgue`
  (`main.tex:335–343`, Theorem 2.1): non-necessity of divergence `(2.2)` from `(2.1)`.
- `Papers.arxiv_2211_15964.counterexample_line_363_formula`
  (`main.tex:362–363`): omitted complement superscripts on $A_{n+1}^c$ in the coefficient formula.
- `Papers.arxiv_2211_15964.counterexample_lemma_5_1`
  (`main.tex:483–491`, Lemma 5.1): deterministic `∃ n > m` outside `∀ᵐ ω`.
- `Papers.arxiv_2211_15964.counterexample_lemma_5_2_unconditional` and
  `Papers.arxiv_2211_15964.counterexample_lemma_5_2_det`
  (`main.tex:495–499`, Lemma 5.2): omitted conditioning `| ℱ` on the union and deterministic
  `∃ n > m` outside `∀ᵐ ω`.
- `Papers.arxiv_2211_15964.counterexample_lemma_5_3`
  (`main.tex:501–505`, Lemma 5.3): unbound upper index `j` distinct from `n`.
- `Papers.arxiv_2211_15964.counterexample_theorem_5_4`
  (`main.tex:511–517`, Theorem 5.4): deterministic `∃ n > m` outside `∀ᵐ ω`.

## Main declarations

- `Papers.arxiv_2211_15964.counterexample_theorem_1_2`
- `Papers.arxiv_2211_15964.counterexample_eq_1_1_theorem_3_4`
- `Papers.arxiv_2211_15964.counterexample_theorem_2_1_converse`
- `Papers.arxiv_2211_15964.counterexample_theorem_2_1_converse_lebesgue`
- `Papers.arxiv_2211_15964.counterexample_line_363_formula`
- `Papers.arxiv_2211_15964.counterexample_lemma_5_1`
- `Papers.arxiv_2211_15964.counterexample_lemma_5_2_unconditional`
- `Papers.arxiv_2211_15964.counterexample_lemma_5_2_det`
- `Papers.arxiv_2211_15964.counterexample_lemma_5_3`
- `Papers.arxiv_2211_15964.counterexample_theorem_5_4`

## Source correspondence

- `main.tex` (`arXiv:2211.15964`):
  - `main.tex:231` (Theorem 1.2) — `counterexample_theorem_1_2`.
  - `main.tex:234–237, 407–411` (Eq. (1.1), Theorem 3.4) — `counterexample_eq_1_1_theorem_3_4`.
  - `main.tex:335–343` (Theorem 2.1, converse `(2.1) → (2.2)`) —
    `counterexample_theorem_2_1_converse`, `counterexample_theorem_2_1_converse_lebesgue`.
  - `main.tex:362–363` (coefficient formula) — `counterexample_line_363_formula`.
  - `main.tex:483–491` (Lemma 5.1) — `counterexample_lemma_5_1`.
  - `main.tex:495–499` (Lemma 5.2) — `counterexample_lemma_5_2_unconditional`,
    `counterexample_lemma_5_2_det`.
  - `main.tex:501–505` (Lemma 5.3) — `counterexample_lemma_5_3`.
  - `main.tex:511–517` (Theorem 5.4) — `counterexample_theorem_5_4`.

## Formalization Notes

Each listed discrepancy in `main.tex` is witnessed below on an
explicit probability space satisfying all standing measurability and sub-$\sigma$-algebra
assumptions of the paper.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2211_15964

private lemma isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  classical
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma uniformOfFinset_univ_real {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α) :
    (Measure.uniformOfFinset (Finset.univ : Finset α)).real (s : Set α) =
      (s.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, Finset.card_univ]
  congr 2
  exact congrArg Finset.card (by ext x; simp)

private lemma condSetProb_bot_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) :
    condSetProb ⊥ P E = fun _ ↦ P.real E := by
  rw [condSetProb_def, condExp_bot]
  ext _
  exact integral_indicator_one hE

private lemma condSetProb_top_nat_eq (P : Measure ℕ) [IsFiniteMeasure P] (E : Set ℕ) :
    condSetProb (⊤ : MeasurableSpace ℕ) P E = E.indicator (1 : ℕ → ℝ) := by
  rw [condSetProb_def]
  exact condExp_of_stronglyMeasurable le_rfl
    (stronglyMeasurable_one.indicator MeasurableSpace.measurableSet_top)
    ((integrable_const (1 : ℝ)).indicator MeasurableSpace.measurableSet_top)

private lemma condSetProb_comap_fst_union_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ₁ : Measure α) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure β) [IsProbabilityMeasure μ₂] {S : Set α} (hS : MeasurableSet S)
    {T : Set β} (hT : MeasurableSet T) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      ((S ×ˢ Set.univ) ∪ (Sᶜ ×ˢ T)) =ᵐ[μ₁.prod μ₂]
      fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω.1 + Sᶜ.indicator (fun _ ↦ μ₂.real T) ω.1 := by
  classical
  let instProd : MeasurableSpace (α × β) := Prod.instMeasurableSpace
  let m : MeasurableSpace (α × β) := MeasurableSpace.comap Prod.fst inferInstance
  let E : Set (α × β) := (S ×ˢ Set.univ) ∪ (Sᶜ ×ˢ T)
  let g : α × β → ℝ :=
    fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω.1 + Sᶜ.indicator (fun _ ↦ μ₂.real T) ω.1
  have hE : @MeasurableSet (α × β) instProd E :=
    (hS.prod MeasurableSet.univ).union (hS.compl.prod hT)
  have hm : m ≤ instProd := measurable_fst.comap_le
  have hg_sm : StronglyMeasurable[m] g :=
    (((measurable_const.indicator hS).add (measurable_const.indicator hS.compl)).comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_int : Integrable g (μ₁.prod μ₂) :=
    Integrable.of_mem_Icc (min 1 (μ₂.real T)) (max 1 (μ₂.real T))
      (hg_sm.mono hm).aestronglyMeasurable.aemeasurable
      (ae_of_all _ fun ω ↦ by
        by_cases h : ω.1 ∈ S
        · simp [g, h]
        · simp [g, h])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hE)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun U hU _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hU with ⟨B, hB, rfl⟩
  have hBS_m : @MeasurableSet (α × β) instProd ((B ∩ S) ×ˢ Set.univ) :=
    (hB.inter hS).prod MeasurableSet.univ
  have hBSc_m : @MeasurableSet (α × β) instProd ((B ∩ Sᶜ) ×ˢ Set.univ) :=
    (hB.inter hS.compl).prod MeasurableSet.univ
  have hg_ind : Set.indicator (B ×ˢ Set.univ) g =
      Set.indicator ((B ∩ S) ×ˢ Set.univ) (fun _ ↦ (1 : ℝ)) +
        Set.indicator ((B ∩ Sᶜ) ×ˢ Set.univ) (fun _ ↦ μ₂.real T) := by
    ext ω
    simp only [Pi.add_apply, Set.indicator_apply]
    by_cases hωB : ω.1 ∈ B <;> by_cases hωS : ω.1 ∈ S <;> simp [g, hωB, hωS]
  have hlhs : ∫ ω in B ×ˢ Set.univ, g ω ∂(μ₁.prod μ₂) =
      μ₁.real (B ∩ S) + μ₁.real (B ∩ Sᶜ) * μ₂.real T := by
    rw [← integral_indicator (hB.prod MeasurableSet.univ), hg_ind, Pi.add_def,
      integral_add ((integrable_const (1 : ℝ)).indicator hBS_m)
        ((integrable_const (μ₂.real T)).indicator hBSc_m),
      integral_indicator hBS_m, integral_indicator hBSc_m,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  have hinter_eq : (B ×ˢ Set.univ) ∩ E = ((B ∩ S) ×ˢ Set.univ) ∪ ((B ∩ Sᶜ) ×ˢ T) := by
    ext ω
    simp only [E, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_union, Set.mem_compl_iff]
    tauto
  have hdisj : Disjoint ((B ∩ S) ×ˢ (Set.univ : Set β)) ((B ∩ Sᶜ) ×ˢ T) := by
    rw [Set.disjoint_iff]
    intro ω ⟨⟨⟨_, h1⟩, _⟩, ⟨⟨_, h2⟩, _⟩⟩
    exact h2 h1
  have hrhs : ∫ ω in B ×ˢ Set.univ, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂(μ₁.prod μ₂) =
      μ₁.real (B ∩ S) + μ₁.real (B ∩ Sᶜ) * μ₂.real T := by
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, hinter_eq,
      measureReal_union (μ := μ₁.prod μ₂) hdisj ((hB.inter hS.compl).prod hT)]
    simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ENNReal.toReal_mul]
  change ∫ ω in Prod.fst ⁻¹' B, g ω ∂(μ₁.prod μ₂) =
    ∫ ω in Prod.fst ⁻¹' B, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂(μ₁.prod μ₂)
  rw [show (Prod.fst : α × β → α) ⁻¹' B = B ×ˢ Set.univ by ext ω; simp, hlhs, hrhs]

private lemma ae_eval_of_singleton_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω₀ : Ω} (hpos : 0 < P {ω₀}) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) : Q ω₀ := by
  by_contra hnot
  have hsub : ({ω₀} : Set Ω) ⊆ {ω | ¬ Q ω} := fun ω hω ↦ by
    rw [Set.mem_singleton_iff.mp hω]; exact hnot
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hQ))

private lemma exists_mem_of_measure_pos_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} (hpos : 0 < P E) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) : ∃ ω ∈ E, Q ω := by
  by_contra hnone
  push Not at hnone
  exact hpos.ne' (measure_mono_null (fun ω hω ↦ hnone ω hω) (ae_iff.mp hQ))

private lemma geom_half_singleton_pos (k : ℕ) :
    0 < geometricMeasure ⟨1 / 2, by norm_num⟩ {k} := by
  have hp_ne : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; norm_num at this
  have hp_ne1 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 1 := by
    intro h; have := congrArg Subtype.val h; norm_num at this
  rw [geometricMeasure_singleton hp_ne k]
  exact ENNReal.ofReal_pos.mpr (geometricMeasure_pos hp_ne hp_ne1 k)

private lemma condSetProb_bot_rpow_eq_zero_of_tail_null {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {A A_star : ℕ → Set Ω}
    (hnull : ∀ n, P (A_star n) = 0) (α : ℕ → ℝ) (n : ℕ) :
    condSetProb ⊥ P ((A n)ᶜ ∩ A_star (n + 1)) =ᵐ[P] fun ω ↦
      (condSetProb ⊥ P (A n)ᶜ ω) ^ (α n) * condSetProb ⊥ P (A_star (n + 1)) ω := by
  have hlhs : condSetProb ⊥ P ((A n)ᶜ ∩ A_star (n + 1)) =ᵐ[P] 0 :=
    condSetProb_eq_zero_of_measure_eq_zero ⊥
      (measure_mono_null Set.inter_subset_right (hnull (n + 1)))
  have hrhs : condSetProb ⊥ P (A_star (n + 1)) =ᵐ[P] 0 :=
    condSetProb_eq_zero_of_measure_eq_zero ⊥ (hnull (n + 1))
  filter_upwards [hlhs, hrhs] with ω h1 h2
  simp only [Pi.zero_apply] at h1 h2
  rw [h1, h2, mul_zero]

/-- Formalization counterexample for the convergent-series Borel–Cantelli hypothesis on `Bool`
equipped with fair Bernoulli probability measure and `A n = ∅`: the events are measurable and
mutually independent with `∑' n, P (A (n + 1)) = 0 < ⊤`, yet `P (limsup A atTop) = 0 ≠ 1`. -/
theorem counterexample_theorem_1_2 :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let A : ℕ → Set Bool := fun _ ↦ ∅
    IsProbabilityMeasure P ∧
      (∀ n, MeasurableSet (A n)) ∧
      iIndepSet A P ∧
      Summable (fun n ↦ P.real (A (n + 1))) ∧
      (∑' n, P (A (n + 1))) < ⊤ ∧
      P (limsup A atTop) = 0 ∧
      P (limsup A atTop) ≠ 1 := by
  intro P A
  have hm : ∀ n, MeasurableSet (A n) := fun _ ↦ MeasurableSet.empty
  have hind : iIndepSet A P := by
    rw [iIndepSet_iff_meas_biInter hm]
    intro S
    by_cases hS : S = ∅
    · subst hS
      rw [show (⋂ j ∈ (∅ : Finset ℕ), A j) = Set.univ by ext; simp, Finset.prod_empty,
        measure_univ]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hbi : (⋂ j ∈ S, A j) = ∅ :=
        Set.eq_empty_of_subset_empty fun ω hω ↦ by simpa [A] using Set.mem_iInter₂.mp hω i hi
      have h0 : P (A i) = 0 := by simp [A]
      rw [hbi, measure_empty, Finset.prod_eq_zero hi h0]
  have hlim : limsup A atTop = ∅ := by simp [A]
  refine ⟨inferInstance, hm, hind, ?_, ?_, ?_, ?_⟩
  · simp [A]
  · simp [A]
  · simp [hlim]
  · simp [hlim]

/-- Formalization counterexample showing that prefix-only conditional independence (checked only
over initial segments `Finset.Icc 1 n`) does not yield the quantitative lower tail bound on `Bool`
with fair Bernoulli measure, `⊥`, `A 1 = ∅`, `A k = {true}` for `k ≥ 2`, and
`ψ N = 2 * N + 1`: at `n = 2, N = 2`, both `⋃ i ∈ Finset.Icc 2 (ψ 3), A i` and
`⋃ i ∈ Finset.Icc 1 (ψ 3), A i` have conditional probability `1 / 2 < 1 - Real.exp (-2)`. -/
theorem counterexample_eq_1_1_theorem_3_4 :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let A : ℕ → Set Bool := fun k ↦ if k ≤ 1 then ∅ else {true}
    let ψ : ℕ → ℕ := fun N ↦ 2 * N + 1
    IsProbabilityMeasure P ∧
      (⊥ : MeasurableSpace Bool) ≤ Bool.instMeasurableSpace ∧
      (∀ n, MeasurableSet (A n)) ∧
      (∀ n : ℕ, n ≥ 1 → condSetProb ⊥ P (⋂ i ∈ Finset.Icc 1 n, A i) =ᵐ[P]
        ∏ i ∈ Finset.Icc 1 n, condSetProb ⊥ P (A i)) ∧
      (∀ N : ℕ, N ≥ 1 → ∀ᵐ ω ∂P,
        (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N), condSetProb ⊥ P (A i) ω) ∧
      (∀ ω, condSetProb ⊥ P (⋃ i ∈ Finset.Icc 2 (ψ (2 + 2 - 1)), A i) ω = 1 / 2 ∧
        condSetProb ⊥ P (⋃ i ∈ Finset.Icc 1 (ψ (2 + 2 - 1)), A i) ω = 1 / 2 ∧
        (1 / 2 : ℝ) < 1 - Real.exp (-(2 : ℝ))) ∧
      ¬ (∀ n : ℕ, n ≥ 1 → ∀ N : ℕ, N ≥ 1 → ∀ᵐ ω ∂P, 1 - Real.exp (-(N : ℝ)) ≤
        condSetProb ⊥ P (⋃ i ∈ Finset.Icc 1 (ψ (n + N - 1)), A i) ω) ∧
      ¬ (∀ n : ℕ, n ≥ 1 → ∀ N : ℕ, N ≥ 1 → ∀ᵐ ω ∂P, 1 - Real.exp (-(N : ℝ)) ≤
        condSetProb ⊥ P (⋃ i ∈ Finset.Icc n (ψ (n + N - 1)), A i) ω) := by
  intro P A ψ
  have hA_m : ∀ n, MeasurableSet (A n) := fun n ↦ by
    by_cases hn : n ≤ 1 <;> simp [A, hn]
  have hP_true : P.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton true) (Set.mem_singleton true) (by decide)
  have hce_1 : condSetProb (⊥ : MeasurableSpace Bool) P (A 1) = 0 := by
    simp only [A, le_refl, ↓reduceIte, condSetProb_empty]
  have hce_ge2 : ∀ k ≥ 2, condSetProb (⊥ : MeasurableSpace Bool) P (A k) = fun _ ↦ (1 / 2 : ℝ) :=
    fun k hk ↦ by
      have hnot : ¬ k ≤ 1 := by omega
      simp only [A, hnot, ↓reduceIte]
      rw [condSetProb_bot_eq P (measurableSet_singleton true), hP_true]
  have hpref : ∀ n : ℕ, n ≥ 1 →
      condSetProb (⊥ : MeasurableSpace Bool) P (⋂ i ∈ Finset.Icc 1 n, A i) =ᵐ[P]
        ∏ i ∈ Finset.Icc 1 n, condSetProb (⊥ : MeasurableSpace Bool) P (A i) := fun n hn ↦ by
    have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hinter : (⋂ i ∈ Finset.Icc 1 n, A i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro h
      have h1 := h 1 ⟨le_rfl, hn⟩
      simp [A] at h1
    rw [hinter, condSetProb_empty]
    refine EventuallyEq.of_eq ?_
    ext ω
    rw [Finset.prod_apply]
    exact (Finset.prod_eq_zero h1mem (by rw [hce_1]; rfl)).symm
  have hrate : ∀ N : ℕ, N ≥ 1 → ∀ᵐ ω ∂P,
      (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N), condSetProb (⊥ : MeasurableSpace Bool) P (A i) ω :=
    fun N _ ↦ ae_of_all _ fun ω ↦ by
      have hsplit : Finset.Icc 1 (ψ N) = insert 1 (Finset.Icc 2 (ψ N)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, ψ]; omega
      rw [hsplit, Finset.sum_insert (by simp), hce_1, Pi.zero_apply, zero_add]
      have hsum : ∑ i ∈ Finset.Icc 2 (ψ N), condSetProb (⊥ : MeasurableSpace Bool) P (A i) ω =
          ∑ _ ∈ Finset.Icc 2 (ψ N), (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hce_ge2 i (Finset.mem_Icc.mp hi).1]
      rw [hsum, Finset.sum_const, Nat.card_Icc, show ψ N + 1 - 2 = 2 * N by simp [ψ],
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf; exact le_rfl
  have hU2 : (⋃ i ∈ Finset.Icc 2 (ψ (2 + 2 - 1)), A i) = {true} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_singleton_iff, ψ]
    refine ⟨fun ⟨i, hi, hω⟩ ↦ ?_, fun hω ↦ ⟨2, by omega, by simpa [A] using hω⟩⟩
    have hnot : ¬ i ≤ 1 := by omega
    simpa [A, hnot] using hω
  have hU1 : (⋃ i ∈ Finset.Icc 1 (ψ (2 + 2 - 1)), A i) = {true} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_singleton_iff, ψ]
    refine ⟨fun ⟨i, hi, hω⟩ ↦ ?_, fun hω ↦ ⟨2, by omega, by simpa [A] using hω⟩⟩
    by_cases hi1 : i ≤ 1
    · simp [A, hi1] at hω
    · simpa [A, hi1] using hω
  have hhalf_lt : (1 / 2 : ℝ) < 1 - Real.exp (-(2 : ℝ)) := by
    have hexp : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hneg : Real.exp (-(2 : ℝ)) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp
    linarith
  have hceU2 : ∀ ω, condSetProb (⊥ : MeasurableSpace Bool) P
      (⋃ i ∈ Finset.Icc 2 (ψ (2 + 2 - 1)), A i) ω = 1 / 2 := fun ω ↦ by
    rw [hU2, condSetProb_bot_eq P (measurableSet_singleton true), hP_true]
  have hceU1 : ∀ ω, condSetProb (⊥ : MeasurableSpace Bool) P
      (⋃ i ∈ Finset.Icc 1 (ψ (2 + 2 - 1)), A i) ω = 1 / 2 := fun ω ↦ by
    rw [hU1, condSetProb_bot_eq P (measurableSet_singleton true), hP_true]
  refine ⟨inferInstance, bot_le, hA_m, hpref, hrate,
    fun ω ↦ ⟨hceU2 ω, hceU1 ω, hhalf_lt⟩, ?_, ?_⟩
  · intro hbad
    obtain ⟨ω, hω⟩ := (hbad 2 (by norm_num) 2 (by norm_num)).exists
    rw [hceU1 ω] at hω
    linarith
  · intro hbad
    obtain ⟨ω, hω⟩ := (hbad 2 (by norm_num) 2 (by norm_num)).exists
    rw [hceU2 ω] at hω
    linarith

/-- Formalization counterexample on `ℕ → Bool` with infinite product fair Bernoulli measure,
`⊥`, `A n = {x | x n = true}`, and `α n = 2⁻¹ ^ n > 0`: the power-coefficient relation and
`condSetProb ⊥ P (limsup A atTop) =ᵐ[P] 1` hold, yet
`∑' n, α (n + 1) * condSetProb ⊥ P (A (n + 1)) ω = 1 / 2 < ∞` almost surely. -/
theorem counterexample_theorem_2_1_converse :
    let P : Measure (ℕ → Bool) :=
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
    let A : ℕ → Set (ℕ → Bool) := fun n ↦ {x | x n = true}
    let A_star : ℕ → Set (ℕ → Bool) := fun n ↦ ⋂ k ≥ n, (A k)ᶜ
    let α : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
    IsProbabilityMeasure P ∧
      (⊥ : MeasurableSpace (ℕ → Bool)) ≤ MeasurableSpace.pi ∧
      (∀ n, MeasurableSet (A n)) ∧
      iIndepSet A P ∧
      (∀ n, 0 < α n) ∧
      (∀ n, P.real (A n) = 1 / 2 ∧ P.real (A n)ᶜ = 1 / 2) ∧
      (∀ n, condSetProb ⊥ P ((A n)ᶜ ∩ A_star (n + 1)) =ᵐ[P] fun ω ↦
        (condSetProb ⊥ P (A n)ᶜ ω) ^ (α n) * condSetProb ⊥ P (A_star (n + 1)) ω) ∧
      condSetProb ⊥ P (limsup A atTop) =ᵐ[P] 1 ∧
      ∀ᵐ ω ∂P, Summable (fun n ↦ α (n + 1) * condSetProb ⊥ P (A (n + 1)) ω) ∧
        ∑' n, α (n + 1) * condSetProb ⊥ P (A (n + 1)) ω = 1 / 2 := by
  intro P A A_star α
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply n)
  have hind : iIndepSet A P := by
    classical
    have hfun := iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
    rw [iIndepSet_iff]
    intro S f hf
    have h_ex : ∀ i ∈ S, ∃ s : Set Bool, MeasurableSet s ∧
        f i = (fun x : ℕ → Bool ↦ x i) ⁻¹' s := fun i hi ↦ by
      rcases measurableSet_generateFrom_singleton_iff.mp (hf i hi) with h | h | h | h
      · exact ⟨∅, MeasurableSet.empty, h⟩
      · exact ⟨{true}, measurableSet_singleton true, h⟩
      · exact ⟨{true}ᶜ, (measurableSet_singleton true).compl, h⟩
      · exact ⟨Set.univ, MeasurableSet.univ, h⟩
    choose s hs hfeq using h_ex
    let s' (i : ℕ) : Set Bool := if hi : i ∈ S then s i hi else Set.univ
    have h1 : (⋂ i ∈ S, f i) = ⋂ i ∈ S, (fun x : ℕ → Bool ↦ x i) ⁻¹' s' i :=
      Set.iInter₂_congr fun i hi ↦ by simp only [s', hi, ↓reduceDIte, hfeq i hi]
    have h2 : (∏ i ∈ S, P (f i)) =
        ∏ i ∈ S, P ((fun x : ℕ → Bool ↦ x i) ⁻¹' s' i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp only [s', hi, ↓reduceDIte, hfeq i hi]
    rw [h1, h2]
    exact hfun.measure_inter_preimage_eq_mul S fun i hi ↦ by
      simp only [s', hi, ↓reduceDIte]; exact hs i hi
  have hμ_true : (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton true) (Set.mem_singleton true) (by decide)
  have hμ_false : (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) {false} =
      ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_measureReal (h := measure_ne_top _ _),
      bernoulliMeasure_real_apply_of_notMem_of_mem ⟨1 / 2, by norm_num⟩
        (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
    norm_num
  have hP_An : ∀ n, P.real (A n) = 1 / 2 ∧ P.real (A n)ᶜ = 1 / 2 := fun n ↦ by
    have hAn_real : P.real (A n) = 1 / 2 := by
      rw [show A n = (fun x : ℕ → Bool ↦ x n) ⁻¹' {true} from rfl, measureReal_def,
        ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true),
        Measure.infinitePi_map_eval, ← measureReal_def, hμ_true]
    have hAnc_real : P.real (A n)ᶜ = 1 / 2 := by
      rw [measureReal_compl (hAm n), hAn_real, probReal_univ]; norm_num
    exact ⟨hAn_real, hAnc_real⟩
  have hAstar_null : ∀ n, P (A_star n) = 0 := fun n ↦ by
    have hle : ∀ m : ℕ, P (A_star n) ≤ (ENNReal.ofReal (1 / 2)) ^ m := fun m ↦ by
      have hsub : A_star n ⊆ Set.pi (Finset.Ico n (n + m) : Finset ℕ) (fun _ ↦ {false}) := by
        intro x hx k hk
        have hmem := Set.mem_iInter₂.mp hx k (Finset.mem_Ico.mp (Finset.mem_coe.mp hk)).1
        simpa [A] using hmem
      refine (measure_mono hsub).trans ?_
      rw [Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton false,
        Finset.prod_congr rfl (fun _ _ ↦ hμ_false), Finset.prod_const, Nat.card_Ico,
        Nat.add_sub_cancel_left]
    have htend : Tendsto (fun m : ℕ ↦ (ENNReal.ofReal (1 / 2)) ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) zero_le
  have hlim_compl : (limsup A atTop)ᶜ = ⋃ n, A_star n := by
    rw [limsup_eq_iInf_iSup_of_nat]
    ext ω
    simp [A_star]
  have hlim_one : condSetProb (⊥ : MeasurableSpace (ℕ → Bool)) P (limsup A atTop) =ᵐ[P] 1 :=
    condSetProb_eq_one_of_measure_compl_eq_zero bot_le
      (by rw [hlim_compl]; exact measure_iUnion_null hAstar_null)
  have hce_An : ∀ n, condSetProb (⊥ : MeasurableSpace (ℕ → Bool)) P (A n) = fun _ ↦ (1 / 2 : ℝ) :=
    fun n ↦ by rw [condSetProb_bot_eq P (hAm n), (hP_An n).1]
  refine ⟨inferInstance, bot_le, hAm, hind, fun n ↦ by positivity, hP_An,
    fun n ↦ condSetProb_bot_rpow_eq_zero_of_tail_null P hAstar_null α n, hlim_one, ?_⟩
  refine ae_of_all _ fun ω ↦ ?_
  have hterm : (fun n : ℕ ↦ α (n + 1) * condSetProb ⊥ P (A (n + 1)) ω) =
      fun n : ℕ ↦ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    ext n
    rw [hce_An (n + 1)]
    simp only [α, pow_succ']
    ring
  rw [hterm]
  have hgs := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
    (by norm_num)).mul_left (1 / 4 : ℝ)
  exact ⟨hgs.summable, hgs.tsum_eq.trans (by norm_num)⟩

/-- Formalization counterexample on `[0, 1]` with restricted Lebesgue measure
`volume.restrict (Set.Icc 0 1)`, `⊥`, shrinking complements `(A n)ᶜ = (-∞, 2⁻¹ ^ n]`, and
`α n = 1 / (n + 1) ^ 2 > 0`: `0 < P.real (A n) < 1`, `P.real (A n)ᶜ = 2⁻¹ ^ n`, the
power-coefficient relation and `condSetProb ⊥ P (limsup A atTop) =ᵐ[P] 1` hold, yet
`fun n ↦ α (n + 1) * condSetProb ⊥ P (A (n + 1)) ω` is summable almost surely. -/
theorem counterexample_theorem_2_1_converse_lebesgue :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let A : ℕ → Set ℝ := fun n ↦ Set.Ioi ((2 : ℝ)⁻¹ ^ n)
    let A_star : ℕ → Set ℝ := fun n ↦ ⋂ k ≥ n, (A k)ᶜ
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 2
    IsProbabilityMeasure P ∧
      (⊥ : MeasurableSpace ℝ) ≤ Real.measurableSpace ∧
      (∀ n, MeasurableSet (A n)) ∧
      (∀ n, 0 < α n) ∧
      (∀ n : ℕ, n ≥ 1 → P.real (A n) = 1 - (2 : ℝ)⁻¹ ^ n ∧ P.real (A n)ᶜ = (2 : ℝ)⁻¹ ^ n ∧
        0 < P.real (A n) ∧ P.real (A n) < 1) ∧
      (∀ n, condSetProb ⊥ P ((A n)ᶜ ∩ A_star (n + 1)) =ᵐ[P] fun ω ↦
        (condSetProb ⊥ P (A n)ᶜ ω) ^ (α n) * condSetProb ⊥ P (A_star (n + 1)) ω) ∧
      condSetProb ⊥ P (limsup A atTop) =ᵐ[P] 1 ∧
      ∀ᵐ ω ∂P, Summable (fun n ↦ α (n + 1) * condSetProb ⊥ P (A (n + 1)) ω) := by
  intro P A A_star α
  have hP : IsProbabilityMeasure P := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_Ioi
  have hP_Anc : ∀ n, P.real (A n)ᶜ = (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    have hpow_nn : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    have hpow_le : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcompl : (A n)ᶜ = Set.Iic ((2 : ℝ)⁻¹ ^ n) := by simp [A]
    have hinter : Set.Iic ((2 : ℝ)⁻¹ ^ n) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 ((2 : ℝ)⁻¹ ^ n) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hpow_le⟩⟩
    rw [hcompl, measureReal_def, Measure.restrict_apply measurableSet_Iic, hinter,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hpow_nn]
  have hP_An : ∀ n, P.real (A n) = 1 - (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    have h1 := measureReal_compl (μ := P) (hAm n)
    rw [probReal_univ] at h1
    linarith [hP_Anc n]
  have hP_bds : ∀ n : ℕ, n ≥ 1 → P.real (A n) = 1 - (2 : ℝ)⁻¹ ^ n ∧
      P.real (A n)ᶜ = (2 : ℝ)⁻¹ ^ n ∧ 0 < P.real (A n) ∧ P.real (A n) < 1 := fun n hn ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hle_half : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    refine ⟨hP_An n, hP_Anc n, ?_, ?_⟩
    · rw [hP_An n]; linarith
    · rw [hP_An n]; linarith
  have hAstar_null : ∀ n, P (A_star n) = 0 := fun n ↦ by
    have hsub : A_star n ⊆ Set.Iic (0 : ℝ) := fun x hx ↦ by
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat n)
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_
      have hk := Set.mem_iInter₂.mp hx (k + n) (Nat.le_add_left n k)
      simpa [A] using hk
    have hIic0 : P (Set.Iic (0 : ℝ)) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iic]
      have hinter : Set.Iic (0 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = {0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ le_antisymm h1 h2, fun hx ↦ by subst hx; norm_num⟩
      rw [hinter, Real.volume_singleton]
    exact measure_mono_null hsub hIic0
  have hlim_compl : (limsup A atTop)ᶜ = ⋃ n, A_star n := by
    rw [limsup_eq_iInf_iSup_of_nat]
    ext ω
    simp [A_star]
  have hlim_one : condSetProb (⊥ : MeasurableSpace ℝ) P (limsup A atTop) =ᵐ[P] 1 :=
    condSetProb_eq_one_of_measure_compl_eq_zero bot_le
      (by rw [hlim_compl]; exact measure_iUnion_null hAstar_null)
  refine ⟨hP, bot_le, hAm, fun n ↦ by positivity, hP_bds,
    fun n ↦ condSetProb_bot_rpow_eq_zero_of_tail_null P hAstar_null α n, hlim_one, ?_⟩
  refine ae_of_all _ fun ω ↦ ?_
  have hbase : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) := by
    have hsum2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [Nat.cast_add, add_assoc] using (summable_nat_add_iff 2).mpr hsum2
  refine hbase.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [condSetProb_bot_eq P (hAm (n + 1)), hP_An (n + 1)]
    have hle1 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle1)
  · rw [condSetProb_bot_eq P (hAm (n + 1)), hP_An (n + 1)]
    have hle1 : 1 - (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 :=
      by linarith [show 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) by positivity]
    have hα : α (n + 1) = 1 / ((n : ℝ) + 2) ^ 2 := by
      simp only [α, Nat.cast_add, Nat.cast_one]; ring_nf
    rw [hα]
    exact mul_le_of_le_one_right (by positivity) hle1

/-- Formalization counterexample on `Fin 8` with uniform probability measure and `⊥` showing
that the coefficient formula omitting complement superscripts on the second event disagrees with
the power-`A₁ᶜ` coefficient `β = 2` between `A₁ᶜ` and `A₂ᶜ`. -/
theorem counterexample_line_363_formula :
    let P : Measure (Fin 8) := Measure.uniformOfFinset Finset.univ
    let E₁ : Set (Fin 8) := {4, 5, 6, 7}
    let E₂ : Set (Fin 8) := {0, 1, 2, 4}
    IsProbabilityMeasure P ∧
      (⊥ : MeasurableSpace (Fin 8)) ≤ Fin.instMeasurableSpace 8 ∧
      MeasurableSet E₁ ∧ MeasurableSet E₂ ∧
      P.real E₁ᶜ = 1 / 2 ∧ P.real E₂ = 1 / 2 ∧ P.real E₂ᶜ = 1 / 2 ∧
      P.real (E₁ᶜ ∩ E₂ᶜ) = 1 / 8 ∧ P.real (E₁ᶜ ∩ E₂) = 3 / 8 ∧
      condSetProb ⊥ P (E₁ᶜ ∩ E₂ᶜ) =ᵐ[P]
        (fun ω ↦ (condSetProb ⊥ P E₁ᶜ ω) ^ (2 : ℝ) * condSetProb ⊥ P E₂ᶜ ω) ∧
      ∀ ω, (Real.log (condSetProb ⊥ P (E₁ᶜ ∩ E₂) ω) - Real.log (condSetProb ⊥ P E₂ ω)) /
        Real.log (condSetProb ⊥ P E₁ᶜ ω) ≠ 2 := by
  intro P E₁ E₂
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformOfFinset_univ
  have hE₁m : MeasurableSet E₁ := MeasurableSpace.measurableSet_top
  have hE₂m : MeasurableSet E₂ := MeasurableSpace.measurableSet_top
  have hE₁c_eq : E₁ᶜ = (({0, 1, 2, 3} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; fin_cases x <;> simp [E₁]
  have hE₂_eq : E₂ = (({0, 1, 2, 4} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; fin_cases x <;> simp [E₂]
  have hE₂c_eq : E₂ᶜ = (({3, 5, 6, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; fin_cases x <;> simp [E₂]
  have h12c_eq : E₁ᶜ ∩ E₂ᶜ = (({3} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; fin_cases x <;> simp [E₁, E₂]
  have h12_eq : E₁ᶜ ∩ E₂ = (({0, 1, 2} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; fin_cases x <;> simp [E₁, E₂]
  have hP1c : P.real E₁ᶜ = 1 / 2 := by rw [hE₁c_eq, uniformOfFinset_univ_real]; norm_num
  have hP2 : P.real E₂ = 1 / 2 := by rw [hE₂_eq, uniformOfFinset_univ_real]; norm_num
  have hP2c : P.real E₂ᶜ = 1 / 2 := by rw [hE₂c_eq, uniformOfFinset_univ_real]; norm_num
  have hP12c : P.real (E₁ᶜ ∩ E₂ᶜ) = 1 / 8 := by rw [h12c_eq, uniformOfFinset_univ_real]; norm_num
  have hP12 : P.real (E₁ᶜ ∩ E₂) = 3 / 8 := by rw [h12_eq, uniformOfFinset_univ_real]; norm_num
  refine ⟨hP, bot_le, hE₁m, hE₂m, hP1c, hP2, hP2c, hP12c, hP12, ?_, ?_⟩
  · refine EventuallyEq.of_eq ?_
    ext ω
    rw [condSetProb_bot_eq P (hE₁m.compl.inter hE₂m.compl),
      condSetProb_bot_eq P hE₁m.compl, condSetProb_bot_eq P hE₂m.compl,
      hP12c, hP1c, hP2c]
    norm_num
  · intro ω
    rw [condSetProb_bot_eq P (hE₁m.compl.inter hE₂m), condSetProb_bot_eq P hE₂m,
      condSetProb_bot_eq P hE₁m.compl, hP12, hP2, hP1c]
    intro heq
    have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hmul : Real.log (3 / 8 : ℝ) - Real.log (1 / 2 : ℝ) = 2 * Real.log (1 / 2 : ℝ) :=
      (div_eq_iff hlog_ne).mp heq
    have hpow : Real.log (3 / 8 : ℝ) = Real.log ((1 / 2 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow, Nat.cast_ofNat]; linarith
    have hinj := Real.log_injOn_pos (by norm_num : (3 / 8 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : ((1 / 2 : ℝ) ^ (3 : ℕ)) ∈ Set.Ioi 0) hpow
    norm_num at hinj

/-- Formalization counterexample on `ℕ` with geometric probability measure `p = 1 / 2`, `⊤`,
`A i = {k | k < i}`, and `a j = 1`: `limsup a atTop ≤ condSetProb ⊤ P (limsup A atTop) ω` holds
everywhere, yet for `m = 1, ℓ = 1` and every `n > 1`, `P {n + 1} > 0` and
`condSetProb ⊤ P (⋃ i ∈ Finset.Icc 2 n, A i) (n + 1) + 2⁻¹ ^ 1 < a (n + 1)`. -/
theorem counterexample_lemma_5_1 :
    let P : Measure ℕ := geometricMeasure ⟨1 / 2, by norm_num⟩
    let A : ℕ → Set ℕ := fun i ↦ {k | k < i}
    let a : ℕ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧
      (⊤ : MeasurableSpace ℕ) ≤ Nat.instMeasurableSpace ∧
      (∀ i, MeasurableSet (A i)) ∧
      limsup a atTop = 1 ∧
      (∀ᵐ ω ∂P, limsup a atTop ≤ condSetProb (⊤ : MeasurableSpace ℕ) P (limsup A atTop) ω) ∧
      (∀ n > 1, 0 < P {n + 1} ∧
        condSetProb (⊤ : MeasurableSpace ℕ) P (⋃ i ∈ Finset.Icc 2 n, A i) (n + 1) +
          (2 : ℝ)⁻¹ ^ 1 < a (n + 1)) ∧
      ¬ (∃ n > 1, ∀ j > n, ∀ᵐ ω ∂P,
        a j ≤ condSetProb (⊤ : MeasurableSpace ℕ) P (⋃ i ∈ Finset.Icc 2 n, A i) ω +
          (2 : ℝ)⁻¹ ^ 1) := by
  intro P A a
  have hlim_A : limsup A atTop = Set.univ := by
    ext k
    simp only [mem_limsup_iff_frequently_mem, frequently_atTop, Set.mem_univ, iff_true]
    intro N
    exact ⟨max N (k + 1), le_max_left _ _, by simp [A]⟩
  have hlim_a : limsup a atTop = 1 := limsup_const 1
  have hce_lim : condSetProb (⊤ : MeasurableSpace ℕ) P (limsup A atTop) = 1 := by
    rw [hlim_A]; exact condSetProb_univ le_rfl
  have hfail : ∀ n > 1, 0 < P {n + 1} ∧
      condSetProb (⊤ : MeasurableSpace ℕ) P (⋃ i ∈ Finset.Icc 2 n, A i) (n + 1) +
        (2 : ℝ)⁻¹ ^ 1 < a (n + 1) := by
    intro n _
    have hnotmem : n + 1 ∉ ⋃ i ∈ Finset.Icc 2 n, A i := by
      simp only [Set.mem_iUnion, Finset.mem_Icc, A, Set.mem_ofPred_eq, not_exists, not_lt]
      intro i hi; omega
    have hce0 :
        condSetProb (⊤ : MeasurableSpace ℕ) P (⋃ i ∈ Finset.Icc 2 n, A i) (n + 1) = 0 := by
      rw [condSetProb_top_nat_eq P _, Set.indicator_of_notMem hnotmem]
    refine ⟨geom_half_singleton_pos (n + 1), ?_⟩
    rw [hce0]; norm_num [a]
  refine ⟨inferInstance, le_rfl, fun _ ↦ MeasurableSpace.measurableSet_top, hlim_a, ?_, hfail, ?_⟩
  · refine ae_of_all _ fun ω ↦ ?_
    rw [hlim_a, hce_lim]
    simp only [Pi.one_apply, le_refl]
  · rintro ⟨n, hn, hj⟩
    obtain ⟨hpos, _⟩ := hfail n hn
    have hae := ae_eval_of_singleton_pos hpos (hj (n + 1) (Nat.lt_succ_self n))
    linarith

/-- Formalization counterexample on `Bool × ℝ` with `(bernoulliMeasure (1 / 10)).prod
(volume.restrict [0, 1])`, `comap Prod.fst _`, and
`A i = {ω | ω.1 = true ∨ ω.2 ∈ (0, 1 / (i + 1)]}`: the conditional series diverges almost surely,
yet replacing `condSetProb` by unconditional probability `P.real` on the union fails even when `n`
is allowed to depend on `ω`, since on `{ω | ω.1 = true}` (of measure `1 / 10 > 0`) the ratio
equals `1` while the unconditional bound at `m = 10, ℓ = 2` equals `7 / 40 + 1 / 4 = 17 / 40 < 1`.
-/
theorem counterexample_lemma_5_2_unconditional :
    let μ₁ : Measure Bool := bernoulliMeasure true false ⟨1 / 10, by norm_num⟩
    let μ₂ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P : Measure (Bool × ℝ) := μ₁.prod μ₂
    let A : ℕ → Set (Bool × ℝ) :=
      fun i ↦ {ω | ω.1 = true ∨ ω.2 ∈ Set.Ioc (0 : ℝ) (1 / ((i : ℝ) + 1))}
    IsProbabilityMeasure P ∧
      MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance ≤
        Prod.instMeasurableSpace ∧
      (∀ i, MeasurableSet (A i)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N,
        condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) ω) atTop atTop) ∧
      (∀ᵐ ω ∂P, ¬ Summable (fun i ↦
        condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A (i + 1)) ω)) ∧
      0 < P {ω | ω.1 = true} ∧
      (∀ n > 10, P.real (⋃ i ∈ Finset.Icc 11 n, A i) = 7 / 40) ∧
      ¬ (∀ᵐ ω ∂P, ∃ n > 10, ∀ j > n,
        (∑ k ∈ Finset.Icc 1 j,
          condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A k) ω) ^ 2 /
          (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
            condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i ∩ A k) ω) ≤
          P.real (⋃ i ∈ Finset.Icc 11 n, A i) + (2 : ℝ)⁻¹ ^ 2) ∧
      ¬ (∃ n > 10, ∀ j > n, ∀ᵐ ω ∂P,
        (∑ k ∈ Finset.Icc 1 j,
          condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A k) ω) ^ 2 /
          (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
            condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i ∩ A k) ω) ≤
          P.real (⋃ i ∈ Finset.Icc 11 n, A i) + (2 : ℝ)⁻¹ ^ 2) := by
  intro μ₁ μ₂ P A
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  have hAm : ∀ i, MeasurableSet (A i) := fun i ↦
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd measurableSet_Ioc)
  have hA_eq : ∀ i, A i = (({true} : Set Bool) ×ˢ Set.univ) ∪
      (({true} : Set Bool)ᶜ ×ˢ Set.Ioc (0 : ℝ) (1 / ((i : ℝ) + 1))) := fun i ↦ by
    ext ⟨b, x⟩; cases b <;> simp [A]
  have hA_inter : ∀ i k, A i ∩ A k = A (max i k) := fun i k ↦ by
    ext ω
    cases hb : ω.1
    · simp only [A, hb, Bool.false_eq_true, false_or, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩
        refine ⟨h0, ?_⟩
        rcases le_total i k with hik | hki
        · rw [max_eq_right hik]; exact h2
        · rw [max_eq_left hki]; exact h1
      · rintro ⟨h0, hm⟩
        have hi : 1 / (((max i k : ℕ) : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (add_le_add_left (by exact_mod_cast le_max_left i k) 1)
        have hk : 1 / (((max i k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (add_le_add_left (by exact_mod_cast le_max_right i k) 1)
        exact ⟨⟨h0, hm.trans hi⟩, ⟨h0, hm.trans hk⟩⟩
    · simp [A, hb]
  have hμ₂_Ioc : ∀ i : ℕ, μ₂.real (Set.Ioc (0 : ℝ) (1 / ((i : ℝ) + 1))) =
      1 / ((i : ℝ) + 1) := fun i ↦ by
    have hle1 : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ i by positivity])
    have hinter : Set.Ioc (0 : ℝ) (1 / ((i : ℝ) + 1)) ∩ Set.Icc (0 : ℝ) 1 =
        Set.Ioc 0 (1 / ((i : ℝ) + 1)) :=
      Set.inter_eq_left.mpr fun x ⟨hx0, hx1⟩ ↦ ⟨hx0.le, hx1.trans hle1⟩
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hce_A : ∀ i, condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
      P (A i) =ᵐ[P] fun ω ↦ if ω.1 = true then 1 else 1 / ((i : ℝ) + 1) := fun i ↦ by
    rw [hA_eq i]
    filter_upwards [condSetProb_comap_fst_union_prod μ₁ μ₂
      (measurableSet_singleton true) measurableSet_Ioc] with ω hω
    refine hω.trans ?_
    by_cases h1 : ω.1 = true
    · simp [h1]
    · have hf : ω.1 = false := Bool.eq_false_iff.mpr h1
      simp only [hf, Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true,
        Set.indicator_of_notMem, Set.mem_compl_iff, Set.indicator_of_mem, zero_add, ↓reduceIte]
      exact hμ₂_Ioc i
  have hce_all : ∀ᵐ ω ∂P, ∀ i,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
        P (A i) ω = if ω.1 = true then 1 else 1 / ((i : ℝ) + 1) :=
    ae_all_iff.mpr hce_A
  have hce_inter_all : ∀ᵐ ω ∂P, ∀ i k,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
        P (A i ∩ A k) ω = if ω.1 = true then 1 else 1 / (((max i k : ℕ) : ℝ) + 1) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ by
      rw [hA_inter i k]; exact hce_A (max i k)
  have hdiv : ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
        P (A i) ω) atTop atTop := by
    filter_upwards [hce_all] with ω hω
    by_cases h1 : ω.1 = true
    · have heq : (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N,
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
            P (A i) ω) = fun N : ℕ ↦ (N : ℝ) := by
        ext N
        simp only [Finset.sum_congr rfl (fun i _ ↦ hω i), h1, ↓reduceIte, Finset.sum_const,
          Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      rw [heq]
      exact tendsto_natCast_atTop_atTop
    · have hharm : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N, 1 / ((i : ℝ) + 1))
          atTop atTop := by
        have hbase := Real.tendsto_sum_range_one_div_nat_succ_atTop
        have hshift : (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N, 1 / ((i : ℝ) + 1)) =
            fun N : ℕ ↦ (∑ i ∈ Finset.range (N + 1), (1 : ℝ) / ((i : ℝ) + 1)) - 1 := by
          ext N
          have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
          have hsum := Finset.sum_range_eq_add_Ico (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1))
            (by omega : 1 ≤ N + 1)
          simp only [Nat.cast_zero, zero_add, div_one] at hsum
          rw [hIcc]
          linarith
        rw [hshift]
        exact (hbase.comp (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds
      refine hharm.congr fun N ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hf : ω.1 = false := Bool.eq_false_iff.mpr h1
      rw [hω i]
      simp [hf]
  have hnsum : ∀ᵐ ω ∂P, ¬ Summable (fun i ↦
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
        P (A (i + 1)) ω) := by
    filter_upwards [hdiv, ae_all_iff.mpr fun i ↦ condSetProb_nonneg_ae
      (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P (A (i + 1))]
      with ω hω hnn hsum
    have hbd : ∀ N : ℕ, ∑ i ∈ Finset.Icc 1 N,
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
          P (A i) ω ≤
        ∑' i : ℕ, condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
          P (A (i + 1)) ω := fun N ↦ by
      have hre : ∑ i ∈ Finset.Icc 1 N,
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
            P (A i) ω =
          ∑ i ∈ Finset.range N,
            condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
              P (A (i + 1)) ω := by
        have hIcc : Finset.Icc 1 N = Finset.Ico 1 (1 + N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
      rw [hre]
      exact hsum.sum_le_tsum (Finset.range N) fun i _ ↦ hnn i
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hω ((∑' i : ℕ,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
        P (A (i + 1)) ω) + 1)).exists
    linarith [hbd N]
  have hpos_true : 0 < P {ω | ω.1 = true} := by
    have heq : ({ω : Bool × ℝ | ω.1 = true} : Set (Bool × ℝ)) =
        ({true} : Set Bool) ×ˢ Set.univ := by
      ext ω; simp
    rw [heq, Measure.prod_prod, measure_univ, mul_one,
      ← ofReal_measureReal (h := measure_ne_top _ _),
      bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 10, by norm_num⟩
        (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
    norm_num
  have hP_union : ∀ n > 10, P.real (⋃ i ∈ Finset.Icc 11 n, A i) = 7 / 40 := fun n hn ↦ by
    have hunion : (⋃ i ∈ Finset.Icc 11 n, A i) = A 11 := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_Icc]
      refine ⟨fun ⟨i, hi, hω⟩ ↦ ?_, fun hω ↦ ⟨11, ⟨le_rfl, hn⟩, hω⟩⟩
      rcases hω with h1 | ⟨h0, hle⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h0, hle.trans (one_div_le_one_div_of_le (by norm_num) ?_)⟩
        exact add_le_add_left (by exact_mod_cast hi.1) 1
    have hdisj : Disjoint (({true} : Set Bool) ×ˢ (Set.univ : Set ℝ))
        (({true} : Set Bool)ᶜ ×ˢ Set.Ioc (0 : ℝ) (1 / ((11 : ℝ) + 1))) := by
      rw [Set.disjoint_iff]
      intro ω ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact h2 h1
    rw [hunion, hA_eq 11]
    dsimp only [Nat.cast_ofNat]
    rw [measureReal_union (μ := P) hdisj
      ((measurableSet_singleton true).compl.prod measurableSet_Ioc)]
    have h1 : P.real (({true} : Set Bool) ×ˢ Set.univ) = 1 / 10 := by
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
        bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 10, by norm_num⟩
          (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
    have h2 : P.real (({true} : Set Bool)ᶜ ×ˢ Set.Ioc (0 : ℝ) (1 / ((11 : ℝ) + 1))) = 3 / 40 := by
      have hfalse : μ₁.real ({true}ᶜ : Set Bool) = 9 / 10 := by
        rw [show ({true}ᶜ : Set Bool) = {false} by ext b; cases b <;> simp,
          bernoulliMeasure_real_apply_of_notMem_of_mem ⟨1 / 10, by norm_num⟩
            (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
        norm_num
      have h11 : μ₂.real (Set.Ioc (0 : ℝ) (1 / ((11 : ℝ) + 1))) = 1 / 12 := by
        rw [show ((11 : ℝ) + 1) = ((11 : ℕ) : ℝ) + 1 by norm_num, hμ₂_Ioc 11]
        norm_num
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hfalse, h11]
      norm_num
    rw [h1, h2]; norm_num
  have hnot_ae : ¬ (∀ᵐ ω ∂P, ∃ n > 10, ∀ j > n,
      (∑ k ∈ Finset.Icc 1 j,
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
          P (A k) ω) ^ 2 /
        (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
            P (A i ∩ A k) ω) ≤
        P.real (⋃ i ∈ Finset.Icc 11 n, A i) + (2 : ℝ)⁻¹ ^ 2) := by
    intro hbad
    obtain ⟨ω, hω1, hω_ex, hω_ce, hω_int⟩ := exists_mem_of_measure_pos_of_ae hpos_true
      (hbad.and (hce_all.and hce_inter_all))
    change ω.1 = true at hω1
    obtain ⟨n, hn, hj⟩ := hω_ex
    have hj1 := hj (n + 1) (Nat.lt_succ_self n)
    have hnum : ∑ k ∈ Finset.Icc 1 (n + 1),
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
          P (A k) ω = ((n + 1 : ℕ) : ℝ) := by
      have hcongr : ∑ k ∈ Finset.Icc 1 (n + 1),
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
            P (A k) ω =
          ∑ _ ∈ Finset.Icc 1 (n + 1), (1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [hω_ce k, hω1, ↓reduceIte]
      rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have hden : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.Icc 1 (n + 1),
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
          P (A i ∩ A k) ω = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hcongr : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.Icc 1 (n + 1),
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
            P (A i ∩ A k) ω =
          ∑ _ ∈ Finset.Icc 1 (n + 1), ∑ _ ∈ Finset.Icc 1 (n + 1), (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          simp only [hω_int i k, hω1, ↓reduceIte]
      rw [hcongr]
      simp [Finset.sum_const, Nat.card_Icc, sq]; ring
    have hpos_j : ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    rw [hnum, hden, div_self hpos_j, hP_union n hn] at hj1
    norm_num at hj1
  refine ⟨hP, measurable_fst.comap_le, hAm, hdiv, hnsum, hpos_true, hP_union, hnot_ae, ?_⟩
  rintro ⟨n, hn, hj⟩
  apply hnot_ae
  have hj' : ∀ᵐ ω ∂P, ∀ j > n,
      (∑ k ∈ Finset.Icc 1 j,
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
          P (A k) ω) ^ 2 /
        (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance)
            P (A i ∩ A k) ω) ≤
        P.real (⋃ i ∈ Finset.Icc 11 n, A i) + (2 : ℝ)⁻¹ ^ 2 :=
    ae_all_iff.mpr fun j ↦ by
      by_cases hnj : n < j
      · exact (hj j hnj).mono fun ω hω _ ↦ hω
      · exact ae_of_all _ fun _ hlt ↦ absurd hlt hnj
  exact hj'.mono fun ω hω ↦ ⟨n, hn, hω⟩

/-- Formalization counterexample on `ℕ` with geometric probability measure `p = 1 / 2`, `⊤`,
and `A i = {k | k < i}`: even with conditional probability on the union, quantifying `∃ n > 1`
outside `∀ᵐ ω` fails at `m = 1, ℓ = 1` because for every `n > 1`, at `ω = n + 1` (of positive
measure) and `j = n + 2`, the union conditional probability plus `2⁻¹` equals `1 / 2` while the
correlation ratio equals `1`. -/
theorem counterexample_lemma_5_2_det :
    let P : Measure ℕ := geometricMeasure ⟨1 / 2, by norm_num⟩
    let A : ℕ → Set ℕ := fun i ↦ {k | k < i}
    IsProbabilityMeasure P ∧
      (⊤ : MeasurableSpace ℕ) ≤ Nat.instMeasurableSpace ∧
      (∀ i, MeasurableSet (A i)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N,
        condSetProb (⊤ : MeasurableSpace ℕ) P (A i) ω) atTop atTop) ∧
      (∀ᵐ ω ∂P, ¬ Summable (fun i ↦
        condSetProb (⊤ : MeasurableSpace ℕ) P (A (i + 1)) ω)) ∧
      (∀ n > 1, 0 < P {n + 1} ∧
        condSetProb (⊤ : MeasurableSpace ℕ) P (⋃ i ∈ Finset.Icc 2 n, A i) (n + 1) +
          (2 : ℝ)⁻¹ ^ 1 = 1 / 2 ∧
        (∑ k ∈ Finset.Icc 1 (n + 2), condSetProb (⊤ : MeasurableSpace ℕ) P (A k) (n + 1)) ^ 2 /
          (∑ i ∈ Finset.Icc 1 (n + 2), ∑ k ∈ Finset.Icc 1 (n + 2),
            condSetProb (⊤ : MeasurableSpace ℕ) P (A i ∩ A k) (n + 1)) = 1) ∧
      ¬ (∃ n > 1, ∀ j > n, ∀ᵐ ω ∂P,
        (∑ k ∈ Finset.Icc 1 j, condSetProb (⊤ : MeasurableSpace ℕ) P (A k) ω) ^ 2 /
          (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
            condSetProb (⊤ : MeasurableSpace ℕ) P (A i ∩ A k) ω) ≤
          condSetProb (⊤ : MeasurableSpace ℕ) P (⋃ i ∈ Finset.Icc 2 n, A i) ω +
            (2 : ℝ)⁻¹ ^ 1) := by
  intro P A
  have hce_A : ∀ i ω, condSetProb (⊤ : MeasurableSpace ℕ) P (A i) ω =
      if ω < i then 1 else 0 := fun i ω ↦ by
    rw [condSetProb_top_nat_eq P (A i), Set.indicator_apply]
    simp [A]
  have hdiv : ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N,
      condSetProb (⊤ : MeasurableSpace ℕ) P (A i) ω) atTop atTop := ae_of_all _ fun ω ↦ by
    have hlb : ∀ N : ℕ, (N : ℝ) - (ω + 1 : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 N, condSetProb (⊤ : MeasurableSpace ℕ) P (A i) ω := fun N ↦ by
      by_cases hN : ω + 1 ≤ N
      · have hsub : Finset.Icc (ω + 1) N ⊆ Finset.Icc 1 N := fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk ⊢; omega
        have hle : ∑ k ∈ Finset.Icc (ω + 1) N, condSetProb (⊤ : MeasurableSpace ℕ) P (A k) ω ≤
            ∑ i ∈ Finset.Icc 1 N, condSetProb (⊤ : MeasurableSpace ℕ) P (A i) ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
            rw [hce_A k ω]; split_ifs <;> norm_num
        have hcard : ∑ k ∈ Finset.Icc (ω + 1) N, condSetProb (⊤ : MeasurableSpace ℕ) P (A k) ω =
            ((N - ω : ℕ) : ℝ) := by
          have hcongr : ∑ k ∈ Finset.Icc (ω + 1) N,
              condSetProb (⊤ : MeasurableSpace ℕ) P (A k) ω =
              ∑ _ ∈ Finset.Icc (ω + 1) N, (1 : ℝ) :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hlt : ω < k := (Finset.mem_Icc.mp hk).1
              simp only [hce_A k ω, hlt, ↓reduceIte]
          rw [hcongr, Finset.sum_const, Nat.card_Icc, show N + 1 - (ω + 1) = N - ω by omega,
            nsmul_eq_mul, mul_one]
        have hcast : ((N : ℝ) - (ω + 1 : ℝ)) ≤ ((N - ω : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : ω ≤ N)]; linarith
        exact hcast.trans (hcard ▸ hle)
      · have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 N, condSetProb (⊤ : MeasurableSpace ℕ) P (A i) ω :=
          Finset.sum_nonneg fun k _ ↦ by rw [hce_A k ω]; split_ifs <;> norm_num
        have hneg : (N : ℝ) - (ω + 1 : ℝ) ≤ 0 := by
          have : (N : ℝ) ≤ ω := Nat.cast_le.mpr (by omega)
          linarith
        exact hneg.trans hnn
    exact tendsto_atTop_mono hlb
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hnsum : ∀ᵐ ω ∂P, ¬ Summable (fun i ↦
      condSetProb (⊤ : MeasurableSpace ℕ) P (A (i + 1)) ω) :=
    ae_of_all _ fun ω hsum ↦ by
      have hlim := hsum.tendsto_atTop_zero
      have hev : ∀ᶠ i in atTop, condSetProb (⊤ : MeasurableSpace ℕ) P (A (i + 1)) ω = 1 :=
        (eventually_ge_atTop ω).mono fun i hi ↦ by
          simp only [hce_A (i + 1) ω, show ω < i + 1 by omega, ↓reduceIte]
      have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr'
        (hev.mono fun _ h ↦ h.symm)) hlim
      norm_num at h10
  have hfail : ∀ n > 1, 0 < P {n + 1} ∧
      condSetProb (⊤ : MeasurableSpace ℕ) P (⋃ i ∈ Finset.Icc 2 n, A i) (n + 1) +
        (2 : ℝ)⁻¹ ^ 1 = 1 / 2 ∧
      (∑ k ∈ Finset.Icc 1 (n + 2), condSetProb (⊤ : MeasurableSpace ℕ) P (A k) (n + 1)) ^ 2 /
        (∑ i ∈ Finset.Icc 1 (n + 2), ∑ k ∈ Finset.Icc 1 (n + 2),
          condSetProb (⊤ : MeasurableSpace ℕ) P (A i ∩ A k) (n + 1)) = 1 := by
    intro n _
    have hnotmem : n + 1 ∉ ⋃ i ∈ Finset.Icc 2 n, A i := by
      simp only [Set.mem_iUnion, Finset.mem_Icc, A, Set.mem_ofPred_eq, not_exists, not_lt]
      intro i hi; omega
    have hce0 :
        condSetProb (⊤ : MeasurableSpace ℕ) P (⋃ i ∈ Finset.Icc 2 n, A i) (n + 1) = 0 := by
      rw [condSetProb_top_nat_eq P _, Set.indicator_of_notMem hnotmem]
    have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_in : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
    have hnum : ∑ k ∈ Finset.Icc 1 (n + 2),
        condSetProb (⊤ : MeasurableSpace ℕ) P (A k) (n + 1) = 1 := by
      rw [hsplit, Finset.sum_insert hnot_in]
      have hlast : condSetProb (⊤ : MeasurableSpace ℕ) P (A (n + 2)) (n + 1) = 1 := by
        simp only [hce_A (n + 2) (n + 1), Nat.lt_succ_self, ↓reduceIte]
      have h0 : ∑ k ∈ Finset.Icc 1 (n + 1),
          condSetProb (⊤ : MeasurableSpace ℕ) P (A k) (n + 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hnot : ¬ n + 1 < k := by have := (Finset.mem_Icc.mp hk).2; omega
          simp only [hce_A k (n + 1), hnot, ↓reduceIte]
      rw [hlast, h0, add_zero]
    have hden : ∑ i ∈ Finset.Icc 1 (n + 2), ∑ k ∈ Finset.Icc 1 (n + 2),
        condSetProb (⊤ : MeasurableSpace ℕ) P (A i ∩ A k) (n + 1) = 1 := by
      have hinter_eq : ∀ i k, condSetProb (⊤ : MeasurableSpace ℕ) P (A i ∩ A k) (n + 1) =
          if n + 1 < i ∧ n + 1 < k then 1 else 0 := fun i k ↦ by
        rw [condSetProb_top_nat_eq P _, Set.indicator_apply]
        simp [A]
      have hhead : ∑ k ∈ Finset.Icc 1 (n + 2),
          condSetProb (⊤ : MeasurableSpace ℕ) P (A (n + 2) ∩ A k) (n + 1) = 1 := by
        rw [hsplit, Finset.sum_insert hnot_in]
        have hdiag : condSetProb (⊤ : MeasurableSpace ℕ) P (A (n + 2) ∩ A (n + 2)) (n + 1) = 1 := by
          simp only [hinter_eq (n + 2) (n + 2), Nat.lt_succ_self, and_self, ↓reduceIte]
        have h0 : ∑ k ∈ Finset.Icc 1 (n + 1),
            condSetProb (⊤ : MeasurableSpace ℕ) P (A (n + 2) ∩ A k) (n + 1) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hnot : ¬ (n + 1 < n + 2 ∧ n + 1 < k) := by
              have := (Finset.mem_Icc.mp hk).2; omega
            simp only [hinter_eq (n + 2) k, hnot, ↓reduceIte]
        rw [hdiag, h0, add_zero]
      have htail : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.Icc 1 (n + 2),
          condSetProb (⊤ : MeasurableSpace ℕ) P (A i ∩ A k) (n + 1) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun k _ ↦ by
          have hnot : ¬ (n + 1 < i ∧ n + 1 < k) := by
            have := (Finset.mem_Icc.mp hi).2; omega
          simp only [hinter_eq i k, hnot, ↓reduceIte]
      nth_rw 1 [hsplit]
      rw [Finset.sum_insert hnot_in, hhead, htail, add_zero]
    refine ⟨geom_half_singleton_pos (n + 1), ?_, ?_⟩
    · rw [hce0]; norm_num
    · rw [hnum, hden]; norm_num
  refine ⟨inferInstance, le_rfl, fun _ ↦ MeasurableSpace.measurableSet_top, hdiv, hnsum, hfail, ?_⟩
  rintro ⟨n, hn, hj⟩
  obtain ⟨hpos, hlhs, hrhs⟩ := hfail n hn
  have hae := ae_eval_of_singleton_pos hpos (hj (n + 2) (by omega))
  rw [hlhs, hrhs] at hae
  norm_num at hae

/-- Formalization counterexample on `Bool` with fair Bernoulli measure and `⊥` showing that
an unbound upper index `j ≠ n` in the conditional Chung–Erdős inequality fails for `n = 1`,
`j = 2`, `A 1 = ∅`, and `A 2 = Set.univ`. -/
theorem counterexample_lemma_5_3 :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let A : ℕ → Set Bool := fun k ↦ if k = 2 then Set.univ else ∅
    IsProbabilityMeasure P ∧
      (⊥ : MeasurableSpace Bool) ≤ Bool.instMeasurableSpace ∧
      (∀ k, MeasurableSet (A k)) ∧
      (∀ ω, condSetProb ⊥ P (⋃ k ∈ Finset.Icc 1 1, A k) ω = 0) ∧
      (∀ ω, (∑ k ∈ Finset.Icc 1 2, condSetProb ⊥ P (A k) ω) ^ 2 /
        (∑ i ∈ Finset.Icc 1 2, ∑ k ∈ Finset.Icc 1 2, condSetProb ⊥ P (A i ∩ A k) ω) = 1) ∧
      ¬ (∀ᵐ ω ∂P,
        (∑ k ∈ Finset.Icc 1 2, condSetProb ⊥ P (A k) ω) ^ 2 /
          (∑ i ∈ Finset.Icc 1 2, ∑ k ∈ Finset.Icc 1 2, condSetProb ⊥ P (A i ∩ A k) ω) ≤
          condSetProb ⊥ P (⋃ k ∈ Finset.Icc 1 1, A k) ω) := by
  intro P A
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ by
    by_cases hk : k = 2 <;> simp [A, hk]
  have hU1 : (⋃ k ∈ Finset.Icc 1 1, A k) = ∅ := by ext ω; simp [A]
  have hce1 : condSetProb (⊥ : MeasurableSpace Bool) P (A 1) = 0 := by simp [A]
  have hce2 : condSetProb (⊥ : MeasurableSpace Bool) P (A 2) = 1 := by
    simp only [A, ↓reduceIte]; exact condSetProb_univ bot_le
  have hnum : ∀ ω, ∑ k ∈ Finset.Icc 1 2, condSetProb (⊥ : MeasurableSpace Bool) P (A k) ω = 1 :=
    fun ω ↦ by
      rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide), hce1, hce2]
      norm_num
  have hden : ∀ ω, ∑ i ∈ Finset.Icc 1 2, ∑ k ∈ Finset.Icc 1 2,
      condSetProb (⊥ : MeasurableSpace Bool) P (A i ∩ A k) ω = 1 := fun ω ↦ by
    have h1 : ∀ k, condSetProb (⊥ : MeasurableSpace Bool) P (A 1 ∩ A k) = 0 := fun k ↦ by simp [A]
    have h21 : condSetProb (⊥ : MeasurableSpace Bool) P (A 2 ∩ A 1) = 0 := by simp [A]
    have h22 : condSetProb (⊥ : MeasurableSpace Bool) P (A 2 ∩ A 2) = 1 := by
      simp only [A, ↓reduceIte, Set.inter_univ]; exact condSetProb_univ bot_le
    rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), h1 1, h1 2, h21, h22]
    norm_num
  have hlhs : ∀ ω, condSetProb (⊥ : MeasurableSpace Bool) P (⋃ k ∈ Finset.Icc 1 1, A k) ω = 0 :=
    fun ω ↦ by rw [hU1, condSetProb_empty, Pi.zero_apply]
  have hrhs : ∀ ω, (∑ k ∈ Finset.Icc 1 2, condSetProb (⊥ : MeasurableSpace Bool) P (A k) ω) ^ 2 /
      (∑ i ∈ Finset.Icc 1 2, ∑ k ∈ Finset.Icc 1 2,
        condSetProb (⊥ : MeasurableSpace Bool) P (A i ∩ A k) ω) = 1 := fun ω ↦ by
    rw [hnum ω, hden ω]; norm_num
  refine ⟨inferInstance, bot_le, hAm, hlhs, hrhs, ?_⟩
  intro hbad
  obtain ⟨ω, hω⟩ := hbad.exists
  rw [hlhs ω, hrhs ω] at hω
  norm_num at hω

/-- Formalization counterexample on `ℕ × Fin 10` with geometric(`1 / 2`) `×` uniform(`Fin 10`)
probability measure, `comap Prod.fst _`, `A k = {ω | ω.1 + 1 < k ∨ ω.2 = 0}`,
`φ N _ = 10 * N`, `m = 1`, `ℓ = 2`, and `g i = 10 * i + 1`: even with deterministic rate `φ` and
full prefix union `⋃ k ∈ Finset.Icc 1 n, A k`, quantifying `∃ n > 1` outside `∀ᵐ ω` fails,
since for every `n > 1`, taking `j = 10 * n ∈ Finset.Icc n (g n)` yields a strict violation on the
positive-measure event `{ω | ω.1 = n}`. -/
theorem counterexample_theorem_5_4 :
    let μ₁ : Measure ℕ := geometricMeasure ⟨1 / 2, by norm_num⟩
    let μ₂ : Measure (Fin 10) := Measure.uniformOfFinset Finset.univ
    let P : Measure (ℕ × Fin 10) := μ₁.prod μ₂
    let A : ℕ → Set (ℕ × Fin 10) := fun k ↦ {ω | ω.1 + 1 < k ∨ ω.2 = 0}
    let φ : ℕ → ℕ × Fin 10 → ℕ := fun N _ ↦ 10 * N
    let g : ℕ → ℕ := fun i ↦ 10 * i + 1
    IsProbabilityMeasure P ∧
      MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance ≤
        Prod.instMeasurableSpace ∧
      (∀ k, MeasurableSet (A k)) ∧
      (∀ N, Measurable[MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance] (φ N)) ∧
      (∀ N : ℕ, N ≥ 1 → ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (φ N ω),
        condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) ω) ∧
      (∀ i, i < g i) ∧
      (∀ n > 1, 0 < P {ω | ω.1 = n} ∧ 10 * n ∈ Finset.Icc n (g n)) ∧
      ¬ (∃ n > 1, ∀ j ∈ Finset.Icc n (g n), ∀ᵐ ω ∂P,
        (∑ k ∈ Finset.Icc 1 j,
          condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A k) ω) ^ 2 /
          (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
            condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i ∩ A k) ω) ≤
          condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P
            (⋃ k ∈ Finset.Icc 1 n, A k) ω + (2 : ℝ)⁻¹ ^ 2) := by
  intro μ₁ μ₂ P A φ g
  have hμ₂_prob : IsProbabilityMeasure μ₂ := isProbabilityMeasure_uniformOfFinset_univ
  have hP : IsProbabilityMeasure P := inferInstance
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurable_fst (MeasurableSpace.measurableSet_top :
      MeasurableSet {n : ℕ | n + 1 < k})).union
      (measurable_snd (measurableSet_singleton 0))
  have hA_eq : ∀ k, A k = (({n : ℕ | n + 1 < k} ×ˢ Set.univ) ∪
      (({n : ℕ | n + 1 < k}ᶜ) ×ˢ ({(0 : Fin 10)} : Set (Fin 10)))) := fun k ↦ by
    ext ω
    simp only [A, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    tauto
  have hA_inter : ∀ i k, A i ∩ A k = A (min i k) := fun i k ↦ by
    ext ω
    simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    omega
  have hU_eq : ∀ n ≥ 1, (⋃ k ∈ Finset.Icc 1 n, A k) = A n := fun n hn ↦ by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_Icc, A, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hk, hω⟩ ↦ ?_, fun hω ↦ ⟨n, ⟨hn, le_rfl⟩, hω⟩⟩
    rcases hω with hlt | h0
    · exact Or.inl (lt_of_lt_of_le hlt hk.2)
    · exact Or.inr h0
  have hμ₂_0 : μ₂.real ({(0 : Fin 10)} : Set (Fin 10)) = 1 / 10 := by
    rw [← Finset.coe_singleton (0 : Fin 10), uniformOfFinset_univ_real]
    norm_num
  have hce_A : ∀ k, condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
      P (A k) =ᵐ[P] fun ω ↦ if ω.1 + 1 < k then 1 else 1 / 10 := fun k ↦ by
    rw [hA_eq k]
    filter_upwards [condSetProb_comap_fst_union_prod μ₁ μ₂
      MeasurableSpace.measurableSet_top (measurableSet_singleton (0 : Fin 10))] with ω hω
    refine hω.trans ?_
    by_cases hk : ω.1 + 1 < k
    · simp [hk]
    · simp [hk, hμ₂_0]
  have hce_all : ∀ᵐ ω ∂P, ∀ k,
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A k) ω = if ω.1 + 1 < k then 1 else 1 / 10 :=
    ae_all_iff.mpr hce_A
  have hce_inter_all : ∀ᵐ ω ∂P, ∀ i k,
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A i ∩ A k) ω = if ω.1 + 1 < min i k then 1 else 1 / 10 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ by
      rw [hA_inter i k]; exact hce_A (min i k)
  have hrate : ∀ N : ℕ, N ≥ 1 → ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (φ N ω),
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A i) ω := fun N _ ↦ by
    filter_upwards [hce_all] with ω hω
    have hterm : ∀ i, (1 / 10 : ℝ) ≤
        condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
          P (A i) ω := fun i ↦ by
      rw [hω i]; split_ifs <;> norm_num
    calc (N : ℝ) = ∑ _ ∈ Finset.Icc 1 (10 * N), (1 / 10 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
          ring
      _ ≤ ∑ i ∈ Finset.Icc 1 (φ N ω),
            condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
              P (A i) ω :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  have hpos_slice : ∀ n > 1, 0 < P {ω | ω.1 = n} ∧ 10 * n ∈ Finset.Icc n (g n) := fun n hn ↦ by
    have hslice : ({ω : ℕ × Fin 10 | ω.1 = n} : Set (ℕ × Fin 10)) = ({n} : Set ℕ) ×ˢ Set.univ := by
      ext ω; simp
    have hpos : 0 < P {ω | ω.1 = n} := by
      rw [hslice, Measure.prod_prod, measure_univ, mul_one]
      exact geom_half_singleton_pos n
    refine ⟨hpos, Finset.mem_Icc.mpr ⟨by omega, by simp [g]⟩⟩
  refine ⟨hP, measurable_fst.comap_le, hAm, fun _ ↦ measurable_const, hrate,
    fun i ↦ by simp [g]; omega, hpos_slice, ?_⟩
  rintro ⟨n, hn, hj⟩
  obtain ⟨hpos, hmem⟩ := hpos_slice n hn
  obtain ⟨ω, hω1, hω_bd, hω_ce, hω_int⟩ := exists_mem_of_measure_pos_of_ae hpos
    ((hj (10 * n) hmem).and (hce_all.and hce_inter_all))
  change ω.1 = n at hω1
  have hlhs : condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
      P (⋃ k ∈ Finset.Icc 1 n, A k) ω = 1 / 10 := by
    rw [hU_eq n (by omega), hω_ce n, hω1]
    simp [show ¬ n + 1 < n by omega]
  have hS_lb : 9 * (n : ℝ) - 1 ≤ ∑ k ∈ Finset.Icc 1 (10 * n),
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A k) ω := by
    have hsub : Finset.Icc (n + 2) (10 * n) ⊆ Finset.Icc 1 (10 * n) := fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    have hle : ∑ k ∈ Finset.Icc (n + 2) (10 * n),
        condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
          P (A k) ω ≤
        ∑ k ∈ Finset.Icc 1 (10 * n),
          condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
            P (A k) ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
        rw [hω_ce k]; split_ifs <;> norm_num
    have hcongr : ∑ k ∈ Finset.Icc (n + 2) (10 * n),
        condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
          P (A k) ω =
        ∑ _ ∈ Finset.Icc (n + 2) (10 * n), (1 : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk2 := (Finset.mem_Icc.mp hk).1
        rw [hω_ce k]
        simp [show ω.1 + 1 < k by omega]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show 10 * n + 1 - (n + 2) = 9 * n - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ 9 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hle
    exact hle
  have hV_pos : 0 < ∑ i ∈ Finset.Icc 1 (10 * n), ∑ k ∈ Finset.Icc 1 (10 * n),
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A i ∩ A k) ω := by
    have hterm : condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A (10 * n) ∩ A (10 * n)) ω = 1 := by
      rw [hω_int (10 * n) (10 * n), hω1, min_self]
      simp [show n + 1 < 10 * n by omega]
    have hrow : condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A (10 * n) ∩ A (10 * n)) ω ≤
        ∑ k ∈ Finset.Icc 1 (10 * n),
          condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
            P (A (10 * n) ∩ A k) ω :=
      Finset.single_le_sum (f := fun k ↦
          condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
            P (A (10 * n) ∩ A k) ω)
        (fun k _ ↦ by rw [hω_int (10 * n) k]; split_ifs <;> norm_num)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hfull : ∑ k ∈ Finset.Icc 1 (10 * n),
        condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
          P (A (10 * n) ∩ A k) ω ≤
        ∑ i ∈ Finset.Icc 1 (10 * n), ∑ k ∈ Finset.Icc 1 (10 * n),
          condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
            P (A i ∩ A k) ω :=
      Finset.single_le_sum (f := fun i ↦ ∑ k ∈ Finset.Icc 1 (10 * n),
          condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
            P (A i ∩ A k) ω)
        (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ by rw [hω_int i k]; split_ifs <;> norm_num)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    linarith
  have hV_ub : (∑ i ∈ Finset.Icc 1 (10 * n), ∑ k ∈ Finset.Icc 1 (10 * n),
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A i ∩ A k) ω) ≤ (10 * (n : ℝ)) ^ 2 := by
    calc ∑ i ∈ Finset.Icc 1 (10 * n), ∑ k ∈ Finset.Icc 1 (10 * n),
          condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
            P (A i ∩ A k) ω
        ≤ ∑ _ ∈ Finset.Icc 1 (10 * n), ∑ _ ∈ Finset.Icc 1 (10 * n), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
            rw [hω_int i k]; split_ifs <;> norm_num
      _ = (10 * (n : ℝ)) ^ 2 := by
          simp [Finset.sum_const, Nat.card_Icc, sq]
  rw [hlhs] at hω_bd
  have h720 : (1 / 10 : ℝ) + (2 : ℝ)⁻¹ ^ 2 = 7 / 20 := by norm_num
  rw [h720] at hω_bd
  have hbd' : (∑ k ∈ Finset.Icc 1 (10 * n),
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A k) ω) ^ 2 ≤
      (7 / 20 : ℝ) * ∑ i ∈ Finset.Icc 1 (10 * n), ∑ k ∈ Finset.Icc 1 (10 * n),
        condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
          P (A i ∩ A k) ω :=
    (div_le_iff₀ hV_pos).mp hω_bd
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hS_lb2 : (17 / 2 : ℝ) * (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (10 * n),
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A k) ω := by linarith
  have hS_sq : ((17 / 2 : ℝ) * (n : ℝ)) ^ 2 ≤ (∑ k ∈ Finset.Icc 1 (10 * n),
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A k) ω) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hS_lb2 2
  have hV_mul : (7 / 20 : ℝ) * (∑ i ∈ Finset.Icc 1 (10 * n), ∑ k ∈ Finset.Icc 1 (10 * n),
      condSetProb (MeasurableSpace.comap (Prod.fst : ℕ × Fin 10 → ℕ) inferInstance)
        P (A i ∩ A k) ω) ≤ (7 / 20 : ℝ) * (10 * (n : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hV_ub (by norm_num)
  have hcontra : ((17 / 2 : ℝ) * (n : ℝ)) ^ 2 ≤ (7 / 20 : ℝ) * (10 * (n : ℝ)) ^ 2 :=
    hS_sq.trans (hbd'.trans hV_mul)
  have hn_sq_pos : 0 < (n : ℝ) ^ 2 := by positivity
  nlinarith

end Papers.arxiv_2211_15964

end
