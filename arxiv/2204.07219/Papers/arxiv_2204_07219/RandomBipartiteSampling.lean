module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Fedor Petrov, "A
   combinatorial proof of the Burdzy-Pitman conjecture", arXiv:2204.07219,
   https://arxiv.org/abs/2204.07219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07219.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.Probability.Concentration.Hoeffding

/-!
# Random Bipartite Graph Sampling and Degree Concentration

Probabilistic sampling construction from Stanisław Cichomski and Fedor Petrov, *"A combinatorial
proof of the Burdzy–Pitman conjecture"* (`BiPv2.tex`, Section 3),
built on `TauCeti.Probability.categoricalMeasure`, Mathlib's `bernoulliMeasure`, and
`ProbabilityTheory.hoeffding_sum_abs_sub_integral_ge_le` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_07219

open Convexity Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### Two-Sided Hoeffding Concentration for `[0, 1]`-Valued Independent Variables -/

private lemma rpow_three_quarters_sq_div_self {n : ℕ} (hn : 1 ≤ n) :
    -2 * ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (n : ℝ) = -2 * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
  have hdiv : (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) = Real.sqrt (n : ℝ) := by
    rw [div_eq_iff hn_pos.ne', Real.sqrt_eq_rpow, ← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
  rw [hsq, mul_div_assoc, hdiv]

private lemma ite_one_zero_mem_Icc (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by split_ifs <;> simp

private lemma exists_compl_of_measureReal_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} (hE : μ.real E < 1) : ∃ ω, ω ∉ E := by
  by_contra h; push Not at h; rw [Set.eq_univ_of_forall h,
    probReal_univ] at hE; exact lt_irrefl 1 hE

/-- Two-sided Hoeffding inequality for independent `[0, 1]`-valued variables on a finite index. -/
theorem measureReal_abs_sum_sub_integral_ge_le_two_mul_exp
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] {Z : ι → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (h_mem : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ i : ι, Z i ω) - ∑ i : ι, ∫ ω', Z i ω' ∂μ|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (Fintype.card ι : ℝ)) := by
  simpa only [Finset.sum_sub_distrib, Finset.card_univ, sub_zero, one_pow, mul_one] using
    ProbabilityTheory.hoeffding_sum_abs_sub_integral_ge_le (s := Finset.univ)
      h_indep (fun i _ ↦ h_meas i) (fun i _ ↦ h_mem i) zero_le_one hε

/-- Linear-deviation two-sided Hoeffding bound on `Fin n` (`1 ≤ n`, `0 ≤ r`). -/
theorem measureReal_abs_sum_sub_integral_ge_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (h_mem : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | (n : ℝ) * r ≤ |(∑ i : Fin n, Z i ω) - ∑ i : Fin n, ∫ ω', Z i ω' ∂μ|} ≤
      2 * Real.exp (-2 * (n : ℝ) * r ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (measureReal_abs_sum_sub_integral_ge_le_two_mul_exp h_indep h_meas h_mem
    (mul_nonneg (Nat.cast_nonneg n) hr)).trans_eq ?_
  congr 2; rw [Fintype.card_fin]; field_simp [hn_ne]

/-- Sublinear `n ^ (3 / 4)` two-sided Hoeffding bound on `Fin n` (`1 ≤ n`). -/
theorem measureReal_abs_sum_sub_integral_ge_rpow_three_quarters_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (h_mem : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |(∑ i : Fin n, Z i ω) - ∑ i : Fin n, ∫ ω', Z i ω' ∂μ|} ≤
      2 * Real.exp (-2 * Real.sqrt (n : ℝ)) :=
  (measureReal_abs_sum_sub_integral_ge_le_two_mul_exp h_indep h_meas h_mem
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq <| by
      rw [Fintype.card_fin, rpow_three_quarters_sq_div_self hn]

/-! ### I.I.D. Categorical Label Sampling and Multiplicity Concentration -/

/-- Multiplicity of label `s : Fin N` in `α : Fin n → Fin N`. -/
def labelCount {n N : ℕ} (α : Fin n → Fin N) (s : Fin N) : ℕ := #{i : Fin n | α i = s}

/-- Definitional unfolding of `labelCount`. -/
theorem labelCount_def {n N : ℕ} (α : Fin n → Fin N) (s : Fin N) :
    labelCount α s = #{i : Fin n | α i = s} := by rfl

/-- Every label multiplicity `labelCount α s` is at most `n`. -/
theorem labelCount_le {n N : ℕ} (α : Fin n → Fin N) (s : Fin N) : labelCount α s ≤ n :=
  (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

/-- The label multiplicities `labelCount α s` sum to `n`. -/
@[simp] theorem sum_labelCount_eq {n N : ℕ} (α : Fin n → Fin N) :
    ∑ s : Fin N, labelCount α s = n := by
  simp_rw [labelCount_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Real-cast representation of `labelCount α s` as a sum of coordinate indicators. -/
theorem cast_labelCount_eq_sum_ite {n N : ℕ} (α : Fin n → Fin N) (s : Fin N) :
    (labelCount α s : ℝ) = ∑ i : Fin n, if α i = s then (1 : ℝ) else 0 := by
  simp [labelCount_def, Finset.sum_boole]

private lemma sum_stdSimplex_weights_eq_one {N : ℕ} (p : StdSimplex NNReal (Fin N)) :
    ∑ s : Fin N, (p.weights s : ℝ) = 1 := by
  have h : ∑ s : Fin N, p.weights s = 1 := by simp
  exact_mod_cast h

private lemma pos_of_stdSimplex_fin {N : ℕ} (p : StdSimplex NNReal (Fin N)) : 0 < N := by
  by_contra h; have h0 : N = 0 := Nat.eq_zero_of_not_pos h
  subst h0; simpa using sum_stdSimplex_weights_eq_one p

private lemma stdSimplex_weight_mem_Icc {N : ℕ} (p : StdSimplex NNReal (Fin N)) (s : Fin N) :
    (p.weights s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨NNReal.coe_nonneg _, sum_stdSimplex_weights_eq_one p ▸
    Finset.single_le_sum (fun s' _ ↦ NNReal.coe_nonneg (p.weights s')) (Finset.mem_univ s)⟩

section LabelSampling

variable {N : ℕ} (p : StdSimplex NNReal (Fin N))

/-- Product measure on `Fin n → Fin N` of `n` i.i.d. draws from `categoricalMeasure p`. -/
noncomputable def sampledLabelMeasure (n : ℕ) : Measure (Fin n → Fin N) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p

/-- Definitional unfolding of `sampledLabelMeasure`. -/
theorem sampledLabelMeasure_def (n : ℕ) :
    sampledLabelMeasure p n =
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p := by rfl

/-- `sampledLabelMeasure p n` is a probability measure on `Fin n → Fin N`. -/
scoped instance instIsProbabilityMeasureSampledLabelMeasure (n : ℕ) :
    IsProbabilityMeasure (sampledLabelMeasure p n) := by
      rw [sampledLabelMeasure_def]; infer_instance

/-- Marginal probability that coordinate `i` equals `s` under `sampledLabelMeasure p n`. -/
@[simp] theorem sampledLabelMeasure_real_eval_eq {n : ℕ} (i : Fin n) (s : Fin N) :
    (sampledLabelMeasure p n).real {α | α i = s} = (p.weights s : ℝ) := by
  have hmp : MeasurePreserving (Function.eval i) (sampledLabelMeasure p n)
      (TauCeti.Probability.categoricalMeasure p) := by
    rw [sampledLabelMeasure_def]; exact measurePreserving_eval _ i
  change (sampledLabelMeasure p n).real (Function.eval i ⁻¹' {s}) = _
  rw [measureReal_def, hmp.measure_preimage (MeasurableSet.singleton s).nullMeasurableSet,
    ← measureReal_def, TauCeti.Probability.categoricalMeasure_real_singleton]

private lemma integral_coord_ite_sampledLabelMeasure {n : ℕ} (i : Fin n) (s : Fin N) :
    ∫ α, (if α i = s then (1 : ℝ) else 0) ∂(sampledLabelMeasure p n) = (p.weights s : ℝ) := by
  rw [show (fun α : Fin n → Fin N ↦ if α i = s then (1 : ℝ) else 0) =
      ({α : Fin n → Fin N | α i = s}).indicator (1 : (Fin n → Fin N) → ℝ) from
      funext fun α ↦ by by_cases h : α i = s <;> simp [h],
    integral_indicator_one MeasurableSet.of_discrete, sampledLabelMeasure_real_eval_eq]

/-- Expected multiplicity of label `s` under `sampledLabelMeasure p n` is `n * p.weights s`. -/
theorem integral_labelCount_sampledLabelMeasure (n : ℕ) (s : Fin N) :
    ∫ α, (labelCount α s : ℝ) ∂(sampledLabelMeasure p n) = (n : ℝ) * (p.weights s : ℝ) := by
  simp_rw [cast_labelCount_eq_sum_ite]
  rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_coord_ite_sampledLabelMeasure p _ s]; simp

private lemma iIndepFun_coord_ite_sampledLabelMeasure (n : ℕ) (s : Fin N) :
    iIndepFun (fun (i : Fin n) (α : Fin n → Fin N) ↦ if α i = s then (1 : ℝ) else 0)
      (sampledLabelMeasure p n) := by
  rw [sampledLabelMeasure_def]
  exact iIndepFun_pi (X := fun (_ : Fin n) (x : Fin N) ↦ if x = s then (1 : ℝ) else 0)
    (fun _ ↦ Measurable.aemeasurable .of_discrete)

private lemma labelCount_dev_set_eq (n : ℕ) (s : Fin N) (ε : ℝ) :
    {α : Fin n → Fin N | ε ≤ |(labelCount α s : ℝ) - (n : ℝ) * (p.weights s : ℝ)|} =
      {α | ε ≤ |(∑ i : Fin n, if α i = s then (1 : ℝ) else 0) -
        ∑ i : Fin n, ∫ α', (if α' i = s then (1 : ℝ) else 0) ∂(sampledLabelMeasure p n)|} :=
  Set.ext fun _ ↦ by
    simp only [Set.mem_ofPred_eq, ← cast_labelCount_eq_sum_ite,
      integral_coord_ite_sampledLabelMeasure p _ s, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

/-- Linear-deviation Hoeffding bound for `labelCount α s` under `sampledLabelMeasure p n`. -/
theorem measureReal_abs_labelCount_sub_ge_mul_le {n : ℕ} (hn : 1 ≤ n) (s : Fin N) {r : ℝ}
    (hr : 0 ≤ r) :
    (sampledLabelMeasure p n).real
        {α | (n : ℝ) * r ≤ |(labelCount α s : ℝ) - (n : ℝ) * (p.weights s : ℝ)|} ≤
      2 * Real.exp (-2 * (n : ℝ) * r ^ 2) :=
  labelCount_dev_set_eq p n s ((n : ℝ) * r) ▸ measureReal_abs_sum_sub_integral_ge_mul_le hn
    (iIndepFun_coord_ite_sampledLabelMeasure p n s) (fun _ ↦ Measurable.aemeasurable .of_discrete)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ite_one_zero_mem_Icc _) hr

/-- Sublinear `n ^ (3 / 4)` Hoeffding bound for `labelCount α s` under `sampledLabelMeasure p n`. -/
theorem measureReal_abs_labelCount_sub_ge_rpow_three_quarters_le {n : ℕ} (hn : 1 ≤ n) (s : Fin N) :
    (sampledLabelMeasure p n).real
        {α | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |(labelCount α s : ℝ) - (n : ℝ) * (p.weights s : ℝ)|} ≤
      2 * Real.exp (-2 * Real.sqrt (n : ℝ)) :=
  labelCount_dev_set_eq p n s ((n : ℝ) ^ (3 / 4 : ℝ)) ▸
    measureReal_abs_sum_sub_integral_ge_rpow_three_quarters_le hn
      (iIndepFun_coord_ite_sampledLabelMeasure p n s) (fun _ ↦ Measurable.aemeasurable .of_discrete)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ite_one_zero_mem_Icc _)

/-- Eventually in `n`, there exists `α : Fin n → Fin N` with all multiplicities within
`n ^ (3 / 4)` of `n * p.weights s`. -/
theorem eventually_exists_labelCount_sub_le :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ α : Fin n → Fin N,
      ∀ s : Fin N, |(labelCount α s : ℝ) - (n : ℝ) * (p.weights s : ℝ)| ≤
        (n : ℝ) ^ (3 / 4 : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨N ^ 2, fun n hn_ge ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow 2 N (pos_of_stdSimplex_fin p)) hn_ge
  let bad : Fin N → Set (Fin n → Fin N) :=
    fun s ↦ {α | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |(labelCount α s : ℝ) - (n : ℝ) * (p.weights s : ℝ)|}
  have hsqrt : (N : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (Real.sqrt_sq (Nat.cast_nonneg N)).symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn_ge))
  have hprod_lt : 2 * (N : ℝ) * Real.exp (-2 * Real.sqrt (n : ℝ)) < 1 :=
    (mul_lt_mul_of_pos_right ((show 2 * (N : ℝ) < 2 * Real.sqrt (n : ℝ) + 1 by linarith).trans_le
      (Real.add_one_le_exp _)) (Real.exp_pos _)).trans_eq (by rw [← Real.exp_add]; simp)
  obtain ⟨α, hα⟩ := exists_compl_of_measureReal_lt_one (μ := sampledLabelMeasure p n) <|
    (measureReal_iUnion_fintype_le bad).trans_lt (((Finset.sum_le_sum fun s _ ↦
      measureReal_abs_labelCount_sub_ge_rpow_three_quarters_le p hn1 s).trans_eq
      (by simp; ring)).trans_lt hprod_lt)
  exact ⟨α, fun s ↦ le_of_not_ge fun hs ↦ hα (Set.mem_iUnion.mpr ⟨s, hs⟩)⟩

end LabelSampling

/-! ### Bipartite Graph Associated to a Sampled Boolean Adjacency Matrix -/

section SampledGraph

variable {n : ℕ} (z : Fin n × Fin n → Bool)

/-- Canonical bipartite graph on `Fin n ⊕ Fin n` determined by `z : Fin n × Fin n → Bool`. -/
@[expose] def sampledBipartiteGraph : SimpleGraph (Fin n ⊕ Fin n) where
  Adj | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => z (i, j) = true | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Definitional unfolding of `sampledBipartiteGraph`. -/
theorem sampledBipartiteGraph_def :
    sampledBipartiteGraph z =
      { Adj := fun
          | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => z (i, j) = true
          | _, _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
        loopless := ⟨fun x ↦ by cases x <;> simp⟩ } := rfl

/-- Characterization of adjacency in `sampledBipartiteGraph z`. -/
theorem sampledBipartiteGraph_adj (x y : Fin n ⊕ Fin n) :
    (sampledBipartiteGraph z).Adj x y ↔
      (∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ z (i, j) = true) ∨
        (∃ j i, x = Sum.inr j ∧ y = Sum.inl i ∧ z (i, j) = true) := by
  cases x <;> cases y <;> simp [sampledBipartiteGraph]

/-- Left vertices are non-adjacent in `sampledBipartiteGraph z`. -/
@[simp] theorem sampledBipartiteGraph_adj_inl_inl (i i' : Fin n) :
    ¬ (sampledBipartiteGraph z).Adj (Sum.inl i) (Sum.inl i') := id

/-- Right vertices are non-adjacent in `sampledBipartiteGraph z`. -/
@[simp] theorem sampledBipartiteGraph_adj_inr_inr (j j' : Fin n) :
    ¬ (sampledBipartiteGraph z).Adj (Sum.inr j) (Sum.inr j') := id

/-- Adjacency of `Sum.inl i` and `Sum.inr j` in `sampledBipartiteGraph z`. -/
@[simp, grind =] theorem sampledBipartiteGraph_adj_inl_inr (i j : Fin n) :
    (sampledBipartiteGraph z).Adj (Sum.inl i) (Sum.inr j) ↔ z (i, j) = true := Iff.rfl

/-- Adjacency of `Sum.inr j` and `Sum.inl i` in `sampledBipartiteGraph z`. -/
@[simp, grind =] theorem sampledBipartiteGraph_adj_inr_inl (j i : Fin n) :
    (sampledBipartiteGraph z).Adj (Sum.inr j) (Sum.inl i) ↔ z (i, j) = true := Iff.rfl

/-- Decidability of adjacency in `sampledBipartiteGraph z`. -/
scoped instance instDecidableRelSampledBipartiteGraphAdj :
    DecidableRel (sampledBipartiteGraph z).Adj
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (z (i, j) = true))
  | Sum.inr j, Sum.inl i => inferInstanceAs (Decidable (z (i, j) = true))
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => isFalse id

/-- `sampledBipartiteGraph z` is bipartite with respect to `Sum.inl` and `Sum.inr`. -/
theorem isBipartiteWith_sampledBipartiteGraph :
    (sampledBipartiteGraph z).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr <| by rintro _ ⟨i, rfl⟩ ⟨j, ⟨⟩⟩
  mem_of_adj
    | Sum.inl i, Sum.inr j, _ => Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    | Sum.inr j, Sum.inl i, _ => Or.inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
    | Sum.inl _, Sum.inl _, h | Sum.inr _, Sum.inr _, h => False.elim h

/-- Degree of a left vertex `Sum.inl i` in `sampledBipartiteGraph z`. -/
@[simp] theorem degree_sampledBipartiteGraph_inl (i : Fin n) :
    (sampledBipartiteGraph z).degree (Sum.inl i) = #{j : Fin n | z (i, j) = true} := by
  rw [← (sampledBipartiteGraph z).card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  exact (Finset.card_bij (fun (j : Fin n) _ ↦ Sum.inr j)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Sum.inr.inj h) fun
      | Sum.inl _, hv => False.elim (Finset.mem_filter.mp hv).2
      | Sum.inr j, hv => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hv).2⟩, rfl⟩).symm

/-- Degree of a right vertex `Sum.inr j` in `sampledBipartiteGraph z`. -/
@[simp] theorem degree_sampledBipartiteGraph_inr (j : Fin n) :
    (sampledBipartiteGraph z).degree (Sum.inr j) = #{i : Fin n | z (i, j) = true} := by
  rw [← (sampledBipartiteGraph z).card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  exact (Finset.card_bij (fun (i : Fin n) _ ↦ Sum.inl i)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) fun
      | Sum.inl i, hv => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hv).2⟩, rfl⟩
      | Sum.inr _, hv => False.elim (Finset.mem_filter.mp hv).2).symm

/-- Every left vertex `Sum.inl i` in `sampledBipartiteGraph z` has degree at most `n`. -/
theorem degree_sampledBipartiteGraph_inl_le (i : Fin n) :
    (sampledBipartiteGraph z).degree (Sum.inl i) ≤ n :=
  (degree_sampledBipartiteGraph_inl z i).symm ▸
    (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

/-- Every right vertex `Sum.inr j` in `sampledBipartiteGraph z` has degree at most `n`. -/
theorem degree_sampledBipartiteGraph_inr_le (j : Fin n) :
    (sampledBipartiteGraph z).degree (Sum.inr j) ≤ n :=
  (degree_sampledBipartiteGraph_inr z j).symm ▸
    (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

end SampledGraph

/-! ### Conditional Inhomogeneous Random Bipartite Graph Measure and Degree Concentration -/

private lemma abs_sum_labelCount_mul_sub_le {K n : ℕ} {γ : Fin n → Fin K} {q w : Fin K → ℝ}
    (hw : ∀ t, w t ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ t : Fin K, |(labelCount γ t : ℝ) - (n : ℝ) * q t| ≤ (n : ℝ) ^ (3 / 4 : ℝ)) :
    |(∑ t : Fin K, (labelCount γ t : ℝ) * w t) - (n : ℝ) * ∑ t : Fin K, q t * w t| ≤
      (K : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
  rw [show (∑ t : Fin K, (labelCount γ t : ℝ) * w t) - (n : ℝ) * ∑ t : Fin K, q t * w t =
      ∑ t : Fin K, ((labelCount γ t : ℝ) - (n : ℝ) * q t) * w t by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin K ↦ (n : ℝ) ^ (3 / 4 : ℝ)) fun t _ ↦ ?_).trans_eq (by simp))
  rw [abs_mul, abs_of_nonneg (hw t).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hw t).2).trans (hγ t)

section BipartiteMeasure

variable {N M n : ℕ} (ρ : Fin N → Fin M → ℝ) (hρ : ∀ s t, ρ s t ∈ Set.Icc (0 : ℝ) 1)
  (α : Fin n → Fin N) (β : Fin n → Fin M)

/-- Conditional product Bernoulli measure on `Fin n × Fin n → Bool` with probabilities
`ρ (α i) (β j)`. -/
noncomputable def sampledBipartiteMeasure : Measure (Fin n × Fin n → Bool) :=
  Measure.pi fun ij : Fin n × Fin n ↦
    bernoulliMeasure true false ⟨ρ (α ij.1) (β ij.2), hρ (α ij.1) (β ij.2)⟩

/-- Definitional unfolding of `sampledBipartiteMeasure`. -/
theorem sampledBipartiteMeasure_def :
    sampledBipartiteMeasure ρ hρ α β =
      Measure.pi fun ij : Fin n × Fin n ↦
        bernoulliMeasure true false ⟨ρ (α ij.1) (β ij.2), hρ (α ij.1) (β ij.2)⟩ := by rfl

/-- `sampledBipartiteMeasure ρ hρ α β` is a probability measure. -/
scoped instance instIsProbabilityMeasureSampledBipartiteMeasure :
    IsProbabilityMeasure (sampledBipartiteMeasure ρ hρ α β) := by
  rw [sampledBipartiteMeasure_def]; infer_instance

private lemma sampledBipartiteMeasure_real_eval_singleton (i j : Fin n) (b : Bool) :
    (sampledBipartiteMeasure ρ hρ α β).real {z | z (i, j) = b} =
      (bernoulliMeasure true false ⟨ρ (α i) (β j), hρ (α i) (β j)⟩).real {b} := by
  have hmp : MeasurePreserving (Function.eval (i, j)) (sampledBipartiteMeasure ρ hρ α β)
      (bernoulliMeasure true false ⟨ρ (α i) (β j), hρ (α i) (β j)⟩) := by
    rw [sampledBipartiteMeasure_def]; exact measurePreserving_eval _ (i, j)
  change (sampledBipartiteMeasure ρ hρ α β).real (Function.eval (i, j) ⁻¹' {b}) = _
  rw [measureReal_def, hmp.measure_preimage (MeasurableSet.singleton b).nullMeasurableSet,
    ← measureReal_def]

/-- Conditional probability that edge `(i, j)` is present under `sampledBipartiteMeasure`. -/
@[simp] theorem sampledBipartiteMeasure_real_edge (i j : Fin n) :
    (sampledBipartiteMeasure ρ hρ α β).real {z | z (i, j) = true} = ρ (α i) (β j) := by
  rw [sampledBipartiteMeasure_real_eval_singleton, bernoulliMeasure_real_apply_of_mem_of_notMem _
    (MeasurableSet.singleton true) (by simp) (by simp)]

/-- Conditional probability that edge `(i, j)` is absent under `sampledBipartiteMeasure`. -/
@[simp] theorem sampledBipartiteMeasure_real_not_edge (i j : Fin n) :
    (sampledBipartiteMeasure ρ hρ α β).real {z | z (i, j) = false} = 1 - ρ (α i) (β j) := by
  rw [sampledBipartiteMeasure_real_eval_singleton, bernoulliMeasure_real_apply_of_notMem_of_mem _
    (MeasurableSet.singleton false) (by simp) (by simp)]

private lemma integral_edge_ite_sampledBipartiteMeasure (i j : Fin n) :
    ∫ z, (if z (i, j) = true then (1 : ℝ) else 0) ∂(sampledBipartiteMeasure ρ hρ α β) =
      ρ (α i) (β j) := by
  rw [show (fun z : Fin n × Fin n → Bool ↦ if z (i, j) = true then (1 : ℝ) else 0) =
      ({z : Fin n × Fin n → Bool | z (i, j) = true}).indicator
        (1 : (Fin n × Fin n → Bool) → ℝ) from
      funext fun z ↦ by by_cases h : z (i, j) = true <;> simp [h],
    integral_indicator_one MeasurableSet.of_discrete, sampledBipartiteMeasure_real_edge]

private lemma integral_edge_slice_eq_sum {K : ℕ} (g : Fin n → Fin n × Fin n) (γ : Fin n → Fin K)
    (w : Fin K → ℝ) (F : (Fin n × Fin n → Bool) → ℝ)
    (hF : ∀ z, F z = ∑ k : Fin n, if z (g k) = true then (1 : ℝ) else 0)
    (hw : ∀ k, ρ (α (g k).1) (β (g k).2) = w (γ k)) :
    ∫ z, F z ∂(sampledBipartiteMeasure ρ hρ α β) = ∑ t : Fin K, (labelCount γ t : ℝ) * w t := by
  simp_rw [hF]; rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_edge_ite_sampledBipartiteMeasure, hw, cast_labelCount_eq_sum_ite,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Exact conditional expectation of the degree of `Sum.inl i`. -/
theorem integral_degree_sampledBipartiteGraph_inl (i : Fin n) :
    ∫ z, ((sampledBipartiteGraph z).degree (Sum.inl i) : ℝ) ∂(sampledBipartiteMeasure ρ hρ α β) =
      ∑ t : Fin M, (labelCount β t : ℝ) * ρ (α i) t :=
  integral_edge_slice_eq_sum ρ hρ α β (fun j ↦ (i, j)) β (ρ (α i)) _
    (fun _ ↦ by simp [Finset.sum_boole]) (fun _ ↦ rfl)

/-- Conditional expected left-vertex degree bound (`\label{Exi}`). -/
theorem abs_integral_degree_sampledBipartiteGraph_inl_sub_le {x : Fin N → ℝ} {q : Fin M → ℝ}
    (hx : ∀ s, x s = ∑ t : Fin M, q t * ρ s t)
    (hβ : ∀ t : Fin M, |(labelCount β t : ℝ) - (n : ℝ) * q t| ≤ (n : ℝ) ^ (3 / 4 : ℝ))
    (i : Fin n) :
    |(∫ z, ((sampledBipartiteGraph z).degree (Sum.inl i) : ℝ)
        ∂(sampledBipartiteMeasure ρ hρ α β)) - (n : ℝ) * x (α i)| ≤
      (M : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
  rw [integral_degree_sampledBipartiteGraph_inl, hx (α i)]
  exact abs_sum_labelCount_mul_sub_le (fun t ↦ hρ (α i) t) hβ

/-- Exact conditional expectation of the degree of `Sum.inr j`. -/
theorem integral_degree_sampledBipartiteGraph_inr (j : Fin n) :
    ∫ z, ((sampledBipartiteGraph z).degree (Sum.inr j) : ℝ) ∂(sampledBipartiteMeasure ρ hρ α β) =
      ∑ s : Fin N, (labelCount α s : ℝ) * ρ s (β j) :=
  integral_edge_slice_eq_sum ρ hρ α β (fun i ↦ (i, j)) α (fun s ↦ ρ s (β j)) _
    (fun _ ↦ by simp [Finset.sum_boole]) (fun _ ↦ rfl)

/-- Conditional expected right-vertex degree bound (`\label{Eyj}`). -/
theorem abs_integral_degree_sampledBipartiteGraph_inr_sub_le {y : Fin M → ℝ} {p : Fin N → ℝ}
    (hy : ∀ t, y t = ∑ s : Fin N, p s * ρ s t)
    (hα : ∀ s : Fin N, |(labelCount α s : ℝ) - (n : ℝ) * p s| ≤ (n : ℝ) ^ (3 / 4 : ℝ))
    (j : Fin n) :
    |(∫ z, ((sampledBipartiteGraph z).degree (Sum.inr j) : ℝ)
        ∂(sampledBipartiteMeasure ρ hρ α β)) - (n : ℝ) * y (β j)| ≤
      (N : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
  rw [integral_degree_sampledBipartiteGraph_inr, hy (β j)]
  exact abs_sum_labelCount_mul_sub_le (fun s ↦ hρ s (β j)) hα

private lemma measureReal_abs_edge_slice_sum_ge_le (hn : 1 ≤ n)
    (g : Fin n → Fin n × Fin n) (hg : Function.Injective g) (F : (Fin n × Fin n → Bool) → ℝ)
    (hF : ∀ z, F z = ∑ k : Fin n, if z (g k) = true then (1 : ℝ) else 0) :
    (sampledBipartiteMeasure ρ hρ α β).real
        {z | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |F z - ∫ z', F z' ∂(sampledBipartiteMeasure ρ hρ α β)|} ≤
      2 * Real.exp (-2 * Real.sqrt (n : ℝ)) := by
  let μ := sampledBipartiteMeasure ρ hρ α β
  have hind : iIndepFun (fun (ij : Fin n × Fin n) (z : Fin n × Fin n → Bool) ↦
      if z ij = true then (1 : ℝ) else 0) μ := by
    rw [show μ = _ from sampledBipartiteMeasure_def ρ hρ α β]
    exact iIndepFun_pi (X := fun (_ : Fin n × Fin n) (b : Bool) ↦ if b = true then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.aemeasurable .of_discrete)
  have hint : ∫ z', F z' ∂μ = ∑ k : Fin n, ∫ z', (if z' (g k) = true then (1 : ℝ) else 0) ∂μ := by
    simp_rw [hF]; exact integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)
  rw [show {z | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |F z - ∫ z', F z' ∂μ|} = {z | (n : ℝ) ^ (3 / 4 : ℝ) ≤
      |(∑ k : Fin n, if z (g k) = true then (1 : ℝ) else 0) -
        ∑ k : Fin n, ∫ z', (if z' (g k) = true then (1 : ℝ) else 0) ∂μ|} from
      Set.ext fun z ↦ by simp only [Set.mem_ofPred_eq, hF z, hint]]
  exact measureReal_abs_sum_sub_integral_ge_rpow_three_quarters_le hn (hind.precomp hg)
    (fun _ ↦ Measurable.aemeasurable .of_discrete)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ite_one_zero_mem_Icc _)

/-- Conditional Hoeffding concentration bound for left-vertex degree (`\label{H1}`). -/
theorem measureReal_abs_degree_sampledBipartiteGraph_inl_sub_ge_le (hn : 1 ≤ n) (i : Fin n) :
    (sampledBipartiteMeasure ρ hρ α β).real
        {z | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |((sampledBipartiteGraph z).degree (Sum.inl i) : ℝ) -
          ∫ z', ((sampledBipartiteGraph z').degree (Sum.inl i) : ℝ)
            ∂(sampledBipartiteMeasure ρ hρ α β)|} ≤
      2 * Real.exp (-2 * Real.sqrt (n : ℝ)) :=
  measureReal_abs_edge_slice_sum_ge_le ρ hρ α β hn (fun j ↦ (i, j))
    (fun _ _ h ↦ (Prod.mk.inj h).2) _ (fun _ ↦ by simp [Finset.sum_boole])

/-- Conditional Hoeffding concentration bound for right-vertex degree (`\label{H2}`). -/
theorem measureReal_abs_degree_sampledBipartiteGraph_inr_sub_ge_le (hn : 1 ≤ n) (j : Fin n) :
    (sampledBipartiteMeasure ρ hρ α β).real
        {z | (n : ℝ) ^ (3 / 4 : ℝ) ≤ |((sampledBipartiteGraph z).degree (Sum.inr j) : ℝ) -
          ∫ z', ((sampledBipartiteGraph z').degree (Sum.inr j) : ℝ)
            ∂(sampledBipartiteMeasure ρ hρ α β)|} ≤
      2 * Real.exp (-2 * Real.sqrt (n : ℝ)) :=
  measureReal_abs_edge_slice_sum_ge_le ρ hρ α β hn (fun i ↦ (i, j))
    (fun _ _ h ↦ (Prod.mk.inj h).1) _ (fun _ ↦ by simp [Finset.sum_boole])

end BipartiteMeasure

/-! ### Existence of a Uniformly Concentrated Bipartite Graph Sequence -/

private lemma four_mul_nat_exp_neg_two_sqrt_lt_one {n : ℕ} (hn : 196 ≤ n) :
    4 * (n : ℝ) * Real.exp (-2 * Real.sqrt (n : ℝ)) < 1 := by
  have hsqrt_ge : (14 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn))
  let u : ℝ := (2 / 3 : ℝ) * Real.sqrt (n : ℝ)
  have hcube : u ^ 3 < Real.exp (2 * Real.sqrt (n : ℝ)) :=
    (pow_lt_pow_left₀ ((lt_add_one u).trans_le (Real.add_one_le_exp u)) (by positivity)
      (by decide)).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; ring)
  have hu_cube : u ^ 3 = (8 / 27 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    dsimp [u]; linear_combination (8 / 27 : ℝ) * Real.sqrt (n : ℝ) * hsq
  exact (mul_lt_mul_of_pos_right (lt_of_le_of_lt (by rw [hu_cube]; nlinarith) hcube)
    (Real.exp_pos _)).trans_eq (by rw [← Real.exp_add]; simp)

private lemma exists_sampledBipartiteGraph_of_ge_196 {N M n : ℕ} (hn : 196 ≤ n)
    {x : Fin N → ℝ} {y : Fin M → ℝ} {p : Fin N → ℝ} {q : Fin M → ℝ}
    (ρ : Fin N → Fin M → ℝ) (hρ : ∀ s t, ρ s t ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ s, x s = ∑ t : Fin M, q t * ρ s t) (hy : ∀ t, y t = ∑ s : Fin N, p s * ρ s t)
    (α : Fin n → Fin N) (β : Fin n → Fin M)
    (hα : ∀ s : Fin N, |(labelCount α s : ℝ) - (n : ℝ) * p s| ≤ (n : ℝ) ^ (3 / 4 : ℝ))
    (hβ : ∀ t : Fin M, |(labelCount β t : ℝ) - (n : ℝ) * q t| ≤ (n : ℝ) ^ (3 / 4 : ℝ)) :
    ∃ z : Fin n × Fin n → Bool,
      (∀ i, |((sampledBipartiteGraph z).degree (Sum.inl i) : ℝ) - (n : ℝ) * x (α i)| ≤
        ((M : ℝ) + 1) * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
      (∀ j, |((sampledBipartiteGraph z).degree (Sum.inr j) : ℝ) - (n : ℝ) * y (β j)| ≤
        ((N : ℝ) + 1) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  let μ := sampledBipartiteMeasure ρ hρ α β
  have hL : μ.real (⋃ i : Fin n, {z | (n : ℝ) ^ (3 / 4 : ℝ) ≤
      |((sampledBipartiteGraph z).degree (Sum.inl i) : ℝ) -
        ∫ z', ((sampledBipartiteGraph z').degree (Sum.inl i) : ℝ) ∂μ|}) ≤
      2 * (n : ℝ) * Real.exp (-2 * Real.sqrt (n : ℝ)) :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ ↦
      measureReal_abs_degree_sampledBipartiteGraph_inl_sub_ge_le ρ hρ α β (by omega) i).trans_eq
      (by simp; ring))
  have hR : μ.real (⋃ j : Fin n, {z | (n : ℝ) ^ (3 / 4 : ℝ) ≤
      |((sampledBipartiteGraph z).degree (Sum.inr j) : ℝ) -
        ∫ z', ((sampledBipartiteGraph z').degree (Sum.inr j) : ℝ) ∂μ|}) ≤
      2 * (n : ℝ) * Real.exp (-2 * Real.sqrt (n : ℝ)) :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ ↦
      measureReal_abs_degree_sampledBipartiteGraph_inr_sub_ge_le ρ hρ α β (by omega) j).trans_eq
      (by simp; ring))
  obtain ⟨z, hz⟩ := exists_compl_of_measureReal_lt_one <| (measureReal_union_le _ _).trans_lt
    (((add_le_add hL hR).trans_eq (by ring)).trans_lt (four_mul_nat_exp_neg_two_sqrt_lt_one hn))
  exact ⟨z, fun i ↦ (abs_sub_le _ _ _).trans ((add_le_add
      (le_of_not_ge fun h ↦ hz (Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)))
      (abs_integral_degree_sampledBipartiteGraph_inl_sub_le ρ hρ α β hx hβ i)).trans_eq (by ring)),
    fun j ↦ (abs_sub_le _ _ _).trans ((add_le_add
      (le_of_not_ge fun h ↦ hz (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))
      (abs_integral_degree_sampledBipartiteGraph_inr_sub_le ρ hρ α β hy hα j)).trans_eq (by ring))⟩

private lemma abs_nat_sub_mul_le_of_mem_Icc {m n : ℕ} {w : ℝ} (hm : m ≤ n)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : |(m : ℝ) - (n : ℝ) * w| ≤ (n : ℝ) := by
  have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hm
  exact abs_sub_le_iff.mpr ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hw.1],
    by linarith [Nat.cast_nonneg (α := ℝ) m, mul_le_of_le_one_right (Nat.cast_nonneg n) hw.2]⟩

private lemma weighted_stdSimplex_mem_Icc {K : ℕ} (w : StdSimplex NNReal (Fin K)) {g : Fin K → ℝ}
    (hg : ∀ k, g k ∈ Set.Icc (0 : ℝ) 1) :
    (∑ k : Fin K, (w.weights k : ℝ) * g k) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hg k).1,
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hg k).2 (NNReal.coe_nonneg _)).trans_eq
      (by simp [sum_stdSimplex_weights_eq_one w])⟩

private lemma exists_sampled_bipartiteGraph_seq_of_pos {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (p : StdSimplex NNReal (Fin N)) (q : StdSimplex NNReal (Fin M))
    {x : Fin N → ℝ} {y : Fin M → ℝ} {ρ : Fin N → Fin M → ℝ}
    (hρ : ∀ s t, ρ s t ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ s, x s = ∑ t : Fin M, (q.weights t : ℝ) * ρ s t)
    (hy : ∀ t, y t = ∑ s : Fin N, (p.weights s : ℝ) * ρ s t) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (α : ∀ n, Fin n → Fin N) (β : ∀ n, Fin n → Fin M)
      (z : ∀ n, Fin n × Fin n → Bool), ∀ n, 1 ≤ n →
        (∀ s, |(labelCount (α n) s : ℝ) - (n : ℝ) * (p.weights s : ℝ)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ t, |(labelCount (β n) t : ℝ) - (n : ℝ) * (q.weights t : ℝ)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ i, |((sampledBipartiteGraph (z n)).degree (Sum.inl i) : ℝ) - (n : ℝ) * x (α n i)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ j, |((sampledBipartiteGraph (z n)).degree (Sum.inr j) : ℝ) - (n : ℝ) * y (β n j)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  classical
  obtain ⟨nA, hnA⟩ := Filter.eventually_atTop.mp (eventually_exists_labelCount_sub_le p)
  obtain ⟨nB, hnB⟩ := Filter.eventually_atTop.mp (eventually_exists_labelCount_sub_le q)
  let n₀ : ℕ := max 196 (max nA nB)
  let hA (n : ℕ) (hn : n₀ ≤ n) :=
    hnA n (le_trans (le_trans (le_max_left nA nB) (le_max_right 196 _)) hn)
  let hB (n : ℕ) (hn : n₀ ≤ n) :=
    hnB n (le_trans (le_trans (le_max_right nA nB) (le_max_right 196 _)) hn)
  let hG (n : ℕ) (hn : n₀ ≤ n) := exists_sampledBipartiteGraph_of_ge_196
    (le_trans (le_max_left 196 _) hn) ρ hρ hx hy (hA n hn).choose (hB n hn).choose
    (hA n hn).choose_spec (hB n hn).choose_spec
  let C : ℝ := max (n₀ : ℝ) ((N : ℝ) + (M : ℝ) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let α : ∀ n, Fin n → Fin N := fun n ↦ if hn : n₀ ≤ n then (hA n hn).choose else fun _ ↦ ⟨0, hN⟩
  let β : ∀ n, Fin n → Fin M := fun n ↦ if hn : n₀ ≤ n then (hB n hn).choose else fun _ ↦ ⟨0, hM⟩
  let z : ∀ n, Fin n × Fin n → Bool := fun n ↦
    if hn : n₀ ≤ n then (hG n hn).choose else fun _ ↦ false
  refine ⟨C, hC_pos, α, β, z, fun n hn1 ↦ ?_⟩
  have hr : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  by_cases hn : n₀ ≤ n
  · rw [show α n = (hA n hn).choose from dite_eq_left_of_eq_true (eq_true hn),
      show β n = (hB n hn).choose from dite_eq_left_of_eq_true (eq_true hn),
      show z n = (hG n hn).choose from dite_eq_left_of_eq_true (eq_true hn)]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h1r : (n : ℝ) ^ (3 / 4 : ℝ) ≤ C * (n : ℝ) ^ (3 / 4 : ℝ) :=
      le_mul_of_one_le_left hr (le_trans (by linarith) (le_max_right _ _))
    exact ⟨fun s ↦ ((hA n hn).choose_spec s).trans h1r,
      fun t ↦ ((hB n hn).choose_spec t).trans h1r,
      fun i ↦ ((hG n hn).choose_spec.1 i).trans
        (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hr),
      fun j ↦ ((hG n hn).choose_spec.2 j).trans
        (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hr)⟩
  · have hn_le : (n : ℝ) ≤ n₀ := by exact_mod_cast le_of_not_ge hn
    have hCr : (n : ℝ) ≤ C * (n : ℝ) ^ (3 / 4 : ℝ) :=
      (show (n : ℝ) ≤ (n₀ : ℝ) * 1 by linarith).trans (mul_le_mul (le_max_left _ _)
        (Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)) zero_le_one hC_pos.le)
    exact ⟨fun s ↦ (abs_nat_sub_mul_le_of_mem_Icc (labelCount_le (α n) s)
        (stdSimplex_weight_mem_Icc p s)).trans hCr,
      fun t ↦ (abs_nat_sub_mul_le_of_mem_Icc (labelCount_le (β n) t)
        (stdSimplex_weight_mem_Icc q t)).trans hCr,
      fun i ↦ (abs_nat_sub_mul_le_of_mem_Icc (degree_sampledBipartiteGraph_inl_le (z n) i)
        (hx (α n i) ▸ weighted_stdSimplex_mem_Icc q fun t ↦ hρ (α n i) t)).trans hCr,
      fun j ↦ (abs_nat_sub_mul_le_of_mem_Icc (degree_sampledBipartiteGraph_inr_le (z n) j)
        (hy (β n j) ▸ weighted_stdSimplex_mem_Icc p fun s ↦ hρ s (β n j))).trans hCr⟩

/-- Uniform `C * n ^ (3 / 4)`-concentrated bipartite graph sequence on `StdSimplex NNReal`. -/
theorem exists_sampled_bipartiteGraph_seq_simplex {N M : ℕ}
    (p : StdSimplex NNReal (Fin N)) (q : StdSimplex NNReal (Fin M))
    {x : Fin N → ℝ} {y : Fin M → ℝ} {ρ : Fin N → Fin M → ℝ}
    (hρ : ∀ s t, ρ s t ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ s, x s = ∑ t : Fin M, (q.weights t : ℝ) * ρ s t)
    (hy : ∀ t, y t = ∑ s : Fin N, (p.weights s : ℝ) * ρ s t) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (α : ∀ n, Fin n → Fin N) (β : ∀ n, Fin n → Fin M)
      (z : ∀ n, Fin n × Fin n → Bool), ∀ n, 1 ≤ n →
        (∀ s, |(labelCount (α n) s : ℝ) - (n : ℝ) * (p.weights s : ℝ)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ t, |(labelCount (β n) t : ℝ) - (n : ℝ) * (q.weights t : ℝ)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ i, |((sampledBipartiteGraph (z n)).degree (Sum.inl i) : ℝ) - (n : ℝ) * x (α n i)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ j, |((sampledBipartiteGraph (z n)).degree (Sum.inr j) : ℝ) - (n : ℝ) * y (β n j)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) :=
  exists_sampled_bipartiteGraph_seq_of_pos (pos_of_stdSimplex_fin p) (pos_of_stdSimplex_fin q)
    p q hρ hx hy

/-- Uniform `C * n ^ (3 / 4)`-concentrated bipartite graph sequence for real probability weights
`p : Fin N → ℝ` and `q : Fin M → ℝ`, proved via `simplexOfReal`. -/
theorem exists_sampled_bipartiteGraph_seq {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {x : Fin N → ℝ} {y : Fin M → ℝ} {p : Fin N → ℝ} {q : Fin M → ℝ} {ρ : Fin N → Fin M → ℝ}
    (hp_nonneg : ∀ s, 0 ≤ p s) (hp_sum : ∑ s : Fin N, p s = 1)
    (hq_nonneg : ∀ t, 0 ≤ q t) (hq_sum : ∑ t : Fin M, q t = 1)
    (hρ : ∀ s t, ρ s t ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ s, x s = ∑ t : Fin M, q t * ρ s t) (hy : ∀ t, y t = ∑ s : Fin N, p s * ρ s t) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (α : ∀ n, Fin n → Fin N) (β : ∀ n, Fin n → Fin M)
      (z : ∀ n, Fin n × Fin n → Bool), ∀ n, 1 ≤ n →
        (∀ s, |(labelCount (α n) s : ℝ) - (n : ℝ) * p s| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ t, |(labelCount (β n) t : ℝ) - (n : ℝ) * q t| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ i, |((sampledBipartiteGraph (z n)).degree (Sum.inl i) : ℝ) - (n : ℝ) * x (α n i)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
        (∀ j, |((sampledBipartiteGraph (z n)).degree (Sum.inr j) : ℝ) - (n : ℝ) * y (β n j)| ≤
          C * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  let pS : StdSimplex NNReal (Fin N) := simplexOfReal p hp_nonneg hp_sum
  let qS : StdSimplex NNReal (Fin M) := simplexOfReal q hq_nonneg hq_sum
  simpa [pS, qS, simplexOfReal_apply] using exists_sampled_bipartiteGraph_seq_of_pos hN hM pS qS hρ
    (by simpa [qS, simplexOfReal_apply] using hx) (by simpa [pS, simplexOfReal_apply] using hy)

end Papers.arxiv_2204_07219
