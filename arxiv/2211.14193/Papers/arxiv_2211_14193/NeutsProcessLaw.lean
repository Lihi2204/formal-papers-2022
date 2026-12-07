module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v2, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.NeutsCompoundLaw

/-!
# Section 5: Sample-Path Markov Laws, Green's Identity, and Recurrence/Transience Equivalence

This module proves the sample-path Markov law for Neuts' generalized catastrophe chain `(Y_n)`
(`hasLaw_neutsProcessY`, `main.tex:146-149`, `594-600`), the embedded Markov law for
`X'_n = Y_{T_n - 1}` (`hasLaw_neutsEmbeddedX_of_init_zero`, `main.tex:602-609`), constructs the
concrete product probability space realizing the coupling (`exists_neutsProcess_probSpace`),
establishes Green's function identity
`(1 - p) * ∑_{m=0}^∞ P_0(Y_m = 0) = ∑_{k=0}^∞ P_0(X'_{k+1} = 0)`
(`tsum_pow_neutsKernel_zero_eq`), and deduces recurrence and transience equivalence at state `0`
(`isRecurrent_neutsKernel_iff_catastropheKernel`,
`isTransient_neutsKernel_iff_catastropheKernel`, `main.tex:614-615`) of Fontes, Machado, and
Schinazi (`arXiv:2211.14193v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology unitInterval MeasureTheory

/-! ### Sample-path Markov laws for `(Y_n)` and `(X'_n)` -/

/-- Measurability of `neutsProcessY G Z ξ n` when `G_i(ω) ≥ 1` for all `i ≥ 1`. -/
theorem measurable_neutsProcessY {Ω : Type*} [MeasurableSpace Ω] {G Z : ℕ → Ω → ℕ}
    {ξ : ℕ → ℕ → Ω → ℕ} (hG_meas : ∀ i, Measurable (G i)) (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω)
    (hZ_meas : ∀ i, Measurable (Z i)) (hW_meas : ∀ t j, Measurable (ξ t j)) (n : ℕ) :
    Measurable (neutsProcessY G Z ξ n) := by
  induction n with
  | zero =>
    rw [show neutsProcessY G Z ξ 0 = Z 0 from funext (neutsProcessY_zero G Z ξ)]
    exact hZ_meas 0
  | succ n ih =>
    have hren : MeasurableSet {ω | IsNeutsRenewalTime G (n + 1) ω} := by
      rw [show {ω | IsNeutsRenewalTime G (n + 1) ω} = ⋃ k ∈ Finset.Icc 1 (n + 1),
          neutsRenewalTime G k ⁻¹' {n + 1} by
        ext ω
        rw [Set.mem_ofPred_eq, isNeutsRenewalTime_iff_bounded (hG_pos · · ω) (n + 1)]
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_Icc,
          exists_prop]]
      exact MeasurableSet.biUnion (Finset.Icc 1 (n + 1)).countable_toSet fun k _ ↦
        measurable_neutsRenewalTime hG_meas k (measurableSet_singleton _)
    rw [show neutsProcessY G Z ξ (n + 1) = fun ω ↦ if IsNeutsRenewalTime G (n + 1) ω then
        ∑ j ∈ Finset.range (neutsProcessY G Z ξ n ω), ξ (n + 1) j ω
      else neutsProcessY G Z ξ n ω + Z (n + 1) ω from funext (neutsProcessY_succ G Z ξ n)]
    exact Measurable.ite hren (measurable_select_nat ih (fun y ω ↦ ∑ j ∈ Finset.range y,
      ξ (n + 1) j ω) fun _ ↦ Finset.measurable_sum _ fun j _ ↦ hW_meas (n + 1) j)
      (ih.add (hZ_meas (n + 1)))

/-- Measurability of the embedded chain `neutsEmbeddedX G Z ξ n`. -/
theorem measurable_neutsEmbeddedX {Ω : Type*} [MeasurableSpace Ω] {G Z : ℕ → Ω → ℕ}
    {ξ : ℕ → ℕ → Ω → ℕ} (hG_meas : ∀ i, Measurable (G i)) (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω)
    (hZ_meas : ∀ i, Measurable (Z i)) (hW_meas : ∀ t j, Measurable (ξ t j)) (n : ℕ) :
    Measurable (neutsEmbeddedX G Z ξ n) := by
  rw [show neutsEmbeddedX G Z ξ n = fun ω ↦ neutsProcessY G Z ξ (neutsRenewalTime G n ω - 1) ω
    from funext (neutsEmbeddedX_def G Z ξ n)]
  exact measurable_select_nat ((measurable_neutsRenewalTime hG_meas n).sub_const 1)
    (fun m ω ↦ neutsProcessY G Z ξ m ω) (measurable_neutsProcessY hG_meas hG_pos hZ_meas hW_meas)

private lemma measurable_binomial_left (y : ℕ) :
    Measurable (fun b : unitInterval ↦ binomial y b) := by fun_prop

private lemma neutsKernel_prod_singleton (pCat : unitInterval) (νβ : Measure unitInterval)
    [IsProbabilityMeasure νβ] (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (y z : ℕ) :
    neutsKernel pCat (νβ.prod μZ) y {z} =
      ENNReal.ofReal (pCat : ℝ) * (νβ.bind (fun b ↦ binomial y b)) {z} +
        ENNReal.ofReal (1 - (pCat : ℝ)) * (if y ≤ z then μZ {z - y} else 0) := by
  have hbin_m : Measurable (fun b : unitInterval ↦ binomial y b) :=
    measurable_binomial_left y
  have hf_m : Measurable (fun q : unitInterval × ℕ ↦
      ENNReal.ofReal (pCat : ℝ) * binomial y q.1 {z} +
        if y + q.2 = z then ENNReal.ofReal (1 - (pCat : ℝ)) else 0) := by
    rw [show (fun q : unitInterval × ℕ ↦
        ENNReal.ofReal (pCat : ℝ) * binomial y q.1 {z} +
          if y + q.2 = z then ENNReal.ofReal (1 - (pCat : ℝ)) else 0) =
        fun q ↦ neutsStepMeasure pCat y q {z} from
      funext fun q ↦ (neutsStepMeasure_singleton pCat y q z).symm]
    exact (Measure.measurable_coe (measurableSet_singleton z)).comp
      (measurable_neutsStepMeasure pCat y)
  rw [neutsKernel_singleton, lintegral_prod _ hf_m.aemeasurable]
  have h1 : (∫⁻ b : unitInterval, ∫⁻ w : ℕ, (ENNReal.ofReal (pCat : ℝ) * binomial y b {z} +
        if y + w = z then ENNReal.ofReal (1 - (pCat : ℝ)) else 0) ∂μZ ∂νβ) =
      ∫⁻ b : unitInterval, (ENNReal.ofReal (pCat : ℝ) * binomial y b {z} +
        ENNReal.ofReal (1 - (pCat : ℝ)) * (if y ≤ z then μZ {z - y} else 0)) ∂νβ := by
    refine lintegral_congr fun b ↦ ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; congr 1
    by_cases hyz : y ≤ z
    · simp only [hyz, ↓reduceIte]
      rw [lintegral_countable', tsum_eq_single (z - y) fun w hw ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hw, zero_mul]]
      rw [ite_eq_left (by omega), mul_comm]
    · simp only [hyz, ↓reduceIte, mul_zero]
      simp_rw [show ∀ w : ℕ, (if y + w = z then ENNReal.ofReal (1 - (pCat : ℝ)) else 0) = 0 from
        fun w ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), lintegral_zero]
  have hbin_z : Measurable (fun b : unitInterval ↦ binomial y b {z}) :=
    (Measure.measurable_coe (measurableSet_singleton z)).comp hbin_m
  rw [h1, lintegral_add_right _ measurable_const, lintegral_const_mul _ hbin_z,
    lintegral_const, measure_univ, mul_one,
    Measure.bind_apply (measurableSet_singleton z) hbin_m.aemeasurable]

private lemma neutsProcessY_prefix_iff {Ω : Type*} {G Z : ℕ → Ω → ℕ} {ξ : ℕ → ℕ → Ω → ℕ}
    {n : ℕ} (w : Fin (n + 1) → ℕ) (r : Fin n → Bool) {ω : Ω} (hr : ω ∈ renEvent G n r) :
    (∀ i : Fin (n + 1), neutsProcessY G Z ξ i.1 ω = w i) ↔
      Z 0 ω = w 0 ∧
        (∀ i : Fin n, r i = false → w i.castSucc + Z (i.1 + 1) ω = w i.succ) ∧
        (∀ i : Fin n, r i = true → ∑ j ∈ Finset.range (w i.castSucc), ξ (i.1 + 1) j ω =
          w i.succ) := by
  refine ⟨fun h ↦ ⟨by have h0 := h 0; rwa [Fin.val_zero, neutsProcessY_zero] at h0,
      fun i hrf ↦ ?_, fun i hrt ↦ ?_⟩, fun ⟨h0, hz, hw⟩ ↦ ?_⟩
  · have h1 := h i.succ; have hi0 := h i.castSucc; rw [Fin.val_castSucc] at hi0
    rw [Fin.val_succ, neutsProcessY_succ, hi0] at h1
    have hnr : ¬ IsNeutsRenewalTime G (i.1 + 1) ω := of_decide_eq_false ((hr i).trans hrf)
    simp only [hnr, ↓reduceIte] at h1; exact h1
  · have h1 := h i.succ; have hi0 := h i.castSucc; rw [Fin.val_castSucc] at hi0
    rw [Fin.val_succ, neutsProcessY_succ, hi0] at h1
    have hr1 : IsNeutsRenewalTime G (i.1 + 1) ω := of_decide_eq_true ((hr i).trans hrt)
    simp only [hr1, ↓reduceIte] at h1; exact h1
  · have hk : ∀ k (hk : k ≤ n), neutsProcessY G Z ξ k ω = w ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k; induction k with
      | zero => intro _; rw [neutsProcessY_zero, h0]; rfl
      | succ k ihk =>
        intro hk1; rw [neutsProcessY_succ, ihk (Nat.le_of_lt hk1)]
        by_cases hrb : r ⟨k, hk1⟩ = true
        · have hren : IsNeutsRenewalTime G (k + 1) ω :=
            of_decide_eq_true ((hr ⟨k, hk1⟩).trans hrb)
          simp only [hren, ↓reduceIte]
          exact hw ⟨k, hk1⟩ hrb
        · have hrf := Bool.eq_false_of_not_eq_true hrb
          have hnr : ¬ IsNeutsRenewalTime G (k + 1) ω :=
            of_decide_eq_false ((hr ⟨k, hk1⟩).trans hrf)
          simp only [hnr, ↓reduceIte]
          exact hz ⟨k, hk1⟩ hrf
    intro i; simpa using hk i.1 (Nat.lt_succ_iff.mp i.2)

private lemma neutsProcessY_Z_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℕ} (μZ : Measure ℕ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P) (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P)
    {n : ℕ} (w : Fin (n + 1) → ℕ) (r : Fin n → Bool) :
    P ((fun ω k ↦ Z (k + 1) ω) ⁻¹' {u | ∀ i : Fin n, r i = false → w i.castSucc + u i.1 =
        w i.succ}) = ∏ i : Fin n, if r i = false then
        (if w i.castSucc ≤ w i.succ then μZ {w i.succ - w i.castSucc} else 0) else 1 := by
  have := hZ_indep.isProbabilityMeasure
  let SZ (i : Fin n) : Set ℕ :=
    if r i = false then {z | w i.castSucc + z = w i.succ} else Set.univ
  rw [show (fun ω k ↦ Z (k + 1) ω) ⁻¹' {u | ∀ i : Fin n, r i = false → w i.castSucc + u i.1 =
      w i.succ} = ⋂ i : Fin n, Z (i.1 + 1) ⁻¹' SZ i by ext ω; simp [SZ],
    measure_iIndep_all_fin hZ_indep fun _ ↦ MeasurableSet.of_discrete]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases hri : r i
  · simp only [SZ, hri, ↓reduceIte, ← Measure.map_apply (hZ_meas (i.1 + 1))
      MeasurableSet.of_discrete, (hZ_law (i.1 + 1) (Nat.succ_pos i.1)).map_eq]
    by_cases hle : w i.castSucc ≤ w i.succ
    · simp only [hle, ↓reduceIte]; congr 1; ext z
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
    · simp only [hle, ↓reduceIte]
      rw [show {z : ℕ | w i.castSucc + z = w i.succ} = ∅ by ext; simp; omega, measure_empty]
  · simp [SZ, hri]

private lemma neutsProcessY_W_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → Ω → unitInterval} {ξ : ℕ → ℕ → Ω → ℕ} (νβ : Measure unitInterval)
    (hW_meas : ∀ t j, Measurable (ξ t j))
    (hW_indep : iIndepFun (fun t ω ↦ (β t ω, fun j ↦ ξ t j ω)) P)
    (hW_law : ∀ t, HasLaw (fun ω ↦ (β t ω, fun j ↦ ξ t j ω)) (berSeqLaw νβ) P)
    {n : ℕ} (w : Fin (n + 1) → ℕ) (r : Fin n → Bool) :
    P ((fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) ⁻¹' {v | ∀ i : Fin n, r i = true →
        ∑ j ∈ Finset.range (w i.castSucc), (v (i.1 + 1)).2 j = w i.succ}) =
      ∏ i : Fin n, if r i = true then
        (νβ.bind (fun q ↦ binomial (w i.castSucc) q)) {w i.succ} else 1 := by
  have := hW_indep.isProbabilityMeasure
  let Wseq := fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)
  let SW (i : Fin n) : Set (unitInterval × (ℕ → ℕ)) :=
    if r i = true then {u | ∑ j ∈ Finset.range (w i.castSucc), u.2 j = w i.succ} else Set.univ
  have hSWm (i : Fin n) : MeasurableSet (SW i) := by
    dsimp only [SW]; split_ifs
    · exact (Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd) (measurableSet_singleton _)
    · exact MeasurableSet.univ
  have hindW : iIndepFun (fun (k : ℕ) ω ↦ Wseq ω (k + 1)) P :=
    hW_indep.precomp Nat.succ_injective
  rw [show Wseq ⁻¹' {v | ∀ i : Fin n, r i = true →
      ∑ j ∈ Finset.range (w i.castSucc), (v (i.1 + 1)).2 j = w i.succ} =
      ⋂ i : Fin n, (fun (k : ℕ) ω ↦ Wseq ω (k + 1)) i.1 ⁻¹' SW i by ext ω; simp [SW, Wseq],
    measure_iIndep_all_fin hindW hSWm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases hri : r i
  · simp [SW, hri]
  · simp only [SW, hri, ↓reduceIte]
    have hpre_eq : (fun (k : ℕ) ω ↦ Wseq ω (k + 1)) i.1 ⁻¹'
        {u : unitInterval × (ℕ → ℕ) | ∑ j ∈ Finset.range (w i.castSucc), u.2 j = w i.succ} =
        (fun ω ↦ ∑ j ∈ Finset.range (w i.castSucc), ξ (i.1 + 1) j ω) ⁻¹' {w i.succ} := rfl
    have hsum_m : Measurable (fun ω ↦ ∑ j ∈ Finset.range (w i.castSucc), ξ (i.1 + 1) j ω) :=
      Finset.measurable_sum _ fun j _ ↦ hW_meas (i.1 + 1) j
    rw [hpre_eq, ← Measure.map_apply hsum_m (measurableSet_singleton _)]
    exact congrArg (· {w i.succ})
      (hasLaw_berSeq_sum (hW_law (i.1 + 1)) (w i.castSucc)).map_eq

/-- Sample-path Markov law for Neuts' generalized catastrophe chain `(Y_n)` (`main.tex:146-149`,
`main.tex:594-600`). -/
theorem hasLaw_neutsProcessY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G Z : ℕ → Ω → ℕ} {β : ℕ → Ω → unitInterval} {ξ : ℕ → ℕ → Ω → ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ]
    (hG_meas : ∀ i, Measurable (G i)) (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω)
    (hG_indep : iIndepFun (fun i ω ↦ G (i + 1) ω) P)
    (hG_law : ∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1)
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P)
    (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P) (hβ_meas : ∀ t, Measurable (β t))
    (hW_meas : ∀ t j, Measurable (ξ t j))
    (hW_indep : iIndepFun (fun t ω ↦ (β t ω, fun j ↦ ξ t j ω)) P)
    (hW_law : ∀ t, HasLaw (fun ω ↦ (β t ω, fun j ↦ ξ t j ω)) (berSeqLaw νβ) P)
    (hGZ_indep : IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P)
    (hZ0_indep : IndepFun (Z 0) (fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) P)
    (hW_indep_all : IndepFun (fun ω ↦ (Z 0 ω, fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω))
      (fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) P) :
    HasLaw (fun ω n ↦ neutsProcessY G Z ξ n ω) (markovChainLaw (P.map (Z 0))
      (neutsKernel ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩ (νβ.prod μZ))) P := by
  have := hG_indep.isProbabilityMeasure
  have hY_meas : ∀ n, AEMeasurable (neutsProcessY G Z ξ n) P :=
    fun n ↦ (measurable_neutsProcessY hG_meas hG_pos hZ_meas hW_meas n).aemeasurable
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (P.map (Z 0)) _ hY_meas]
  intro n w; rw [prefixLaw_singleton_eq_measure (fun i ↦ hY_meas i)]
  let Zseq := fun ω k ↦ Z (k + 1) ω; let Wseq := fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)
  let BZ (r : Fin n → Bool) : Set (ℕ → ℕ) :=
    {u | ∀ i : Fin n, r i = false → w i.castSucc + u i.1 = w i.succ}
  let BW (r : Fin n → Bool) : Set (ℕ → unitInterval × (ℕ → ℕ)) :=
    {v | ∀ i : Fin n, r i = true → ∑ j ∈ Finset.range (w i.castSucc), (v (i.1 + 1)).2 j = w i.succ}
  let cell (r : Fin n → Bool) : Set Ω :=
    (Z 0 ⁻¹' {w 0}) ∩ renEvent G n r ∩ (Zseq ⁻¹' BZ r) ∩ (Wseq ⁻¹' BW r)
  have hBZ_m (r : Fin n → Bool) : MeasurableSet (BZ r) := measurableSet_forall_fin fun i ↦ by
    cases r i <;> simp only [Bool.true_eq_false, false_implies, Set.ofPred_true, true_implies]
    · exact (measurable_const.add (measurable_pi_apply i.1)) (measurableSet_singleton _)
    · exact MeasurableSet.univ
  have hBW_m (r : Fin n → Bool) : MeasurableSet (BW r) := measurableSet_forall_fin fun i ↦ by
    cases r i <;> simp only [Bool.false_eq_true, false_implies, Set.ofPred_true, true_implies]
    · exact MeasurableSet.univ
    · exact (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp
        (measurable_snd.comp (measurable_pi_apply (i.1 + 1)))) (measurableSet_singleton _)
  have hunion : {ω | ∀ i : Fin (n + 1), neutsProcessY G Z ξ i.1 ω = w i} = ⋃ r, cell r := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cell, Set.mem_inter_iff]
    exact ⟨fun h ↦ by
        have hiff := (neutsProcessY_prefix_iff w _ (fun _ ↦ rfl)).mp h
        exact ⟨_, ⟨⟨⟨hiff.1, fun _ ↦ rfl⟩, hiff.2.1⟩, hiff.2.2⟩⟩,
      fun ⟨r, ⟨⟨⟨h0, hr⟩, hz⟩, hw⟩⟩ ↦ (neutsProcessY_prefix_iff w r hr).mpr ⟨h0, hz, hw⟩⟩
  have hcell_m (r : Fin n → Bool) : MeasurableSet (cell r) := by
    dsimp only [cell]; rw [renEvent_eq_preimage hG_pos]
    exact (((hZ_meas 0 (measurableSet_singleton _)).inter ((measurableSet_renPre r).preimage
      (measurable_natSeq hG_meas))).inter ((hBZ_m r).preimage (measurable_natSeq hZ_meas))).inter
      ((hBW_m r).preimage (measurable_berSeq hβ_meas hW_meas))
  let f (i : Fin n) (b : Bool) : ℝ≥0∞ :=
    if b then ENNReal.ofReal (1 - p) * (νβ.bind (fun q ↦ binomial (w i.castSucc) q)) {w i.succ}
    else ENNReal.ofReal p *
      (if w i.castSucc ≤ w i.succ then μZ {w i.succ - w i.castSucc} else 0)
  have hcell_eq (r : Fin n → Bool) : P (cell r) = (P.map (Z 0)) {w 0} * ∏ i : Fin n, f i (r i) := by
    dsimp only [cell, f]
    rw [renEvent_eq_preimage hG_pos, measure_inter_four hGZ_indep hZ0_indep hW_indep_all
        (measurableSet_singleton _) (measurableSet_renPre r) (hBZ_m r) (hBW_m r),
      ← renEvent_eq_preimage hG_pos,
      measure_renewalPattern hp0 hp1 n hG_meas hG_pos hG_indep hG_law r,
      neutsProcessY_Z_prod μZ hZ_meas hZ_indep hZ_law w r,
      neutsProcessY_W_prod νβ hW_meas hW_indep hW_law w r,
      ← Measure.map_apply (hZ_meas 0) (measurableSet_singleton _), mul_assoc, mul_assoc]
    congr 1; rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      cases r i <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_one]
  have hdisj : Pairwise (Function.onFun Disjoint cell) :=
    pairwise_disjoint_fiber (C := cell) (fun ω (j : Fin n) ↦
      decide (IsNeutsRenewalTime G (j.1 + 1) ω)) fun _ _ h ↦ funext h.1.1.2
  rw [hunion, measure_iUnion hdisj hcell_m, tsum_fintype]
  simp_rw [hcell_eq]; rw [← Finset.mul_sum, ← Fintype.prod_sum f]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [Fintype.sum_bool, neutsKernel_prod_singleton]
  simp [f]

private lemma conv_nat_singleton (μ₁ μ₂ : Measure ℕ) [SFinite μ₂] (y : ℕ) :
    (μ₁ ∗ μ₂) {y} = ∑' c : ℕ, μ₁ {c} * (if c ≤ y then μ₂ {y - c} else 0) := by
  rw [conv_apply_tsum]; refine tsum_congr fun c ↦ ?_; rw [mul_comm]; congr 1
  by_cases hcy : c ≤ y
  · simp only [hcy, ↓reduceIte]
    rw [tsum_eq_single (y - c) fun d hd ↦ by
      rw [Set.indicator_of_notMem (by intro h; simp only [Set.mem_singleton_iff] at h; omega),
        zero_mul]]
    rw [Set.indicator_of_mem (by simp only [Set.mem_singleton_iff]; omega), Pi.one_apply, one_mul]
  · simp only [hcy, ↓reduceIte]
    rw [show (fun d ↦ ({y} : Set ℕ).indicator 1 (c + d) * μ₂ {d}) = fun _ ↦ 0 from funext fun d ↦
      by rw [Set.indicator_of_notMem (fun h ↦ by simp only [Set.mem_singleton_iff] at h; omega),
        zero_mul], tsum_zero]

private lemma catastropheKernel_prod_singleton (νβ : Measure unitInterval)
    (μZ' : Measure ℕ) [SFinite μZ'] (x y : ℕ) :
    catastropheKernel (νβ.prod μZ') x {y} = ((νβ.bind (fun b ↦ binomial x b)) ∗ μZ') {y} := by
  have hbin_m : Measurable (fun b : unitInterval ↦ binomial x b) :=
    measurable_binomial_left x
  have hf_m : Measurable (fun q : unitInterval × ℕ ↦
      if q.2 ≤ y then binomial x q.1 {y - q.2} else 0) := by
    rw [show (fun q : unitInterval × ℕ ↦
        if q.2 ≤ y then binomial x q.1 {y - q.2} else 0) =
        fun q ↦ catastropheStepMeasure x q {y} from
      funext fun q ↦ (catastropheStepMeasure_singleton x q y).symm]
    exact measurable_catastropheStepMeasure_singleton x y
  rw [catastropheKernel_singleton, lintegral_prod _ hf_m.aemeasurable, conv_nat_singleton]
  have hinner (b : unitInterval) : (∫⁻ z : ℕ, (if z ≤ y then binomial x b {y - z} else 0) ∂μZ') =
      ∑' c : ℕ, binomial x b {c} * (if c ≤ y then μZ' {y - c} else 0) := by
    have hs (f : ℕ → ℝ≥0∞) (hf : ∀ k, y < k → f k = 0) : ∑' k : ℕ, f k = ∑ k ∈ Finset.Iic y, f k :=
      tsum_eq_sum fun k hk ↦ hf k (by simpa [Finset.mem_Iic] using hk)
    rw [lintegral_countable', hs _ (fun _ hk ↦ by simp [not_le.mpr hk]),
      hs _ (fun _ hk ↦ by simp [not_le.mpr hk])]
    exact Finset.sum_bij (fun z _ ↦ y - z) (fun z hz ↦ Finset.mem_Iic.mpr (Nat.sub_le y z))
      (fun _ h₁ _ h₂ h ↦ by simp only [Finset.mem_Iic] at h₁ h₂; omega)
      (fun c hc ↦ ⟨y - c, Finset.mem_Iic.mpr (Nat.sub_le y c), by
        simp only [Finset.mem_Iic] at hc; omega⟩) fun z hz ↦ by
      simp only [Finset.mem_Iic] at hz
      simp only [hz, Nat.sub_le y z, ↓reduceIte, Nat.sub_sub_self hz, mul_comm]
  have hbin_c (c : ℕ) : Measurable (fun b : unitInterval ↦ binomial x b {c}) :=
    (Measure.measurable_coe (measurableSet_singleton c)).comp hbin_m
  simp_rw [hinner, Measure.bind_apply (measurableSet_singleton _) hbin_m.aemeasurable]
  rw [show (∑' c : ℕ, (∫⁻ b : unitInterval, binomial x b {c} ∂νβ) *
        if c ≤ y then μZ' {y - c} else 0) =
      ∑' c : ℕ, ∫⁻ b : unitInterval,
        binomial x b {c} * (if c ≤ y then μZ' {y - c} else 0) ∂νβ from
    tsum_congr fun c ↦ (lintegral_mul_const _ (hbin_c c)).symm,
    ← lintegral_tsum fun c ↦ ((hbin_c c).mul_const _).aemeasurable]

private lemma tsum_geom_conv_singleton (q : unitInterval)
    {μZ : Measure ℕ} (B : Measure ℕ) (y : ℕ) :
    (∑' d : ℕ, geometricMeasure q {d} * (B ∗ μZ.convolutionPower d) {y}) =
      (B ∗ compoundRandomSumMeasure (geometricMeasure q) μZ) {y} := by
  simp_rw [conv_nat_singleton]
  have hZ' (c : ℕ) :
      (if c ≤ y then compoundRandomSumMeasure (geometricMeasure q) μZ {y - c} else 0) =
        ∑' d : ℕ, geometricMeasure q {d} *
          if c ≤ y then μZ.convolutionPower d {y - c} else 0 := by
    by_cases hcy : c ≤ y
    · simp only [hcy, ↓reduceIte, compoundRandomSumMeasure_def, Measure.bind_apply
        (measurableSet_singleton _) Measurable.of_discrete.aemeasurable, lintegral_countable']
      exact tsum_congr fun d ↦ mul_comm _ _
    · simp [hcy]
  rw [show (∑' c : ℕ, B {c} *
        if c ≤ y then compoundRandomSumMeasure (geometricMeasure q) μZ {y - c} else 0) =
      ∑' c : ℕ, ∑' d : ℕ, geometricMeasure q {d} *
        (B {c} * if c ≤ y then μZ.convolutionPower d {y - c} else 0)
      from tsum_congr fun c ↦ by
        rw [hZ', ← ENNReal.tsum_mul_left]; exact tsum_congr fun d ↦ by ring,
    tsum_comm]
  exact tsum_congr fun d ↦ by rw [ENNReal.tsum_mul_left]

/-- Sample-path Markov law for the embedded chain `X'_n = Y_{T_n - 1}` (`main.tex:602-609`):
when `Z 0 = 0`, `(X'_n)` has path law
`markovChainLaw (Measure.dirac 0) (catastropheKernel (νβ.prod (compoundRandomSumMeasure
(geometricMeasure ⟨1 - p, ...⟩) μZ)))`. -/
theorem hasLaw_neutsEmbeddedX_of_init_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G Z : ℕ → Ω → ℕ} {β : ℕ → Ω → unitInterval} {ξ : ℕ → ℕ → Ω → ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ]
    (hG_meas : ∀ i, Measurable (G i)) (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω)
    (hG_indep : iIndepFun (fun i ω ↦ G (i + 1) ω) P)
    (hG_law : ∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1)
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P)
    (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P) (hZ0 : ∀ ω, Z 0 ω = 0)
    (hβ_meas : ∀ t, Measurable (β t)) (hW_meas : ∀ t j, Measurable (ξ t j))
    (hW_indep : iIndepFun (fun t ω ↦ (β t ω, fun j ↦ ξ t j ω)) P)
    (hW_law : ∀ t, HasLaw (fun ω ↦ (β t ω, fun j ↦ ξ t j ω)) (berSeqLaw νβ) P)
    (hGZ_indep : IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P)
    (hW_indep_GZ : IndepFun (fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω))
      (fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) P) :
    HasLaw (fun ω n ↦ neutsEmbeddedX G Z ξ n ω)
      (markovChainLaw (Measure.dirac 0) (catastropheKernel (νβ.prod (compoundRandomSumMeasure
        (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) μZ)))) P := by
  have := hG_indep.isProbabilityMeasure
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩
  have hX'_m (n : ℕ) : Measurable (neutsEmbeddedX G Z ξ n) :=
    measurable_neutsEmbeddedX hG_meas hG_pos hZ_meas hW_meas n
  have hX'_meas : ∀ n, AEMeasurable (neutsEmbeddedX G Z ξ n) P := fun n ↦ (hX'_m n).aemeasurable
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (Measure.dirac 0) _ hX'_meas]
  intro n w; rw [prefixLaw_singleton_eq_measure (fun i ↦ hX'_meas i)]
  have hX'0 (ω : Ω) : neutsEmbeddedX G Z ξ 0 ω = 0 := by simp [neutsEmbeddedX_def, hZ0 ω]
  let Gseq := fun ω i ↦ G (i + 1) ω; let Zseq := fun ω k ↦ Z (k + 1) ω
  let Wseq := fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)
  by_cases hw0 : w 0 = 0
  · rw [show (Measure.dirac (0 : ℕ)) {w 0} = 1 by simp [hw0], one_mul]
    let C (g : Fin n → ℕ) : Set Ω := {ω | (∀ i : Fin n, G (i.1 + 1) ω - 1 = g i) ∧
      (∀ i : Fin (n + 1), neutsEmbeddedX G Z ξ i.1 ω = w i)}
    have hpre : {ω | ∀ i : Fin (n + 1), neutsEmbeddedX G Z ξ i.1 ω = w i} = ⋃ g, C g := by
      ext ω; simp only [C, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨fun i ↦ G (i.1 + 1) ω - 1, fun _ ↦ rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    have hmeas_g (g) : MeasurableSet (C g) := (measurableSet_forall_fin fun i ↦
      ((hG_meas _).sub_const 1) (measurableSet_singleton _)).inter
      (measurableSet_forall_fin fun i ↦ hX'_m i.1 (measurableSet_singleton _))
    have hdisj_g : Pairwise (Function.onFun Disjoint C) :=
      pairwise_disjoint_fiber (C := C) (fun ω (i : Fin n) ↦ G (i.1 + 1) ω - 1) fun _ _ h ↦
        funext h.1
    rw [hpre, measure_iUnion hdisj_g hmeas_g]
    have hterm (g : Fin n → ℕ) : P (C g) = ∏ i : Fin n, geometricMeasure q {g i} *
        ((νβ.bind (fun b ↦ binomial (w i.castSucc) b)) ∗ μZ.convolutionPower (g i)) {w i.succ} := by
      let t := detRenewalTimes g
      let S : Fin n → Finset ℕ := fun i ↦ Finset.Ico (t i.1) (t (i.1 + 1) - 1)
      let B : Fin n → Ω → ℕ := fun i ω ↦ ∑ j ∈ Finset.range (w i.castSucc), ξ (t i.1) j ω
      let Z' : Fin n → Ω → ℕ := fun i ω ↦ ∑ k ∈ S i, Z (k + 1) ω
      have heqv_g {ω : Ω} (hg : ∀ i : Fin n, G (i.1 + 1) ω - 1 = g i) :
          (∀ i : Fin (n + 1), neutsEmbeddedX G Z ξ i.1 ω = w i) ↔
            ∀ i : Fin n, B i ω + Z' i ω = w i.succ := by
        refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
        · have hs := neutsEmbeddedX_succ_of_init_zero G Z ξ i.1 (hG_pos · · ω) (hZ0 ω)
          have hi0 := h i.castSucc; rw [Fin.val_castSucc] at hi0
          have hi1 := h i.succ; rw [Fin.val_succ] at hi1
          rw [hi0, hi1, neutsRenewalTime_eq_det hG_pos g hg i.2.le,
            neutsCompoundZ_eq_sum_det hG_pos g hg i] at hs; exact hs.symm
        · have hk : ∀ k (hk : k ≤ n), neutsEmbeddedX G Z ξ k ω = w ⟨k, Nat.lt_succ_of_le hk⟩ := by
            intro k; induction k with
            | zero => intro _; rw [hX'0 ω]; exact hw0.symm
            | succ k ihk =>
              intro hk1; have hs := neutsEmbeddedX_succ_of_init_zero G Z ξ k (hG_pos · · ω) (hZ0 ω)
              rw [ihk (Nat.le_of_lt hk1), neutsRenewalTime_eq_det hG_pos g hg (Nat.le_of_lt hk1),
                neutsCompoundZ_eq_sum_det hG_pos g hg ⟨k, hk1⟩] at hs; exact hs.trans (h ⟨k, hk1⟩)
          intro i; simpa using hk i.1 (Nat.lt_succ_iff.mp i.2)
      let AG : Set (ℕ → ℕ) := {u | ∀ i : Fin n, u i - 1 = g i}
      let setsZ (b : Fin n → ℕ) (i : Fin n) : Set ℕ :=
        if b i ≤ w i.succ then {w i.succ - b i} else ∅
      let AZ (b : Fin n → ℕ) : Set (ℕ → ℕ) := {v | ∀ i : Fin n, ∑ k ∈ S i, v k ∈ setsZ b i}
      let AW (b : Fin n → ℕ) : Set (ℕ → unitInterval × (ℕ → ℕ)) :=
        {v | ∀ i : Fin n, ∑ j ∈ Finset.range (w i.castSucc), (v (t i.1)).2 j = b i}
      let D (b : Fin n → ℕ) : Set Ω := (Gseq ⁻¹' AG) ∩ (Zseq ⁻¹' AZ b) ∩ (Wseq ⁻¹' AW b)
      have hpart_b : C g = ⋃ b : Fin n → ℕ, D b := by
        ext ω; simp only [C, D, AG, AZ, AW, setsZ, Set.mem_ofPred_eq, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨hg, hx⟩ ↦ ⟨fun i ↦ B i ω, ⟨hg, fun i ↦ by
            have hi := (heqv_g hg).mp hx i
            simp only [show B i ω ≤ w i.succ by omega, ↓reduceIte, Set.mem_singleton_iff]
            dsimp [B, Z', Zseq] at hi ⊢; omega⟩, fun _ ↦ rfl⟩,
          fun ⟨b, ⟨hg, hz⟩, hb⟩ ↦ ⟨hg, (heqv_g hg).mpr fun i ↦ by
            have hbi := hb i; have hzi := hz i; split_ifs at hzi with hle
            · simp only [Set.mem_singleton_iff] at hzi
              dsimp [B, Z', Zseq, Wseq] at hbi hzi ⊢; omega
            · exact False.elim hzi⟩⟩
      have hmw (b) : MeasurableSet (AW b) :=
        measurableSet_forall_fin fun i ↦ (Finset.measurable_sum _
        fun j _ ↦ (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply (t i.1))))
        (measurableSet_singleton _)
      have hmeas_b (b) : MeasurableSet (D b) := (((measurableSet_geomPrefix g).preimage
        (measurable_natSeq hG_meas)).inter ((measurableSet_blockSum S (setsZ b)).preimage
        (measurable_natSeq hZ_meas))).inter ((hmw b).preimage (measurable_berSeq hβ_meas hW_meas))
      have hdisj_b : Pairwise (Function.onFun Disjoint D) :=
        pairwise_disjoint_fiber (C := D) (fun ω (i : Fin n) ↦ B i ω) fun _ _ h ↦ funext h.2
      rw [hpart_b, measure_iUnion hdisj_b hmeas_b]
      have hterm_b (b : Fin n → ℕ) : P (D b) = ∏ i : Fin n, geometricMeasure q {g i} *
          ((νβ.bind (fun q ↦ binomial (w i.castSucc) q)) {b i} *
            if b i ≤ w i.succ then μZ.convolutionPower (g i) {w i.succ - b i} else 0) := by
        have hpre_tw : (Gseq ⁻¹' AG) ∩ (Zseq ⁻¹' AZ b) =
            (fun ω ↦ (Gseq ω, Zseq ω)) ⁻¹' (AG ×ˢ AZ b) := rfl
        rw [show D b = ((Gseq ⁻¹' AG) ∩ (Zseq ⁻¹' AZ b)) ∩ (Wseq ⁻¹' AW b) from rfl, hpre_tw,
          hW_indep_GZ.measure_inter_preimage_eq_mul _ _
            ((measurableSet_geomPrefix g).prod (measurableSet_blockSum S (setsZ b))) (hmw b),
          ← hpre_tw, measure_geom_and_blockSum hG_meas hG_indep hG_law hZ_meas hZ_indep hZ_law
            hGZ_indep g (setsZ b)]
        have hW_fac : P (Wseq ⁻¹' AW b) =
            ∏ i : Fin n, (νβ.bind (fun q ↦ binomial (w i.castSucc) q)) {b i} := by
          have hindB : iIndepFun (fun (i : Fin n) ω ↦ Wseq ω (t i.1)) P :=
            hW_indep.precomp fun i₁ i₂ h ↦ Fin.ext ((detRenewalTimes_strictMono g).injective h)
          let SWB (i : Fin n) : Set (unitInterval × (ℕ → ℕ)) :=
            {u | ∑ j ∈ Finset.range (w i.castSucc), u.2 j = b i}
          have hSWBm (i : Fin n) : MeasurableSet (SWB i) :=
            (Finset.measurable_sum _ fun j _ ↦
              (measurable_pi_apply j).comp measurable_snd) (measurableSet_singleton _)
          rw [show Wseq ⁻¹' AW b =
              ⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun ω ↦ Wseq ω (t i.1)) ⁻¹' SWB i by
              ext ω; simp [AW, SWB],
            hindB.measure_inter_preimage_eq_mul Finset.univ fun i _ ↦ hSWBm i]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [show (fun ω ↦ Wseq ω (t i.1)) ⁻¹' SWB i = B i ⁻¹' {b i} from rfl,
            ← Measure.map_apply (Finset.measurable_sum _ fun j _ ↦ hW_meas (t i.1) j)
            (measurableSet_singleton _), (hasLaw_berSeq_sum (hW_law (t i.1)) _).map_eq]
        rw [hW_fac, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          by_cases hbi : b i ≤ w i.succ
          · simp [setsZ, hbi]; ring
          · simp [setsZ, hbi]
      simp_rw [hterm_b]
      rw [ennreal_tsum_pi_prod n (fun i d ↦ geometricMeasure q {g i} *
        ((νβ.bind (fun q ↦ binomial (w i.castSucc) q)) {d} *
          if d ≤ w i.succ then μZ.convolutionPower (g i) {w i.succ - d} else 0))]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [ENNReal.tsum_mul_left, conv_nat_singleton]
    simp_rw [hterm]
    rw [ennreal_tsum_pi_prod n (fun i d ↦ geometricMeasure q {d} *
      ((νβ.bind (fun b ↦ binomial (w i.castSucc) b)) ∗ μZ.convolutionPower d) {w i.succ})]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [catastropheKernel_prod_singleton]; exact tsum_geom_conv_singleton q _ (w i.succ)
  · rw [show (Measure.dirac (0 : ℕ)) {w 0} = 0 by simp [hw0], zero_mul,
      show {ω | ∀ i : Fin (n + 1), neutsEmbeddedX G Z ξ i.1 ω = w i} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hw0 ((h 0).symm.trans (hX'0 ω)), measure_empty]

/-! ### Concrete product space and Green's function identity (`main.tex:588-615`) -/

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rw [show Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t by ext p; simp,
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) by ext p; simp,
    show Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t by ext p; simp, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]

private lemma indepFun_of_map {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {π : Ω → Ω'} (hπ : Measurable π)
    {f : Ω' → α} {g : Ω' → β} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g (P.map π)) : IndepFun (f ∘ π) (g ∘ π) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter, ← Measure.map_apply hπ
    ((hf hs).inter (hg ht)), ← Measure.map_apply hπ (hf hs), ← Measure.map_apply hπ (hg ht),
    h.measure_inter_preimage_eq_mul s t hs ht]

/-- Concrete product probability space realizing the Section 5 Neuts coupling `(G, Z, β, ξ)` for
arbitrary `p ∈ [0, 1)`, `νβ`, `μZ`, and initial distribution `μ₀` (`main.tex:588-600`). -/
theorem exists_neutsProcess_probSpace {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (G Z : ℕ → Ω → ℕ) (β : ℕ → Ω → unitInterval) (ξ : ℕ → ℕ → Ω → ℕ),
      IsProbabilityMeasure P ∧ P.map (Z 0) = μ₀ ∧
      (∀ i, Measurable (G i)) ∧ (∀ i ≥ 1, ∀ ω, 1 ≤ G i ω) ∧
      iIndepFun (fun i ω ↦ G (i + 1) ω) P ∧
      (∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1)
        (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) P) ∧
      (∀ i, Measurable (Z i)) ∧ iIndepFun (fun i ω ↦ Z (i + 1) ω) P ∧
      (∀ i ≥ 1, HasLaw (Z i) μZ P) ∧ (∀ t, Measurable (β t)) ∧ (∀ t j, Measurable (ξ t j)) ∧
      iIndepFun (fun t ω ↦ (β t ω, fun j ↦ ξ t j ω)) P ∧
      (∀ t, HasLaw (fun ω ↦ (β t ω, fun j ↦ ξ t j ω)) (berSeqLaw νβ) P) ∧
      IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P ∧
      IndepFun (Z 0) (fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) P ∧
      IndepFun (fun ω ↦ (Z 0 ω, fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω))
        (fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) P := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩
  let μG := Measure.infinitePi (fun _ : ℕ ↦ geometricMeasure q)
  let μZ_seq := Measure.infinitePi (fun _ : ℕ ↦ μZ)
  let μW := Measure.infinitePi (fun _ : ℕ ↦ berSeqLaw νβ)
  let Ω := (ℕ × (ℕ → ℕ) × (ℕ → ℕ)) × (ℕ → unitInterval × (ℕ → ℕ))
  let P : Measure Ω := (μ₀.prod (μG.prod μZ_seq)).prod μW
  let G : ℕ → Ω → ℕ := fun | 0, _ => 1 | i + 1, ω => ω.1.2.1 i + 1
  let Z : ℕ → Ω → ℕ := fun | 0, ω => ω.1.1 | i + 1, ω => ω.1.2.2 i
  let β : ℕ → Ω → unitInterval := fun t ω ↦ (ω.2 t).1
  let ξ : ℕ → ℕ → Ω → ℕ := fun t j ω ↦ (ω.2 t).2 j
  have hmap1 : P.map Prod.fst = μ₀.prod (μG.prod μZ_seq) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap2 : P.map Prod.snd = μW := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmapGZ : (μ₀.prod (μG.prod μZ_seq)).map Prod.snd = μG.prod μZ_seq := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmG : Measurable (fun ω : Ω ↦ ω.1.2.1) := measurable_fst.comp (measurable_snd.comp
    measurable_fst)
  have hmZ : Measurable (fun ω : Ω ↦ ω.1.2.2) := measurable_snd.comp (measurable_snd.comp
    measurable_fst)
  have hprojG : P.map (fun ω ↦ ω.1.2.1) = μG := by
    rw [show (fun ω : Ω ↦ ω.1.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.fst from rfl, ← Measure.map_map
      measurable_fst (measurable_snd.comp measurable_fst), ← Measure.map_map measurable_snd
      measurable_fst, hmap1, hmapGZ, Measure.map_fst_prod, measure_univ, one_smul]
  have hprojZ : P.map (fun ω ↦ ω.1.2.2) = μZ_seq := by
    rw [show (fun ω : Ω ↦ ω.1.2.2) = Prod.snd ∘ Prod.snd ∘ Prod.fst from rfl, ← Measure.map_map
      measurable_snd (measurable_snd.comp measurable_fst), ← Measure.map_map measurable_snd
      measurable_fst, hmap1, hmapGZ, Measure.map_snd_prod, measure_univ, one_smul]
  have hG_m : ∀ i, Measurable (G i) := fun
    | 0 => measurable_const
    | i + 1 => ((measurable_pi_apply i).comp hmG).add_const 1
  have hZ_m : ∀ i, Measurable (Z i) := fun
    | 0 => measurable_fst.comp measurable_fst
    | i + 1 => (measurable_pi_apply i).comp hmZ
  have h_lift_iIndep {α γ : Type} [MeasurableSpace α] [MeasurableSpace γ]
      {proj : Ω → (ℕ → α)} (hpm : Measurable proj) {π : Measure (ℕ → α)} (hpe : P.map proj = π)
      {X : ℕ → α → γ} (hXm : ∀ i, Measurable (X i)) (hpi : iIndepFun (fun i u ↦ X i (u i)) π) :
      iIndepFun (fun i ω ↦ X i (proj ω i)) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hmi : ∀ i ∈ S, MeasurableSet ((fun u : ℕ → α ↦ X i (u i)) ⁻¹' sets i) := fun i hi ↦
      (hXm i (hsets i hi)).preimage (measurable_pi_apply i)
    have hmeas_int : MeasurableSet (⋂ i ∈ S, (fun u : ℕ → α ↦ X i (u i)) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet hmi
    rw [show (⋂ i ∈ S, (fun ω ↦ X i (proj ω i)) ⁻¹' sets i) = proj ⁻¹' (⋂ i ∈ S,
        (fun u : ℕ → α ↦ X i (u i)) ⁻¹' sets i) by ext; simp,
      ← Measure.map_apply hpm hmeas_int, hpe, hpi.measure_inter_preimage_eq_mul S hsets]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [show (fun ω ↦ X i (proj ω i)) ⁻¹' sets i = proj ⁻¹' ((fun u ↦ X i (u i)) ⁻¹' sets i)
        from rfl, ← Measure.map_apply hpm (hmi i hi), hpe]
  have h_lift_eval {α : Type} [MeasurableSpace α] {proj : Ω → (ℕ → α)} (hpm : Measurable proj)
      {μ : Measure α} [IsProbabilityMeasure μ] (hp : P.map proj = Measure.infinitePi fun _ ↦ μ)
      (k : ℕ) : HasLaw (fun ω ↦ proj ω k) μ P :=
    ⟨((measurable_pi_apply k).comp hpm).aemeasurable, by
      rw [show (fun ω ↦ proj ω k) = (fun u : ℕ → α ↦ u k) ∘ proj from rfl,
        ← Measure.map_map (measurable_pi_apply k) hpm, hp, Measure.infinitePi_map_eval]⟩
  refine ⟨Ω, inferInstance, P, G, Z, β, ξ, inferInstance,
    by rw [show Z 0 = Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst,
      hmap1, Measure.map_fst_prod, measure_univ, one_smul],
    hG_m, fun i hi _ ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact Nat.le_add_left 1 _,
    h_lift_iIndep hmG hprojG (fun _ ↦ measurable_id.add_const 1) (iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ geometricMeasure q) (X := fun _ n ↦ n + 1)
      (fun _ ↦ measurable_id.add_const 1)),
    fun i hi ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
                  simpa [G] using h_lift_eval hmG hprojG k,
    hZ_m, h_lift_iIndep hmZ hprojZ (fun _ ↦ measurable_id)
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μZ) (X := fun _ n ↦ n) (fun _ ↦ measurable_id)),
    fun i hi ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact h_lift_eval hmZ hprojZ k,
    fun t ↦ measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd),
    fun t j ↦ (measurable_pi_apply j).comp (measurable_snd.comp ((measurable_pi_apply t).comp
      measurable_snd)),
    h_lift_iIndep measurable_snd hmap2 (fun _ ↦ measurable_id) (iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ berSeqLaw νβ) (X := fun _ w ↦ w) (fun _ ↦ measurable_id)),
    fun t ↦ h_lift_eval measurable_snd hmap2 t, ?_, ?_, ?_⟩
  · have hind := indepFun_prod_fst_snd μG μZ_seq
    rw [← hmapGZ, ← hmap1, Measure.map_map measurable_snd measurable_fst] at hind
    exact (indepFun_of_map (measurable_snd.comp measurable_fst) measurable_fst measurable_snd
      hind).comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add_const 1)
      measurable_id
  · have hind := indepFun_prod_fst_snd μ₀ (μG.prod μZ_seq); rw [← hmap1] at hind
    exact (indepFun_of_map measurable_fst measurable_fst measurable_snd hind).comp measurable_id
      ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add_const 1).prodMap
        measurable_id)
  · exact (indepFun_prod_fst_snd (μ₀.prod (μG.prod μZ_seq)) μW).comp (measurable_id.prodMap
      ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add_const 1).prodMap
        measurable_id)) measurable_id

private def detNeutsY : ∀ n, (Fin n → Bool) → (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ
  | 0, _, _, _ => 0
  | n + 1, r, zs, ws => let y := detNeutsY n (Fin.init r) zs ws
      if r (Fin.last n) then ∑ j ∈ Finset.range y, ws (n + 1) j else y + zs n

private lemma neutsProcessY_eq_detNeutsY {Ω : Type*} {G Z : ℕ → Ω → ℕ} {ξ : ℕ → ℕ → Ω → ℕ}
    (hZ0 : ∀ ω, Z 0 ω = 0) (ω : Ω) : ∀ n : ℕ, neutsProcessY G Z ξ n ω =
      detNeutsY n (fun j : Fin n ↦ decide (IsNeutsRenewalTime G (j.1 + 1) ω))
        (fun k ↦ Z (k + 1) ω) (fun t j ↦ ξ t j ω)
  | 0 => by simp [detNeutsY, hZ0 ω]
  | n + 1 => by
    rw [neutsProcessY_succ, neutsProcessY_eq_detNeutsY hZ0 ω n]
    simp only [detNeutsY, Fin.init_def, Fin.val_castSucc, Fin.val_last]
    by_cases h : IsNeutsRenewalTime G (n + 1) ω
    · simp only [h, ↓reduceIte, decide_true]
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true]

private lemma measurable_detNeutsY : ∀ (n : ℕ) (s : Fin n → Bool), Measurable
    (fun q : (ℕ → ℕ) × (ℕ → unitInterval × (ℕ → ℕ)) ↦ detNeutsY n s q.1 (fun t j ↦ (q.2 t).2 j))
  | 0, _ => measurable_const
  | n + 1, s => by
    dsimp only [detNeutsY]; cases hs : s (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (measurable_detNeutsY n (Fin.init s)).add ((measurable_pi_apply n).comp measurable_fst)
    · simp only [↓reduceIte]
      exact measurable_select_nat (measurable_detNeutsY n (Fin.init s))
        (fun y q ↦ ∑ j ∈ Finset.range y, (q.2 (n + 1)).2 j) fun _ ↦ Finset.measurable_sum _
          fun j _ ↦ (measurable_pi_apply j).comp (measurable_snd.comp
            ((measurable_pi_apply (n + 1)).comp measurable_snd))

/-- **Green's function identity** linking Neuts' Markov chain `(Y_n)` (`main.tex:146-149`,
`594-600`) and the embedded catastrophe chain `(X'_n)` (`main.tex:602-609`):
`(1 - p) * ∑_{m=0}^∞ P_0(Y_m = 0) = ∑_{k=0}^∞ P_0(X'_{k+1} = 0)`. -/
theorem tsum_pow_neutsKernel_zero_eq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] :
    ENNReal.ofReal (1 - p) * (∑' m : ℕ, ((neutsKernel
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ (νβ.prod μZ) ^ m) 0) {0}) =
      ∑' k : ℕ, ((catastropheKernel (νβ.prod (compoundRandomSumMeasure
        (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ)) ^
          (k + 1)) 0) {0} := by
  obtain ⟨Ω, _, P, G, Z₀, β, ξ, _, _, hG_m, hG_pos, hG_indep, hG_law,
    hZ₀_m, hZ₀_indep, hZ₀_law, hβ_m, hW_m, hW_indep, hW_law, hGZ₀_indep, _, hW_indep_all₀⟩ :=
    exists_neutsProcess_probSpace hp.1.le hp.2 νβ μZ (Measure.dirac 0)
  let Z : ℕ → Ω → ℕ := fun | 0, _ => 0 | i + 1, ω => Z₀ (i + 1) ω
  have hZ_m : ∀ i, Measurable (Z i) := fun | 0 => measurable_const | i + 1 => hZ₀_m (i + 1)
  have hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P := fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact hZ₀_law (k + 1) (Nat.succ_pos k)
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun _ ↦ rfl
  have hW_indep_GZ : IndepFun (fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω))
      (fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) P := hW_indep_all₀.comp measurable_snd measurable_id
  have hG_ZW_indep := indepFun_fst_of_indepFun_prod (measurable_natSeq hG_m).aemeasurable
    (measurable_natSeq hZ_m).aemeasurable (measurable_berSeq hβ_m hW_m).aemeasurable
    hGZ₀_indep hW_indep_GZ
  have hY := hasLaw_neutsProcessY hp.1.le hp.2 νβ μZ hG_m hG_pos hG_indep hG_law hZ_m hZ₀_indep
    hZ_law hβ_m hW_m hW_indep hW_law hGZ₀_indep (indepFun_const_left 0 _)
    (hW_indep_GZ.comp (measurable_const.prodMk measurable_id) measurable_id)
  have hX' := hasLaw_neutsEmbeddedX_of_init_zero hp.1.le hp.2 νβ μZ hG_m hG_pos hG_indep hG_law
    hZ_m hZ₀_indep hZ_law hZ0 hβ_m hW_m hW_indep hW_law hGZ₀_indep hW_indep_GZ
  let κ := neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ (νβ.prod μZ)
  let κ' := catastropheKernel (νβ.prod (compoundRandomSumMeasure
    (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))
  have hYm_law (m : ℕ) : P {ω | neutsProcessY G Z ξ m ω = 0} = ((κ ^ m) 0) {0} := by
    have hm := hY.eval_markovChainLaw (P.map (Z 0)) κ m
    rw [show P.map (Z 0) = Measure.dirac 0 by rw [show Z 0 = fun _ ↦ 0 from rfl,
      Measure.map_const, measure_univ, one_smul], Measure.dirac_bind (Kernel.measurable _)] at hm
    rw [show {ω | neutsProcessY G Z ξ m ω = 0} = neutsProcessY G Z ξ m ⁻¹' {0} from rfl,
      ← Measure.map_apply (measurable_neutsProcessY hG_m hG_pos hZ_m hW_m m)
      (measurableSet_singleton 0), hm.map_eq]
  have hXk_law (k : ℕ) : P {ω | neutsEmbeddedX G Z ξ (k + 1) ω = 0} = ((κ' ^ (k + 1)) 0) {0} := by
    have hk := hX'.eval_markovChainLaw (Measure.dirac 0) κ' (k + 1)
    rw [Measure.dirac_bind (Kernel.measurable _)] at hk
    have hX'_m := measurable_neutsEmbeddedX hG_m hG_pos hZ_m hW_m (k + 1)
    rw [show {ω | neutsEmbeddedX G Z ξ (k + 1) ω = 0} = neutsEmbeddedX G Z ξ (k + 1) ⁻¹' {0}
      from rfl, ← Measure.map_apply hX'_m (measurableSet_singleton 0), hk.map_eq]
  have hjoint (m : ℕ) : ENNReal.ofReal (1 - p) * ((κ ^ m) 0) {0} =
      P ({ω | neutsProcessY G Z ξ m ω = 0} ∩ {ω | IsNeutsRenewalTime G (m + 1) ω}) := by
    let SD (r : Fin m → Bool) : Set ((ℕ → ℕ) × (ℕ → unitInterval × (ℕ → ℕ))) :=
      {q | detNeutsY m r q.1 (fun t j ↦ (q.2 t).2 j) = 0}
    let zw := fun ω ↦ (fun k ↦ Z (k + 1) ω, fun t ↦ (β t ω, fun j ↦ ξ t j ω))
    have hSD_m (r) : MeasurableSet (SD r) := (measurable_detNeutsY m r) (measurableSet_singleton 0)
    have hzw_m : Measurable zw := (measurable_natSeq hZ_m).prodMk (measurable_berSeq hβ_m hW_m)
    have hfac {k : ℕ} (s : Fin k → Bool) (r : Fin m → Bool) :
        P (renEvent G k s ∩ (zw ⁻¹' SD r)) = P (renEvent G k s) * P (zw ⁻¹' SD r) := by
      rw [renEvent_eq_preimage hG_pos, hG_ZW_indep.measure_inter_preimage_eq_mul _ _
        (measurableSet_renPre _) (hSD_m r), ← renEvent_eq_preimage hG_pos]
    have hmi {k : ℕ} (s : Fin k → Bool) (r : Fin m → Bool) :
        MeasurableSet (renEvent G k s ∩ (zw ⁻¹' SD r)) := by
      rw [renEvent_eq_preimage hG_pos]
      exact ((measurableSet_renPre _).preimage (measurable_natSeq hG_m)).inter (hzw_m (hSD_m r))
    have h1 : {ω | neutsProcessY G Z ξ m ω = 0} ∩ {ω | IsNeutsRenewalTime G (m + 1) ω} =
        ⋃ r : Fin m → Bool, renEvent G (m + 1) (Fin.snoc r true) ∩ (zw ⁻¹' SD r) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
        SD, zw, mem_renEvent_iff]
      refine ⟨fun ⟨hy, hr⟩ ↦ ⟨fun j ↦ decide (IsNeutsRenewalTime G (j.1 + 1) ω),
          Fin.lastCases (by simpa using hr) (fun _ ↦ by simp),
          by rw [← neutsProcessY_eq_detNeutsY hZ0 ω m]; exact hy⟩,
        fun ⟨r, hr, hd⟩ ↦ ⟨by
          rw [show r = fun j : Fin m ↦ decide (IsNeutsRenewalTime G (j.1 + 1) ω) from
            funext fun j ↦ by simpa using (hr j.castSucc).symm,
            ← neutsProcessY_eq_detNeutsY hZ0 ω m] at hd
          exact hd, by simpa using hr (Fin.last m)⟩⟩
    have h0 : {ω | neutsProcessY G Z ξ m ω = 0} =
        ⋃ r : Fin m → Bool, renEvent G m r ∩ (zw ⁻¹' SD r) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        SD, zw, mem_renEvent_iff]
      exact ⟨fun hy ↦ ⟨fun j ↦ decide (IsNeutsRenewalTime G (j.1 + 1) ω), fun _ ↦ rfl,
          by rw [← neutsProcessY_eq_detNeutsY hZ0 ω m]; exact hy⟩,
        fun ⟨r, hr, hd⟩ ↦ by
          rw [show r = fun j ↦ decide (IsNeutsRenewalTime G (j.1 + 1) ω) from
            funext fun j ↦ (hr j).symm, ← neutsProcessY_eq_detNeutsY hZ0 ω m] at hd
          exact hd⟩
    have hdisj1 : Pairwise (Function.onFun Disjoint
        (fun r : Fin m → Bool ↦ renEvent G (m + 1) (Fin.snoc r true) ∩ (zw ⁻¹' SD r))) :=
      pairwise_disjoint_fiber
        (C := fun r : Fin m → Bool ↦ renEvent G (m + 1) (Fin.snoc r true) ∩ (zw ⁻¹' SD r))
        (fun ω (j : Fin m) ↦ decide (IsNeutsRenewalTime G (j.1 + 1) ω))
        fun _ _ h ↦ funext fun j ↦ by simpa using h.1 j.castSucc
    have hdisj0 : Pairwise (Function.onFun Disjoint
        (fun r : Fin m → Bool ↦ renEvent G m r ∩ (zw ⁻¹' SD r))) :=
      pairwise_disjoint_fiber
        (C := fun r : Fin m → Bool ↦ renEvent G m r ∩ (zw ⁻¹' SD r))
        (fun ω (j : Fin m) ↦ decide (IsNeutsRenewalTime G (j.1 + 1) ω)) fun _ _ h ↦ funext h.1
    rw [← hYm_law m, h1, h0, measure_iUnion hdisj1 (fun r ↦ hmi (Fin.snoc r true) r),
      measure_iUnion hdisj0 (fun r ↦ hmi r r), tsum_fintype, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hfac (Fin.snoc r true) r, hfac r r, measure_renewalPattern hp.1.le hp.2 (m + 1) hG_m
        hG_pos hG_indep hG_law (Fin.snoc r true), measure_renewalPattern hp.1.le hp.2 m hG_m hG_pos
        hG_indep hG_law r, Fin.prod_univ_castSucc, Fin.snoc_last]
    simp_rw [Fin.snoc_castSucc]; simp only [↓reduceIte]; ring
  let E (k m : ℕ) : Set Ω :=
    {ω | neutsEmbeddedX G Z ξ (k + 1) ω = 0 ∧ neutsRenewalTime G (k + 1) ω = m + 1}
  have hE_m (k m : ℕ) : MeasurableSet (E k m) :=
    (measurable_neutsEmbeddedX hG_m hG_pos hZ_m hW_m (k + 1) (measurableSet_singleton 0)).inter
      (measurable_neutsRenewalTime hG_m (k + 1) (measurableSet_singleton (m + 1)))
  change ENNReal.ofReal (1 - p) * ∑' m : ℕ, ((κ ^ m) 0) {0} = ∑' k : ℕ, ((κ' ^ (k + 1)) 0) {0}
  rw [← ENNReal.tsum_mul_left]; simp_rw [hjoint]
  have hpart_m (m : ℕ) : P ({ω | neutsProcessY G Z ξ m ω = 0} ∩
      {ω | IsNeutsRenewalTime G (m + 1) ω}) = ∑' k : ℕ, P (E k m) := by
    rw [show {ω | neutsProcessY G Z ξ m ω = 0} ∩ {ω | IsNeutsRenewalTime G (m + 1) ω} =
        ⋃ k : ℕ, E k m by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
        isNeutsRenewalTime_iff, E]
      exact ⟨fun ⟨hy, k, hk1, hTk⟩ ↦ by
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          exact ⟨u, by rw [neutsEmbeddedX_def, hTk, Nat.add_sub_cancel]; exact hy, hTk⟩,
        fun ⟨k, hx, hTk⟩ ↦ ⟨by rw [neutsEmbeddedX_def, hTk, Nat.add_sub_cancel] at hx; exact hx,
          k + 1, Nat.succ_pos k, hTk⟩⟩]
    exact measure_iUnion (fun _ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne
      (Nat.succ_injective ((neutsRenewalTime_strictMono (hG_pos · · ω)).injective
        (h₁.2.trans h₂.2.symm)))) fun k ↦ hE_m k m
  simp_rw [hpart_m]; rw [tsum_comm]; refine tsum_congr fun k ↦ ?_
  have hdisj_k : Pairwise (Function.onFun Disjoint (E k)) :=
    pairwise_disjoint_fiber (C := E k) (fun ω ↦ neutsRenewalTime G (k + 1) ω - 1) fun _ _ h ↦ by
      simp only [E, Set.mem_ofPred_eq] at h; omega
  rw [← hXk_law k, show {ω | neutsEmbeddedX G Z ξ (k + 1) ω = 0} = ⋃ m : ℕ, E k m by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun hx ↦ ⟨neutsRenewalTime G (k + 1) ω - 1, hx, (Nat.sub_add_cancel
      (neutsRenewalTime_pos (hG_pos · · ω) (Nat.succ_pos k))).symm⟩, fun ⟨_, hx, _⟩ ↦ hx⟩]
  exact (measure_iUnion hdisj_k fun m ↦ hE_m k m).symm

/-- Recurrence equivalence at state `0` between Neuts' chain `(Y_n)` and the embedded catastrophe
chain `(X'_n)` (`main.tex:614-615`). -/
theorem isRecurrent_neutsKernel_iff_catastropheKernel {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] : (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le,
      sub_le_self 1 hp.1.le⟩ (νβ.prod μZ)).IsRecurrent 0 ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsRecurrent 0 := by
  rw [Kernel.isRecurrent_iff_tsum_eq_top, Kernel.isRecurrent_iff_tsum_eq_top]
  have hsplit : (∑' k : ℕ, ((catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ)) ^ k)
        0) {0}) =
      1 + ∑' k : ℕ, ((catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ)) ^ (k + 1)) 0) {0} := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp [pow_zero, Kernel.one_def, Kernel.id_apply]
  have hgreen := tsum_pow_neutsKernel_zero_eq hp νβ μZ
  have hc0 : ENNReal.ofReal (1 - p) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2)).ne'
  rw [hsplit, ENNReal.add_eq_top, or_iff_right ENNReal.one_ne_top, ← hgreen, ENNReal.mul_eq_top]
  simp [hc0, ENNReal.ofReal_ne_top]

/-- Transience equivalence at state `0` between Neuts' chain `(Y_n)` and the embedded catastrophe
chain `(X'_n)` (`main.tex:614-615`). -/
theorem isTransient_neutsKernel_iff_catastropheKernel {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] : (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le,
      sub_le_self 1 hp.1.le⟩ (νβ.prod μZ)).IsTransient 0 ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsTransient 0 := by
  rw [Kernel.isTransient_iff, Kernel.isTransient_iff,
    isRecurrent_neutsKernel_iff_catastropheKernel hp νβ μZ]

end Papers.arxiv_2211_14193
