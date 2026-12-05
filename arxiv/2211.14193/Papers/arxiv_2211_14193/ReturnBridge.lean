module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v1, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.Representation

/-!
# Exchangeability, Time-Reversal, Equation (4), and the Recurrence Criterion Bridge

This module formalizes the time-reversal / exchangeability identity (`main.tex:215-225`,
`main.tex:512-513`), Equation (4) (`\label{eq:I}`, `main.tex:228-234`), and the Markov chain
recurrence criterion bridge (`main.tex:207-208`) of Fontes, Machado, and Schinazi
(`arXiv:2211.14193v1`).
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology unitInterval MeasureTheory

/-! ### Time-reversal involutions and exchangeability (`main.tex:215-225`, `main.tex:512`) -/

/-- Time-reversal involution `k ↦ n + 1 - k` on `{1, ..., n}` (`main.tex:215-225`). -/
def timeRev (n k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ n then n + 1 - k else k

/-- `timeRev n` is an involution on `ℕ`. -/
theorem timeRev_involutive (n : ℕ) : Function.Involutive (timeRev n) := by
  intro k
  dsimp [timeRev]
  split_ifs <;> omega

/-- `timeRev n` is injective on `ℕ`. -/
theorem timeRev_injective (n : ℕ) : Function.Injective (timeRev n) :=
  (timeRev_involutive n).injective

/-- Shifted time-reversal involution `j ↦ n + 2 - j` on `{2, ..., n}` (`main.tex:512`). -/
def timeRevFromTwo (n j : ℕ) : ℕ :=
  if 2 ≤ j ∧ j ≤ n then n + 2 - j else j

/-- `timeRevFromTwo n` is an involution on `ℕ`. -/
theorem timeRevFromTwo_involutive (n : ℕ) : Function.Involutive (timeRevFromTwo n) := by
  intro j
  dsimp [timeRevFromTwo]
  split_ifs <;> omega

/-- `timeRevFromTwo n` is injective on `ℕ`. -/
theorem timeRevFromTwo_injective (n : ℕ) : Function.Injective (timeRevFromTwo n) :=
  (timeRevFromTwo_involutive n).injective

private lemma identDistrib_seq_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure α} {X : ℕ → Ω → α}
    (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) ν P)
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ X (f i) ω) P P := by
  have h1 : HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ ν) P :=
    h_indep.hasLaw_infinitePi h_law (aemeasurable_pi_iff.mpr fun i ↦ (h_law i).aemeasurable)
  have h2 : HasLaw (fun ω i ↦ X (f i) ω) (Measure.infinitePi fun _ : ℕ ↦ ν) P :=
    (h_indep.precomp hf).hasLaw_infinitePi (fun i ↦ h_law (f i))
      (aemeasurable_pi_iff.mpr fun i ↦ (h_law (f i)).aemeasurable)
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

private lemma identDistrib_pair_seq_of_hypothesis1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (unitInterval × ℕ)} {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (h_hyp1 : Hypothesis1 P (fun j ω ↦ (β j ω : ℝ)) Z)
    {f_β f_Z : ℕ → ℕ} (hfβ : Function.Injective f_β) (hfZ : Function.Injective f_Z) :
    IdentDistrib (fun ω ↦ (fun j ↦ β j ω, fun i ↦ Z i ω))
      (fun ω ↦ (fun j ↦ β (f_β j) ω, fun i ↦ Z (f_Z i) ω)) P P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hβ_indep : iIndepFun β P :=
    h_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hZ_indep : iIndepFun Z P :=
    h_indep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hβ_law : ∀ j, HasLaw (β j) (ν.map Prod.fst) P := fun j ↦ by
    refine ⟨measurable_fst.comp_aemeasurable (h_law j).aemeasurable, ?_⟩
    rw [← (h_law j).map_eq,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (h_law j).aemeasurable]
    rfl
  have hZ_law : ∀ i, HasLaw (Z i) (ν.map Prod.snd) P := fun i ↦ by
    refine ⟨measurable_snd.comp_aemeasurable (h_law i).aemeasurable, ?_⟩
    rw [← (h_law i).map_eq,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (h_law i).aemeasurable]
    rfl
  have hβ_id := identDistrib_seq_of_iIndepFun hβ_indep hβ_law hfβ
  have hZ_id := identDistrib_seq_of_iIndepFun hZ_indep hZ_law hfZ
  have hproj : Measurable (fun b : ℕ → ℝ ↦ fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (b j)) :=
    measurable_pi_iff.mpr fun j ↦ continuous_projIcc.measurable.comp (measurable_pi_apply j)
  have h_ind_βZ : IndepFun (fun ω j ↦ β j ω) (fun ω i ↦ Z i ω) P := by
    have hcomp := (hypothesis1_iff P (fun j ω ↦ (β j ω : ℝ)) Z).mp h_hyp1
    have heq : (fun b : ℕ → ℝ ↦ fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (b j)) ∘
        (fun ω j ↦ (β j ω : ℝ)) = (fun ω j ↦ β j ω) := by
      funext ω j
      exact Set.projIcc_of_mem zero_le_one (β j ω).2
    rw [← heq]
    exact hcomp.comp hproj measurable_id
  have h_ind_perm : IndepFun (fun ω j ↦ β (f_β j) ω) (fun ω i ↦ Z (f_Z i) ω) P :=
    h_ind_βZ.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (f_β j))
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f_Z i))
  refine ⟨hβ_id.aemeasurable_fst.prodMk hZ_id.aemeasurable_fst,
    hβ_id.aemeasurable_snd.prodMk hZ_id.aemeasurable_snd, ?_⟩
  rw [h_ind_βZ.map_prod_eq_prod_map_map hβ_id.aemeasurable_fst hZ_id.aemeasurable_fst,
    h_ind_perm.map_prod_eq_prod_map_map hβ_id.aemeasurable_snd hZ_id.aemeasurable_snd,
    hβ_id.map_eq, hZ_id.map_eq]

private lemma survivalProd_timeRevFromTwo {Ω : Type*} (β : ℕ → Ω → ℝ) {i n : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (ω : Ω) :
    survivalProd (fun j ω ↦ β (timeRevFromTwo n j) ω) i n ω =
      survivalProd β 1 (n + 1 - i) ω := by
  rw [survivalProd_def, survivalProd_def]
  refine Finset.prod_bij (fun j _ ↦ n + 2 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Ico] at hj₁ hj₂
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨n + 2 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Ico] at hj
    have hrev : timeRevFromTwo n j = n + 2 - j := by
      dsimp [timeRevFromTwo]
      exact ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim
    rw [hrev]

private lemma sum_log_survivalProd_timeRevFromTwo {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ)
    (n : ℕ) (s : ℝ) (ω : Ω) :
    (∑ i ∈ Finset.Icc 1 n,
      (Z (timeRev n i) ω : ℝ) *
        Real.log (1 - survivalProd (fun j ω ↦ β (timeRevFromTwo n j) ω) i n ω * (1 - s))) =
    ∑ i ∈ Finset.Icc 1 n,
      (Z i ω : ℝ) *
        Real.log (1 - survivalProd β 1 i ω * (1 - s)) := by
  refine Finset.sum_bij (fun i _ ↦ n + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨n + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hrev : timeRev n i = n + 1 - i := by
      dsimp [timeRev]
      exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim
    rw [hrev, survivalProd_timeRevFromTwo β hi.1 hi.2 ω]

/-- Second expectation formula of Section 4.3 (`main.tex:512-513`): under `Hypothesis1`, for
`0 < s ≤ 1`,
`E[s^{X_n}] = E[exp(∑_{i=1}^n Z_i ln(1 - β_{1,i}(1 - s)))]`. -/
theorem pgf_catastropheKernel_pow_zero_eq_integral_exp_one_i {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (h_hyp1 : Hypothesis1 P (fun j ω ↦ (β j ω : ℝ)) Z)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    pgf id (((catastropheKernel ν) ^ n) 0) s =
      ∫ ω, Real.exp (∑ i ∈ Finset.Icc 1 n,
        (Z i ω : ℝ) *
          Real.log (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) 1 i ω * (1 - s))) ∂P := by
  rw [pgf_catastropheKernel_pow_zero_eq_integral_exp h_indep h_law n hs0 hs1]
  have hid := identDistrib_pair_seq_of_hypothesis1 h_indep h_law h_hyp1
    (timeRevFromTwo_injective n) (timeRev_injective n)
  let Φ : (ℕ → unitInterval) × (ℕ → ℕ) → ℝ := fun p ↦
    Real.exp (∑ i ∈ Finset.Icc 1 n,
      (p.2 i : ℝ) *
        Real.log (1 - (∏ j ∈ Finset.Ico (i + 1) (n + 1), (p.1 j : ℝ)) * (1 - s)))
  have hΦ : Measurable Φ := by
    refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
    refine Measurable.mul ?_ ?_
    · exact (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_pi_apply i).comp measurable_snd)
    · refine Real.measurable_log.comp (measurable_const.sub (Measurable.mul_const ?_ _))
      exact Finset.measurable_prod _ fun j _ ↦
        measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst)
  have hcomp := (hid.comp hΦ).integral_eq
  have h1 : (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc 1 n,
      (Z i ω : ℝ) * Real.log (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω * (1 - s)))) =
      Φ ∘ (fun ω ↦ (fun j ↦ β j ω, fun i ↦ Z i ω)) := by
    funext ω
    simp only [Φ, Function.comp_apply, survivalProd_def]
  have h2 : Φ ∘ (fun ω ↦ (fun j ↦ β (timeRevFromTwo n j) ω, fun i ↦ Z (timeRev n i) ω)) =
      fun ω ↦ Real.exp (∑ i ∈ Finset.Icc 1 n,
        (Z i ω : ℝ) * Real.log (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) 1 i ω * (1 - s))) := by
    funext ω
    have hsum := sum_log_survivalProd_timeRevFromTwo (fun j ω ↦ (β j ω : ℝ)) Z n s ω
    simp only [survivalProd_def] at hsum
    simp only [Φ, Function.comp_apply, survivalProd_def, hsum]
  rwa [← h1, h2] at hcomp

/-- Pointwise time-reversal of `survivalProd` under `timeRev n` (`main.tex:217-225`). -/
theorem survivalProd_timeRev {Ω : Type*} (β : ℕ → Ω → ℝ) {i n : ℕ}
    (hi1 : 1 ≤ i) (ω : Ω) :
    survivalProd (fun j ω ↦ β (timeRev n j) ω) i n ω =
      forwardSurvivalProd β (n - i) ω := by
  rw [survivalProd_def, forwardSurvivalProd_def]
  refine Finset.prod_bij (fun j _ ↦ n + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Ico] at hj₁ hj₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨n + 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Ico] at hj
    have hrev : timeRev n j = n + 1 - j := by
      dsimp [timeRev]
      exact ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim
    rw [hrev]

/-- Pointwise index-reversal identity (`main.tex:217-225`): replacing `(β_k, Z_k)` by
`(β_{n+1-k}, Z_{n+1-k})` transforms `∑_{i=1}^{n-1} Z_i ln(1 - ∏_{j=i+1}^n β_j)` into
`returnExponent β Z (n - 1)`. -/
theorem sum_log_survivalProd_timeRev {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.Icc 1 (n - 1),
      (Z (timeRev n i) ω : ℝ) *
        Real.log (1 - survivalProd (fun j ω ↦ β (timeRev n j) ω) i n ω)) =
    returnExponent β Z (n - 1) ω := by
  rw [returnExponent_def]
  refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hrev : timeRev n i = n - i + 1 := by
      dsimp [timeRev]
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hi.1, by omega⟩).elim]
      omega
    rw [hrev, survivalProd_timeRev β hi.1 ω]

/-- Pointwise index-reversal identity for the survival product
`∏_{i=1}^{n-1} (1 - ∏_{j=i+1}^n β_j)^{Z_i}` (`main.tex:212-225`). -/
theorem prod_one_sub_survivalProd_timeRev {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    (∏ i ∈ Finset.Icc 1 (n - 1),
      (1 - survivalProd (fun j ω ↦ β (timeRev n j) ω) i n ω) ^ (Z (timeRev n i) ω)) =
    ∏ i ∈ Finset.Icc 1 (n - 1),
      (1 - forwardSurvivalProd β i ω) ^ (Z (i + 1) ω) := by
  refine Finset.prod_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hrev : timeRev n i = n - i + 1 := by
      dsimp [timeRev]
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hi.1, by omega⟩).elim]
      omega
    rw [hrev, survivalProd_timeRev β hi.1 ω]

/-- Distributional time-reversal identity (`main.tex:215-225`): for an i.i.d. sequence
`(β_i, Z_i)`, `∑_{i=1}^{n-1} Z_i ln(1 - ∏_{j=i+1}^n β_j)` has the same distribution as
`returnExponent β Z (n - 1)`. -/
theorem identDistrib_sum_log_survivalProd_returnExponent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P) (n : ℕ) :
    IdentDistrib
      (fun ω ↦ ∑ i ∈ Finset.Icc 1 (n - 1),
        (Z i ω : ℝ) *
          Real.log (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω))
      (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z (n - 1)) P P := by
  have hid := identDistrib_seq_of_iIndepFun h_indep h_law (timeRev_injective n)
  let Φ : (ℕ → unitInterval × ℕ) → ℝ := fun u ↦
    ∑ i ∈ Finset.Icc 1 (n - 1),
      ((u i).2 : ℝ) *
        Real.log (1 - ∏ j ∈ Finset.Ico (i + 1) (n + 1), ((u j).1 : ℝ))
  have hΦ : Measurable Φ := by
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul ?_ ?_
    · exact (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_snd.comp (measurable_pi_apply i))
    · refine Real.measurable_log.comp (measurable_const.sub ?_)
      exact Finset.measurable_prod _ fun j _ ↦
        measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply j))
  have hcomp := hid.comp hΦ
  have h1 : Φ ∘ (fun ω i ↦ (β i ω, Z i ω)) =
      fun ω ↦ ∑ i ∈ Finset.Icc 1 (n - 1),
        (Z i ω : ℝ) * Real.log (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) := by
    funext ω
    simp only [Φ, Function.comp_apply, survivalProd_def]
  have h2 : Φ ∘ (fun ω i ↦ (β (timeRev n i) ω, Z (timeRev n i) ω)) =
      returnExponent (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) := by
    funext ω
    have hsum := sum_log_survivalProd_timeRev (fun j ω ↦ (β j ω : ℝ)) Z n ω
    simp only [survivalProd_def] at hsum
    simpa only [Φ, Function.comp_apply] using hsum
  rwa [h1, h2] at hcomp

/-! ### Conditional singleton evaluation at `{k₀}` (`main.tex:211-214`) -/

private lemma conv_apply_zero (μ₁ μ₂ : Measure ℕ) [SFinite μ₂] :
    (μ₁ ∗ μ₂) {0} = μ₁ {0} * μ₂ {0} := by
  rw [conv_apply_tsum, tsum_eq_single 0]
  · rw [tsum_eq_single 0]
    · simp [mul_comm]
    · intro y hy
      rw [Set.indicator_of_notMem (by simp [hy]), zero_mul]
  · intro x hx
    rw [tsum_eq_zero_iff.mpr fun y ↦ by
      rw [Set.indicator_of_notMem (by simp [hx]), zero_mul]]
    exact zero_mul _

private lemma conv_real_zero (μ₁ μ₂ : Measure ℕ) :
    (μ₁ ∗ μ₂).real {0} = μ₁.real {0} * μ₂.real {0} := by
  simp only [Measure.real, conv_apply_zero, ENNReal.toReal_mul]

private lemma finsetConv_real_zero (m : ℕ) (ν : ℕ → Measure ℕ) :
    (finsetConv m ν).real {0} = ∏ i ∈ Finset.Icc 1 m, (ν i).real {0} := by
  induction m with
  | zero => simp [Measure.real]
  | succ m ih =>
    rw [finsetConv_succ, conv_real_zero, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

private lemma binomial_one_right (z : ℕ) :
    binomial z 1 = Measure.dirac z := by
  refine measure_eq_of_pgf_eqOn fun s _ ↦ ?_
  rw [pgf_binomial]
  simp [pgf_def]

private lemma conv_dirac_apply_of_le (μ : Measure ℕ) {z k₀ : ℕ} (hk₀ : k₀ ≤ z) :
    (μ ∗ Measure.dirac z) {k₀} = ({k₀} : Set ℕ).indicator 1 z * μ {0} := by
  rw [conv_apply_tsum, tsum_eq_single 0]
  · rw [tsum_eq_single z]
    · simp
    · intro y hy
      simp [Measure.dirac_apply' _ (measurableSet_singleton y), Ne.symm hy]
  · intro x hx
    rw [tsum_eq_zero_iff.mpr fun y ↦ by
      by_cases hy : y = z
      · subst hy
        have hnot : x + y ∉ ({k₀} : Set ℕ) := by
          simp only [Set.mem_singleton_iff]
          omega
        rw [Set.indicator_of_notMem hnot, zero_mul]
      · simp [Measure.dirac_apply' _ (measurableSet_singleton y), Ne.symm hy]]
    exact zero_mul _

private lemma conv_dirac_real_of_le (μ : Measure ℕ)
    {z k₀ : ℕ} (hk₀ : k₀ ≤ z) :
    (μ ∗ Measure.dirac z).real {k₀} = ({k₀} : Set ℕ).indicator 1 z * μ.real {0} := by
  simp only [Measure.real, conv_dirac_apply_of_le μ hk₀, ENNReal.toReal_mul]
  by_cases hz : z = k₀ <;> simp [hz]

/-- Conditional representation probability at `{k₀}` (`main.tex:211-213`): when `1 ≤ n` and
`k₀ ≤ Z n ω`, `(condRepMeasure β Z n ω).real {k₀}` equals
`1_{Z_n(ω) = k₀} * ∏_{i=1}^{n-1} (1 - β_{i,n}(ω))^{Z_i(ω)}`. -/
theorem condRepMeasure_real_singleton_of_le {Ω : Type*}
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) {n k₀ : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hk₀ : k₀ ≤ Z n ω) :
    (condRepMeasure β Z n ω).real {k₀} =
      ({k₀} : Set ℕ).indicator 1 (Z n ω) *
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) ^ (Z i ω) := by
  rw [condRepMeasure_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]
  rw [Nat.add_comm 1 m] at hk₀ ⊢
  rw [finsetConv_succ, unitSurvivalProd_self, binomial_one_right,
    conv_dirac_real_of_le _ hk₀, finsetConv_real_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [binomial_real_zero, coe_unitSurvivalProd]

/-- Conditional representation probability from initial population `x₀` at `{k₀}` when
`1 ≤ n` and `k₀ ≤ Z n ω`. -/
theorem condRepMeasureFrom_real_singleton_of_le {Ω : Type*} (x₀ : ℕ)
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) {n k₀ : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hk₀ : k₀ ≤ Z n ω) :
    (condRepMeasureFrom x₀ β Z n ω).real {k₀} =
      (1 - forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) n ω) ^ x₀ *
        (condRepMeasure β Z n ω).real {k₀} := by
  rw [condRepMeasure_real_singleton_of_le β Z hn hk₀, condRepMeasureFrom_def, condRepMeasure_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]
  rw [Nat.add_comm 1 m] at hk₀ ⊢
  rw [finsetConv_succ, unitSurvivalProd_self, binomial_one_right,
    ← Measure.conv_assoc, conv_dirac_real_of_le _ hk₀, conv_real_zero, finsetConv_real_zero,
    binomial_real_zero, coe_unitForwardSurvivalProd]
  have hprod :
      (∏ i ∈ Finset.Icc 1 m, (binomial (Z i ω) (unitSurvivalProd β i (m + 1) ω)).real {0}) =
        ∏ i ∈ Finset.Icc 1 m,
          (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i (m + 1) ω) ^ (Z i ω) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [binomial_real_zero, coe_unitSurvivalProd]
  rw [hprod]
  ring

/-- Unconditional comparison between initial states `x₀` and `0` (`main.tex:231-234`):
when `1 ≤ n` and `Z_n ≥ k₀` a.s.,
`(((catastropheKernel ν) ^ n) x₀).real {k₀} ≤ (((catastropheKernel ν) ^ n) 0).real {k₀}`. -/
theorem catastropheKernel_pow_real_singleton_le_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (x₀ : ℕ) {n k₀ : ℕ} (hn : 1 ≤ n) (hZ_ge : ∀ᵐ ω ∂P, k₀ ≤ Z n ω) :
    (((catastropheKernel ν) ^ n) x₀).real {k₀} ≤
      (((catastropheKernel ν) ^ n) 0).real {k₀} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (h_law 0).isProbabilityMeasure_iff.mp ‹_›
  rw [Measure.real, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have hβ : ∀ j, AEMeasurable (β j) P :=
    fun j ↦ measurable_fst.comp_aemeasurable (h_law j).aemeasurable
  have hZ : ∀ j, AEMeasurable (Z j) P :=
    fun j ↦ measurable_snd.comp_aemeasurable (h_law j).aemeasurable
  rw [catastropheKernel_pow_eq_bind h_indep h_law x₀ n,
    catastropheKernel_pow_zero_eq_bind h_indep h_law n,
    Measure.bind_apply (measurableSet_singleton k₀)
      (aemeasurable_condRepMeasureFrom x₀ n (fun j _ ↦ hβ j) (fun j _ ↦ hZ j)),
    Measure.bind_apply (measurableSet_singleton k₀)
      (by
        have h0 := aemeasurable_condRepMeasureFrom 0 n (fun j _ ↦ hβ j) (fun j _ ↦ hZ j)
        rwa [funext (condRepMeasureFrom_zero_left β Z n)] at h0)]
  refine lintegral_mono_ae (hZ_ge.mono fun ω hω ↦ ?_)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
    ← Measure.real_def, ← Measure.real_def,
    condRepMeasureFrom_real_singleton_of_le x₀ β Z hn hω]
  have hpow_le : (1 - forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) n ω) ^ x₀ ≤ 1 := by
    rw [← coe_unitForwardSurvivalProd]
    exact pow_le_one₀ (by linarith [(unitForwardSurvivalProd β n ω).2.2])
      (by linarith [(unitForwardSurvivalProd β n ω).2.1])
  exact mul_le_of_le_one_left measureReal_nonneg hpow_le

private lemma forwardSurvivalProd_lt_one_of_lt_one {Ω : Type*}
    (β : ℕ → Ω → unitInterval) {i : ℕ} (hi : 1 ≤ i) {ω : Ω} (hβ1 : (β 1 ω : ℝ) < 1) :
    forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction m with
  | zero =>
    rw [add_zero, forwardSurvivalProd_def, Finset.Icc_self, Finset.prod_singleton]
    exact hβ1
  | succ m ih =>
    rw [← add_assoc, forwardSurvivalProd_succ]
    have h2 : (β (1 + m + 1) ω : ℝ) ≤ 1 := (β (1 + m + 1) ω).2.2
    have h0 : 0 ≤ forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) (1 + m) ω := by
      rw [← coe_unitForwardSurvivalProd]
      exact (unitForwardSurvivalProd β (1 + m) ω).2.1
    nlinarith

private lemma prod_one_sub_forwardSurvivalProd_eq_exp_returnExponent {Ω : Type*}
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (m : ℕ) {ω : Ω} (hβ1 : (β 1 ω : ℝ) < 1) :
    (∏ i ∈ Finset.Icc 1 m,
      (1 - forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω) ^ (Z (i + 1) ω)) =
    Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z m ω) := by
  rw [returnExponent_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hlt : forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω < 1 :=
    forwardSurvivalProd_lt_one_of_lt_one β hi1 hβ1
  have hpos : 0 < 1 - forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω := sub_pos.mpr hlt
  rw [Real.exp_nat_mul, Real.exp_log hpos]

private lemma returnExponent_nonpos {Ω : Type*}
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) :
    returnExponent (fun j ω ↦ (β j ω : ℝ)) Z m ω ≤ 0 := by
  rw [returnExponent_def]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
  have h0 : 0 ≤ forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω := by
    rw [← coe_unitForwardSurvivalProd]
    exact (unitForwardSurvivalProd β i ω).2.1
  have h1 : forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω ≤ 1 := by
    rw [← coe_unitForwardSurvivalProd]
    exact (unitForwardSurvivalProd β i ω).2.2
  by_cases hlt : forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω = 1
  · rw [hlt, sub_self, Real.log_zero]
  · exact Real.log_nonpos (by linarith) (by linarith)

private lemma integrable_exp_returnExponent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (hβ : ∀ j, AEMeasurable (β j) P) (hZ : ∀ j, AEMeasurable (Z j) P) (m : ℕ) :
    Integrable (fun ω ↦ Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z m ω)) P := by
  let G : (ℕ → unitInterval) × (ℕ → ℕ) → ℝ := fun p ↦
    Real.exp (∑ i ∈ Finset.Icc 1 m,
      (p.2 (i + 1) : ℝ) * Real.log (1 - ∏ j ∈ Finset.Icc 1 i, (p.1 j : ℝ)))
  have hG : Measurable G := by
    refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
    refine Measurable.mul
      ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_pi_apply (i + 1)).comp measurable_snd)) ?_
    refine Real.measurable_log.comp (measurable_const.sub ?_)
    exact Finset.measurable_prod _ fun j _ ↦
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst)
  have hmeas : AEMeasurable
      (fun ω ↦ Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z m ω)) P := by
    have hcomp := hG.comp_aemeasurable
      ((aemeasurable_pi_iff.mpr hβ).prodMk (aemeasurable_pi_iff.mpr hZ))
    have heq : G ∘ (fun ω ↦ (fun j ↦ β j ω, fun j ↦ Z j ω)) =
        fun ω ↦ Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z m ω) := by
      funext ω
      simp only [G, Function.comp_apply, returnExponent_def, forwardSurvivalProd_def]
    rwa [heq] at hcomp
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact returnExponent_nonpos β Z m ω

private lemma aemeasurable_pair_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P) :
    (∀ j, AEMeasurable (β j) P) ∧ (∀ j, AEMeasurable (Z j) P) :=
  ⟨fun j ↦ measurable_fst.comp_aemeasurable (h_law j).aemeasurable,
   fun j ↦ measurable_snd.comp_aemeasurable (h_law j).aemeasurable⟩

/-- Integral representation of `(((catastropheKernel ν) ^ n) 0).real {k₀}` after time reversal
(`main.tex:211-225`). -/
theorem catastropheKernel_pow_zero_real_singleton_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    {n k₀ : ℕ} (hn : 1 ≤ n) (hZ_ge : ∀ᵐ ω ∂P, k₀ ≤ Z n ω)
    (hβ1 : ∀ᵐ ω ∂P, (β 1 ω : ℝ) < 1) :
    (((catastropheKernel ν) ^ n) 0).real {k₀} =
      ∫ ω, ({k₀} : Set ℕ).indicator 1 (Z 1 ω) *
        Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) ω) ∂P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hβ, hZ⟩ := aemeasurable_pair_of_hasLaw h_law
  have hMn : AEMeasurable (condRepMeasure β Z n) P := by
    have h0 := aemeasurable_condRepMeasureFrom 0 n (fun j _ ↦ hβ j) (fun j _ ↦ hZ j)
    rwa [funext (condRepMeasureFrom_zero_left β Z n)] at h0
  rw [catastropheKernel_pow_zero_eq_bind h_indep h_law n,
    Measure.bind_apply_real hMn (measurableSet_singleton k₀)
      (Filter.Eventually.of_forall fun _ ↦ measure_ne_top _ _)]
  have hae : ∀ᵐ ω ∂P, (condRepMeasure β Z n ω).real {k₀} =
      ({k₀} : Set ℕ).indicator 1 (Z n ω) *
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) ^ (Z i ω) :=
    hZ_ge.mono fun ω hω ↦ condRepMeasure_real_singleton_of_le β Z hn hω
  rw [integral_congr_ae hae]
  have hid := identDistrib_seq_of_iIndepFun h_indep h_law (timeRev_injective n)
  let Ψ : (ℕ → unitInterval × ℕ) → ℝ := fun u ↦
    ({k₀} : Set ℕ).indicator 1 (u n).2 *
      ∏ i ∈ Finset.Icc 1 (n - 1),
        (1 - ∏ j ∈ Finset.Ico (i + 1) (n + 1), ((u j).1 : ℝ)) ^ (u i).2
  have hpow : Measurable (fun p : ℕ × ℝ ↦ p.2 ^ p.1) :=
    measurable_from_prod_countable_right fun m ↦ measurable_id.pow_const m
  have hΨ : Measurable Ψ := by
    refine Measurable.mul ?_ (Finset.measurable_prod _ fun i _ ↦ ?_)
    · exact (measurable_const.indicator (measurableSet_singleton k₀)).comp
        (measurable_snd.comp (measurable_pi_apply n))
    · refine hpow.comp ((measurable_snd.comp (measurable_pi_apply i)).prodMk
        (measurable_const.sub (Finset.measurable_prod _ fun j _ ↦
          measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply j)))))
  have hrev_n : timeRev n n = 1 := by
    dsimp [timeRev]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hn, le_rfl⟩).elim]
    omega
  have hcomp := (hid.comp hΨ).integral_eq
  have h1 : (fun ω ↦ ({k₀} : Set ℕ).indicator 1 (Z n ω) *
      ∏ i ∈ Finset.Icc 1 (n - 1),
        (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) ^ (Z i ω)) =
      Ψ ∘ (fun ω i ↦ (β i ω, Z i ω)) := by
    funext ω
    simp only [Ψ, Function.comp_apply, survivalProd_def]
  have h2 : Ψ ∘ (fun ω i ↦ (β (timeRev n i) ω, Z (timeRev n i) ω)) =
      fun ω ↦ ({k₀} : Set ℕ).indicator 1 (Z 1 ω) *
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (1 - forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω) ^ (Z (i + 1) ω) := by
    funext ω
    have hprod := prod_one_sub_survivalProd_timeRev (fun j ω ↦ (β j ω : ℝ)) Z n ω
    simp only [survivalProd_def] at hprod
    simp only [Ψ, Function.comp_apply, hrev_n, hprod]
  rw [← h1, h2] at hcomp
  rw [hcomp]
  refine integral_congr_ae (hβ1.mono fun ω hω ↦ ?_)
  dsimp only
  rw [prod_one_sub_forwardSurvivalProd_eq_exp_returnExponent β Z (n - 1) hω]

/-- Unconditional upper bound of Equation (4) (`\label{eq:I}`, `main.tex:231-234`):
when `1 ≤ n`, `Z_n ≥ k₀` a.s., and `β_1 < 1` a.s.,
`(((catastropheKernel ν) ^ n) 0).real {k₀} ≤ returnIntegral P β Z (n - 1)`. -/
theorem catastropheKernel_pow_zero_real_singleton_le_returnIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    {n k₀ : ℕ} (hn : 1 ≤ n) (hZ_ge : ∀ᵐ ω ∂P, k₀ ≤ Z n ω)
    (hβ1 : ∀ᵐ ω ∂P, (β 1 ω : ℝ) < 1) :
    (((catastropheKernel ν) ^ n) 0).real {k₀} ≤
      returnIntegral P (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) := by
  obtain ⟨hβ, hZ⟩ := aemeasurable_pair_of_hasLaw h_law
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rw [catastropheKernel_pow_zero_real_singleton_eq_integral h_indep h_law hn hZ_ge hβ1,
    returnIntegral_def]
  have hint_rhs := integrable_exp_returnExponent hβ hZ (n - 1)
  have hint_lhs : Integrable (fun ω ↦ ({k₀} : Set ℕ).indicator (1 : ℕ → ℝ) (Z 1 ω) *
      Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) ω)) P := by
    have hm1 : AEMeasurable (fun ω ↦ ({k₀} : Set ℕ).indicator (1 : ℕ → ℝ) (Z 1 ω)) P :=
      (measurable_const.indicator (measurableSet_singleton k₀)).comp_aemeasurable (hZ 1)
    refine Integrable.of_bound (hm1.aestronglyMeasurable.mul hint_rhs.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hexp_le : Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (returnExponent_nonpos β Z (n - 1) ω)
    by_cases h : Z 1 ω = k₀
    · simp [h, abs_of_pos (Real.exp_pos _), hexp_le]
    · simp [h]
  refine integral_mono hint_lhs hint_rhs fun ω ↦ ?_
  by_cases h : Z 1 ω = k₀
  · simp [h]
  · simp [h, le_of_lt (Real.exp_pos _)]

/-- **Equation (4)** (`\label{eq:I}`, `main.tex:231-234`): under `Hypothesis1`, when `1 ≤ n`,
`Z_n ≥ k₀` a.s., and `β_1 < 1` a.s.,
`(((catastropheKernel ν) ^ n) 0).real {k₀} =
  P.real {ω | Z 1 ω = k₀} * returnIntegral P β Z (n - 1)`. -/
theorem catastropheKernel_pow_zero_real_singleton_eq_mul_returnIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (h_hyp1 : Hypothesis1 P (fun j ω ↦ (β j ω : ℝ)) Z)
    {n k₀ : ℕ} (hn : 1 ≤ n) (hZ_ge : ∀ᵐ ω ∂P, k₀ ≤ Z n ω)
    (hβ1 : ∀ᵐ ω ∂P, (β 1 ω : ℝ) < 1) :
    (((catastropheKernel ν) ^ n) 0).real {k₀} =
      P.real {ω | Z 1 ω = k₀} * returnIntegral P (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨_, hZ⟩ := aemeasurable_pair_of_hasLaw h_law
  rw [catastropheKernel_pow_zero_real_singleton_eq_integral h_indep h_law hn hZ_ge hβ1,
    returnIntegral_def]
  have hid := identDistrib_pair_seq_of_hypothesis1 h_indep h_law h_hyp1
    Nat.succ_injective Function.injective_id
  let F₂ : (ℕ → unitInterval) × (ℕ → ℕ) → ℝ := fun p ↦
    Real.exp (∑ i ∈ Finset.Icc 1 (n - 1),
      (p.2 (i + 1) : ℝ) * Real.log (1 - ∏ j ∈ Finset.Icc 1 i, (p.1 j : ℝ)))
  let F₁ : (ℕ → unitInterval) × (ℕ → ℕ) → ℝ := fun p ↦
    ({k₀} : Set ℕ).indicator (1 : ℕ → ℝ) (p.2 1)
  have hF₁ : Measurable F₁ :=
    (measurable_const.indicator (measurableSet_singleton k₀)).comp
      ((measurable_pi_apply 1).comp measurable_snd)
  have hF₂ : Measurable F₂ := by
    refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
    refine Measurable.mul
      ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_pi_apply (i + 1)).comp measurable_snd)) ?_
    refine Real.measurable_log.comp (measurable_const.sub ?_)
    exact Finset.measurable_prod _ fun j _ ↦
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst)
  have hshift_prod :
      (∫ ω, ({k₀} : Set ℕ).indicator 1 (Z 1 ω) *
        Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) ω) ∂P) =
      ∫ ω, ({k₀} : Set ℕ).indicator 1 (Z 1 ω) *
        Real.exp (returnExponent (fun j ω ↦ (β (j + 1) ω : ℝ)) Z (n - 1) ω) ∂P := by
    simpa [F₁, F₂, Function.comp_apply, returnExponent_def, forwardSurvivalProd_def] using
      (hid.comp (hF₁.mul hF₂)).integral_eq
  have hshift_rhs :
      (∫ ω, Real.exp (returnExponent (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) ω) ∂P) =
      ∫ ω, Real.exp (returnExponent (fun j ω ↦ (β (j + 1) ω : ℝ)) Z (n - 1) ω) ∂P := by
    simpa [F₂, Function.comp_apply, returnExponent_def, forwardSurvivalProd_def] using
      (hid.comp hF₂).integral_eq
  rw [hshift_prod, hshift_rhs]
  let U1 : Ω → (({1} : Finset ℕ) → unitInterval × ℕ) := fun ω i ↦ (β i.val ω, Z i.val ω)
  let U2 : Ω → (Finset.Icc 2 n → unitInterval × ℕ) := fun ω i ↦ (β i.val ω, Z i.val ω)
  have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 n) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_Icc]
    omega
  have hU12 : IndepFun U1 U2 P :=
    h_indep.indepFun_finset₀ _ _ hdisj (fun i ↦ (h_law i).aemeasurable)
  let ψ1 : (({1} : Finset ℕ) → unitInterval × ℕ) → ℝ := fun u ↦
    ({k₀} : Set ℕ).indicator (1 : ℕ → ℝ) (u ⟨1, Finset.mem_singleton_self 1⟩).2
  let ψ2 : (Finset.Icc 2 n → unitInterval × ℕ) → ℝ := fun u ↦
    Real.exp (∑ i ∈ Finset.Icc 1 (n - 1),
      ((if h : i + 1 ∈ Finset.Icc 2 n then (u ⟨i + 1, h⟩).2 else 0 : ℕ) : ℝ) *
        Real.log (1 - ∏ j ∈ Finset.Icc 1 i,
          (if hj : j + 1 ∈ Finset.Icc 2 n then ((u ⟨j + 1, hj⟩).1 : ℝ) else 0)))
  have hψ1 : Measurable ψ1 :=
    (measurable_const.indicator (measurableSet_singleton k₀)).comp
      (measurable_snd.comp
        (measurable_pi_apply (⟨1, Finset.mem_singleton_self 1⟩ : ({1} : Finset ℕ))))
  have hψ2 : Measurable ψ2 := by
    refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i hi ↦ ?_)
    have hi2 : i + 1 ∈ Finset.Icc 2 n := by
      rw [Finset.mem_Icc] at hi ⊢
      omega
    refine Measurable.mul ?_ ?_
    · have heq_i : (fun u : Finset.Icc 2 n → unitInterval × ℕ ↦
          ((if h : i + 1 ∈ Finset.Icc 2 n then (u ⟨i + 1, h⟩).2 else 0 : ℕ) : ℝ)) =
          fun u ↦ ((u ⟨i + 1, hi2⟩).2 : ℝ) := by
        funext u
        split_ifs
        rfl
      rw [heq_i]
      exact (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_snd.comp
          (measurable_pi_apply (⟨i + 1, hi2⟩ : Finset.Icc 2 n)))
    · refine Real.measurable_log.comp (measurable_const.sub ?_)
      refine Finset.measurable_prod _ fun j hj ↦ ?_
      have hj2 : j + 1 ∈ Finset.Icc 2 n := by
        rw [Finset.mem_Icc] at hi hj ⊢
        omega
      have heq_j : (fun u : Finset.Icc 2 n → unitInterval × ℕ ↦
          (if h : j + 1 ∈ Finset.Icc 2 n then ((u ⟨j + 1, h⟩).1 : ℝ) else 0)) =
          fun u ↦ ((u ⟨j + 1, hj2⟩).1 : ℝ) := by
        funext u
        split_ifs
        rfl
      rw [heq_j]
      exact measurable_subtype_coe.comp
        (measurable_fst.comp
          (measurable_pi_apply (⟨j + 1, hj2⟩ : Finset.Icc 2 n)))
  have hψ1_eq : (fun ω ↦ ({k₀} : Set ℕ).indicator (1 : ℕ → ℝ) (Z 1 ω)) = ψ1 ∘ U1 := rfl
  have hψ2_eq : (fun ω ↦ Real.exp
      (returnExponent (fun j ω ↦ (β (j + 1) ω : ℝ)) Z (n - 1) ω)) = ψ2 ∘ U2 := by
    funext ω
    dsimp [ψ2, U2]
    rw [returnExponent_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i + 1 ∈ Finset.Icc 2 n := by
      rw [Finset.mem_Icc] at hi ⊢
      omega
    congr 1
    · congr 1
      exact (ite_eq_left_iff.mpr fun h ↦ (h hi2).elim).symm
    · congr 1
      rw [forwardSurvivalProd_def]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj2 : j + 1 ∈ Finset.Icc 2 n := by
        rw [Finset.mem_Icc] at hi hj ⊢
        omega
      exact (ite_eq_left_iff.mpr fun h ↦ (h hj2).elim).symm
  have hU1_m : AEMeasurable U1 P :=
    aemeasurable_pi_iff.mpr fun i ↦ (h_law i.val).aemeasurable
  have hU2_m : AEMeasurable U2 P :=
    aemeasurable_pi_iff.mpr fun i ↦ (h_law i.val).aemeasurable
  have hind_ψ : IndepFun
      (fun ω ↦ ({k₀} : Set ℕ).indicator (1 : ℕ → ℝ) (Z 1 ω))
      (fun ω ↦ Real.exp (returnExponent (fun j ω ↦ (β (j + 1) ω : ℝ)) Z (n - 1) ω)) P := by
    rw [hψ1_eq, hψ2_eq]
    exact hU12.comp hψ1 hψ2
  have hψ1_aem : AEStronglyMeasurable
      (fun ω ↦ ({k₀} : Set ℕ).indicator (1 : ℕ → ℝ) (Z 1 ω)) P := by
    rw [hψ1_eq]
    exact (hψ1.comp_aemeasurable hU1_m).aestronglyMeasurable
  have hψ2_aem : AEStronglyMeasurable
      (fun ω ↦ Real.exp (returnExponent (fun j ω ↦ (β (j + 1) ω : ℝ)) Z (n - 1) ω)) P := by
    rw [hψ2_eq]
    exact (hψ2.comp_aemeasurable hU2_m).aestronglyMeasurable
  rw [hind_ψ.integral_fun_mul_eq_mul_integral hψ1_aem hψ2_aem]
  congr 1
  have hind_set : (fun ω ↦ ({k₀} : Set ℕ).indicator (1 : ℕ → ℝ) (Z 1 ω)) =
      {ω | Z 1 ω = k₀}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases h : Z 1 ω = k₀ <;> simp [h]
  rw [hind_set]
  have h_ind_int := integral_indicator_const (μ := P) (1 : ℝ)
    ((measurableSet_singleton k₀).preimage (hZ 1).measurable_mk)
  rw [integral_congr_ae
    (((hZ 1).ae_eq_mk).mono fun ω hω ↦ by
      change ({ω | Z 1 ω = k₀}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        (((hZ 1).mk (Z 1) ⁻¹' {k₀}).indicator (fun _ ↦ (1 : ℝ)) ω)
      by_cases h : Z 1 ω = k₀ <;> simp [h, ← hω]),
    h_ind_int, smul_eq_mul, mul_one]
  exact measureReal_congr
    (((hZ 1).ae_eq_mk).mono fun ω hω ↦ by simp [hω])

/-- Specialization of **Equation (4)** (`\label{eq:I}`, `main.tex:231-234`) to `k₀ = 1`:
`P(X_n = 1) = p_1 * I_{n-1}`. -/
theorem catastropheKernel_pow_zero_real_one_eq_mul_returnIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (h_hyp1 : Hypothesis1 P (fun j ω ↦ (β j ω : ℝ)) Z)
    {n : ℕ} (hn : 1 ≤ n) (hZ_ge : ∀ᵐ ω ∂P, 1 ≤ Z n ω)
    (hβ1 : ∀ᵐ ω ∂P, (β 1 ω : ℝ) < 1) :
    (((catastropheKernel ν) ^ n) 0).real {1} =
      P.real {ω | Z 1 ω = 1} * returnIntegral P (fun j ω ↦ (β j ω : ℝ)) Z (n - 1) :=
  catastropheKernel_pow_zero_real_singleton_eq_mul_returnIntegral
    h_indep h_law h_hyp1 hn hZ_ge hβ1

private lemma ofReal_one_sub_pow_mul_catastropheStepMeasure_zero_le
    (x₀ : ℕ) (q : unitInterval × ℕ) (s : Set ℕ) :
    ENNReal.ofReal ((1 - (q.1 : ℝ)) ^ x₀) * catastropheStepMeasure 0 q s ≤
      catastropheStepMeasure x₀ q s := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  rw [catastropheStepMeasure_zero, Measure.dirac_apply' _ hs]
  by_cases hq : q.2 ∈ s
  · rw [Set.indicator_of_mem hq, Pi.one_apply, mul_one,
      catastropheStepMeasure_def, Measure.map_apply (by fun_prop) hs]
    have h0 : ENNReal.ofReal ((1 - (q.1 : ℝ)) ^ x₀) = binomial x₀ q.1 {0} := by
      rw [binomial_singleton]
      simp
    rw [h0]
    refine measure_mono ?_
    rw [Set.singleton_subset_iff, Set.mem_preimage, zero_add]
    exact hq
  · rw [Set.indicator_of_notMem hq, mul_zero]
    exact zero_le

/-- Under `Hypothesis1`, for `1 ≤ n` and any initial state `x₀` and target state `k₀`:
`E[(1 - β_1)^{x₀}] * (((catastropheKernel ν) ^ n) 0).real {k₀} ≤
  (((catastropheKernel ν) ^ n) x₀).real {k₀}`. -/
theorem mul_catastropheKernel_pow_zero_real_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (h_hyp1 : Hypothesis1 P (fun j ω ↦ (β j ω : ℝ)) Z)
    (x₀ k₀ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, (1 - (β 1 ω : ℝ)) ^ x₀ ∂P) * (((catastropheKernel ν) ^ n) 0).real {k₀} ≤
      (((catastropheKernel ν) ^ n) x₀).real {k₀} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (h_law 0).isProbabilityMeasure_iff.mp ‹_›
  have hβ1 : AEMeasurable (fun ω ↦ (β 1 ω : ℝ)) P :=
    measurable_subtype_coe.comp_aemeasurable
      (measurable_fst.comp_aemeasurable (h_law 1).aemeasurable)
  have hZ1 : AEMeasurable (Z 1) P :=
    measurable_snd.comp_aemeasurable (h_law 1).aemeasurable
  have hind1 : IndepFun (fun ω ↦ (β 1 ω : ℝ)) (Z 1) P :=
    ((hypothesis1_iff P (fun j ω ↦ (β j ω : ℝ)) Z).mp h_hyp1).comp
      (measurable_pi_apply 1) (measurable_pi_apply 1)
  have hstep1 : ∀ s : Set ℕ,
      (∫⁻ ω, ENNReal.ofReal ((1 - (β 1 ω : ℝ)) ^ x₀) ∂P) * catastropheKernel ν 0 s ≤
        catastropheKernel ν x₀ s := by
    intro s
    have hs : MeasurableSet s := MeasurableSet.of_discrete
    have hsm_x₀ : Measurable (fun q : unitInterval × ℕ ↦ catastropheStepMeasure x₀ q s) :=
      (Measure.measurable_coe hs).comp (measurable_catastropheStepMeasure x₀)
    have hsm_0 : Measurable (fun q : unitInterval × ℕ ↦ catastropheStepMeasure 0 q s) :=
      (Measure.measurable_coe hs).comp (measurable_catastropheStepMeasure 0)
    rw [catastropheKernel_apply, catastropheKernel_apply, ← (h_law 1).map_eq,
      lintegral_map' hsm_0.aemeasurable (h_law 1).aemeasurable,
      lintegral_map' hsm_x₀.aemeasurable (h_law 1).aemeasurable]
    let φβ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 - x) ^ x₀)
    let φz : ℕ → ℝ≥0∞ := fun z ↦ Measure.dirac z s
    have hφβ : Measurable φβ := by fun_prop
    have hφz : Measurable φz := Measurable.of_discrete
    have h0_eq : (fun ω ↦ catastropheStepMeasure 0 (β 1 ω, Z 1 ω) s) =
        fun ω ↦ φz (Z 1 ω) := by
      funext ω
      simp [φz, catastropheStepMeasure_zero]
    have h_ind_prod :
        ∫⁻ ω, φβ (β 1 ω : ℝ) * φz (Z 1 ω) ∂P =
          (∫⁻ ω, φβ (β 1 ω : ℝ) ∂P) * ∫⁻ ω, φz (Z 1 ω) ∂P :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        (hφβ.comp_aemeasurable hβ1) (hφz.comp_aemeasurable hZ1) (hind1.comp hφβ hφz)
    rw [h0_eq]
    change (∫⁻ ω, φβ (β 1 ω : ℝ) ∂P) * ∫⁻ ω, φz (Z 1 ω) ∂P ≤ _
    rw [← h_ind_prod]
    refine lintegral_mono fun ω ↦ ?_
    have h0_ω : φz (Z 1 ω) = catastropheStepMeasure 0 (β 1 ω, Z 1 ω) s := by
      simp [φz, catastropheStepMeasure_zero]
    rw [h0_ω]
    exact ofReal_one_sub_pow_mul_catastropheStepMeasure_zero_le x₀ (β 1 ω, Z 1 ω) s
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpow_le :
      (∫⁻ ω, ENNReal.ofReal ((1 - (β 1 ω : ℝ)) ^ x₀) ∂P) *
        (((catastropheKernel ν) ^ (1 + m)) 0 {k₀}) ≤
      ((catastropheKernel ν) ^ (1 + m)) x₀ {k₀} := by
    rw [Nat.add_comm 1 m, Kernel.pow_add, pow_one, Kernel.comp_apply, Kernel.comp_apply,
      Measure.bind_apply (measurableSet_singleton k₀) (Kernel.aemeasurable _),
      Measure.bind_apply (measurableSet_singleton k₀) (Kernel.aemeasurable _),
      ← smul_eq_mul, ← lintegral_smul_measure]
    exact MeasureTheory.lintegral_mono' (Measure.le_iff'.mpr hstep1) le_rfl
  have hint_pow : Integrable (fun ω ↦ (1 - (β 1 ω : ℝ)) ^ x₀) P := by
    refine Integrable.of_bound
      ((((measurable_const.sub measurable_id).pow_const x₀).comp_aemeasurable
        hβ1).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h0 : 0 ≤ 1 - (β 1 ω : ℝ) := sub_nonneg.mpr (β 1 ω).2.2
    have h1 : 1 - (β 1 ω : ℝ) ≤ 1 := by linarith [(β 1 ω).2.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 x₀)]
    exact pow_le_one₀ h0 h1
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (1 - (β 1 ω : ℝ)) ^ x₀ :=
    Filter.Eventually.of_forall fun ω ↦ pow_nonneg (sub_nonneg.mpr (β 1 ω).2.2) x₀
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint_pow.aestronglyMeasurable,
    Measure.real, Measure.real, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (measure_ne_top _ _) hpow_le

/-! ### Recurrence and transience criteria via `returnIntegral` (`main.tex:207-208`) -/

/-- Recurrence criterion bridge — transience (`main.tex:207-208`): if `Z_n ≥ k₀` a.s. for all
`n ≥ 1`, `β_1 < 1` a.s., and `∑_n returnIntegral P β Z n < ∞`, then `k₀` is transient for
`catastropheKernel ν`. -/
theorem isTransient_catastropheKernel_of_summable_returnIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    {k₀ : ℕ} (hZ_ge : ∀ n ≥ 1, ∀ᵐ ω ∂P, k₀ ≤ Z n ω)
    (hβ1 : ∀ᵐ ω ∂P, (β 1 ω : ℝ) < 1)
    (hsum : Summable (fun n ↦ returnIntegral P (fun j ω ↦ (β j ω : ℝ)) Z n)) :
    (catastropheKernel ν).IsTransient k₀ := by
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top]
  have hcoe : (fun n : ℕ ↦ ((catastropheKernel ν) ^ n) k₀ {k₀}) =
      fun n : ℕ ↦ ((((catastropheKernel ν) ^ n) k₀ {k₀}).toNNReal : ℝ≥0∞) := by
    funext n
    exact (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm
  rw [hcoe, ENNReal.tsum_coe_eq_top_iff_not_summable_coe, not_not]
  change Summable (fun n : ℕ ↦ (((catastropheKernel ν) ^ n) k₀).real {k₀})
  rw [← summable_nat_add_iff 1]
  refine hsum.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have h1 := catastropheKernel_pow_real_singleton_le_zero h_indep h_law k₀
    (n := n + 1) (by omega) (hZ_ge (n + 1) (by omega))
  have h2 := catastropheKernel_pow_zero_real_singleton_le_returnIntegral h_indep h_law
    (n := n + 1) (by omega) (hZ_ge (n + 1) (by omega)) hβ1
  simpa using h1.trans h2

/-- Recurrence criterion bridge — transience of all states `x ≥ k₀` (`main.tex:207-208`). -/
theorem isTransient_catastropheKernel_of_ge_of_summable_returnIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    (hZ_ge : ∀ n ≥ 1, ∀ᵐ ω ∂P, k₀ ≤ Z n ω)
    (hβ1 : ∀ᵐ ω ∂P, (β 1 ω : ℝ) < 1)
    (hsum : Summable (fun n ↦ returnIntegral P (fun j ω ↦ (β j ω : ℝ)) Z n))
    {x : ℕ} (hx : k₀ ≤ x) :
    (catastropheKernel ν).IsTransient x :=
  (isTransient_catastropheKernel_iff_base hk₀ hν hx).mpr
    (isTransient_catastropheKernel_of_summable_returnIntegral h_indep h_law hZ_ge hβ1 hsum)

/-- Recurrence criterion bridge — recurrence (`main.tex:207-208`): under `Hypothesis1`, if
`Z_n ≥ k₀` a.s. for all `n ≥ 1`, `β_1 < 1` a.s., `P(Z_1 = k₀) > 0`, and
`∑_n returnIntegral P β Z n = ∞`, then `k₀` is recurrent for `catastropheKernel ν`. -/
theorem isRecurrent_catastropheKernel_of_not_summable_returnIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (h_hyp1 : Hypothesis1 P (fun j ω ↦ (β j ω : ℝ)) Z)
    {k₀ : ℕ} (hZ_ge : ∀ n ≥ 1, ∀ᵐ ω ∂P, k₀ ≤ Z n ω)
    (hβ1 : ∀ᵐ ω ∂P, (β 1 ω : ℝ) < 1)
    (hZk₀_pos : 0 < P.real {ω | Z 1 ω = k₀})
    (hnot_sum : ¬ Summable (fun n ↦ returnIntegral P (fun j ω ↦ (β j ω : ℝ)) Z n)) :
    (catastropheKernel ν).IsRecurrent k₀ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rw [Kernel.isRecurrent_iff_tsum_eq_top]
  have hcoe : (fun n : ℕ ↦ ((catastropheKernel ν) ^ n) k₀ {k₀}) =
      fun n : ℕ ↦ ((((catastropheKernel ν) ^ n) k₀ {k₀}).toNNReal : ℝ≥0∞) := by
    funext n
    exact (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm
  rw [hcoe, ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
  change ¬ Summable (fun n : ℕ ↦ (((catastropheKernel ν) ^ n) k₀).real {k₀})
  rw [← summable_nat_add_iff 1]
  intro hsum
  apply hnot_sum
  have hβ1_meas : AEMeasurable (fun ω ↦ (β 1 ω : ℝ)) P :=
    measurable_subtype_coe.comp_aemeasurable
      (measurable_fst.comp_aemeasurable (h_law 1).aemeasurable)
  have hint_pow : Integrable (fun ω ↦ (1 - (β 1 ω : ℝ)) ^ k₀) P := by
    refine Integrable.of_bound
      ((((measurable_const.sub measurable_id).pow_const k₀).comp_aemeasurable
        hβ1_meas).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h0 : 0 ≤ 1 - (β 1 ω : ℝ) := sub_nonneg.mpr (β 1 ω).2.2
    have h1 : 1 - (β 1 ω : ℝ) ≤ 1 := by linarith [(β 1 ω).2.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k₀)]
    exact pow_le_one₀ h0 h1
  have hpow_pos : 0 < ∫ ω, (1 - (β 1 ω : ℝ)) ^ k₀ ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (sub_nonneg.mpr (β 1 ω).2.2) k₀) hint_pow]
    have hae_supp : ∀ᵐ ω ∂P, ω ∈ Function.support (fun ω ↦ (1 - (β 1 ω : ℝ)) ^ k₀) := by
      refine hβ1.mono fun ω hω ↦ ?_
      simp only [Function.mem_support, ne_eq]
      exact ne_of_gt (pow_pos (sub_pos.mpr hω) k₀)
    have hcongr : P (Function.support fun ω ↦ (1 - (β 1 ω : ℝ)) ^ k₀) = P Set.univ :=
      measure_congr (ae_eq_univ.mpr hae_supp)
    rw [hcongr, measure_univ]
    exact zero_lt_one
  set c : ℝ := (∫ ω, (1 - (β 1 ω : ℝ)) ^ k₀ ∂P) * P.real {ω | Z 1 ω = k₀}
  have hc : 0 < c := mul_pos hpow_pos hZk₀_pos
  have hsum_c : Summable (fun n ↦ c * returnIntegral P (fun j ω ↦ (β j ω : ℝ)) Z n) := by
    refine hsum.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · refine mul_nonneg (le_of_lt hc) ?_
      rw [returnIntegral_def]
      exact integral_nonneg fun _ ↦ le_of_lt (Real.exp_pos _)
    · have hlow := mul_catastropheKernel_pow_zero_real_le h_indep h_law h_hyp1 k₀ k₀
        (n := n + 1) (by omega)
      have heq := catastropheKernel_pow_zero_real_singleton_eq_mul_returnIntegral
        h_indep h_law h_hyp1 (n := n + 1) (by omega) (hZ_ge (n + 1) (by omega)) hβ1
      simp only [Nat.add_sub_cancel] at heq
      rw [heq, ← mul_assoc] at hlow
      exact hlow
  exact (summable_mul_left_iff hc.ne').mp hsum_c

/-- Recurrence criterion bridge — recurrence of all states `x ≥ k₀` (`main.tex:207-208`). -/
theorem isRecurrent_catastropheKernel_of_ge_of_not_summable_returnIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (h_hyp1 : Hypothesis1 P (fun j ω ↦ (β j ω : ℝ)) Z)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    (hZ_ge : ∀ n ≥ 1, ∀ᵐ ω ∂P, k₀ ≤ Z n ω)
    (hβ1 : ∀ᵐ ω ∂P, (β 1 ω : ℝ) < 1)
    (hZk₀_pos : 0 < P.real {ω | Z 1 ω = k₀})
    (hnot_sum : ¬ Summable (fun n ↦ returnIntegral P (fun j ω ↦ (β j ω : ℝ)) Z n))
    {x : ℕ} (hx : k₀ ≤ x) :
    (catastropheKernel ν).IsRecurrent x :=
  (isRecurrent_catastropheKernel_iff_base hk₀ hν hx).mpr
    (isRecurrent_catastropheKernel_of_not_summable_returnIntegral
      h_indep h_law h_hyp1 hZ_ge hβ1 hZk₀_pos hnot_sum)

end Papers.arxiv_2211_14193
