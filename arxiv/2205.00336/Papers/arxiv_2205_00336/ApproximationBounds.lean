module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00336.Defs
public import Papers.arxiv_2205_00336.OracleAndRisk

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2205_00336.MaximalAndMoments
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Conditional and Unconditional Approximation-Error Expectation Bounds

Formalizes Lemma `\ref{lemma-approximation-expectation-bounds}` (`supplement.tex:452-494`) for
all three estimator classes `classD1`, `classD0`, and `classC0` under standard Lean axioms. By
comparing against a sample-clipped constant rule `d_clip ∈ classD1 ⊆ classD0 ⊆ classC0` and
factorizing the independent tail events around the extremal means `θ i₀` and `θ i₁`, we obtain
both the restricted integral bound and the conditional expectation bound on $\{d^* \notin
\mathcal{D}_n\}$.

## Main declarations

- `Papers.arxiv_2205_00336.oracleEst_notMem_classD1_eq`,
  `Papers.arxiv_2205_00336.oracleEst_notMem_classD0_eq`,
  `Papers.arxiv_2205_00336.oracleEst_notMem_classC0_eq`: exact event decompositions of
  `{d^* ∉ class_n}`.
- `Papers.arxiv_2205_00336.setIntegral_oracleLoss_sub_oracleEst_le_classD1`,
  `Papers.arxiv_2205_00336.setIntegral_oracleLoss_sub_oracleEst_le_classD0`,
  `Papers.arxiv_2205_00336.setIntegral_oracleLoss_sub_oracleEst_le_classC0`: unconditional
  restricted expectation bounds on `{d^* ∉ class_n}`.
- `Papers.arxiv_2205_00336.cond_expect_oracleLoss_sub_oracleEst_le_classD1`,
  `Papers.arxiv_2205_00336.cond_expect_oracleLoss_sub_oracleEst_le_classD0`,
  `Papers.arxiv_2205_00336.cond_expect_oracleLoss_sub_oracleEst_le_classC0`: conditional
  expectation bounds matching Lemma `\ref{lemma-approximation-expectation-bounds}`.

## Source correspondence

Corresponds to `supplement.tex`
(`\ref{lemma-approximation-expectation-bounds}`, lines 452–494) as used in `\ref{thrm-pwl-rate}`,
`\ref{thrm-pwc-rate}`, and `\ref{corollary-pwc-rate}`.

## Formalization Notes

None. (Note: `supplement.tex:487` informally dropped the conditioning event `{d^* ∉ D_n}` in
one intermediate line; the formal proof here retains exact tail conditioning by independent sample
factorization and `gaussian_tail_residual_sq_le`.)
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

private lemma fin_univ_nonempty' {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma exists_eq_sampleMin' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMin hn x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty' hn) x; ⟨i, hi.symm⟩

private lemma exists_eq_sampleMax' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMax hn x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty' hn) x; ⟨i, hi.symm⟩

/-- Exact event decomposition of $\{d^* \notin \mathcal{D}_{1,n}(X)\}$. -/
theorem oracleEst_notMem_classD1_eq {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (b : ℝ) (θ : Fin n → ℝ) (X : Fin n → Ω → ℝ) :
    {ω | oracleEst σ θ ∉ classD1 σ hn b (fun i ↦ X i ω)} =
      {ω | sampleMin hn θ < sampleMin hn (fun i ↦ X i ω) - b} ∪
        {ω | sampleMax hn (fun i ↦ X i ω) + b < sampleMax hn θ} := by
  ext ω
  simp only [Set.mem_union, Set.mem_ofPred_eq, oracleEst_mem_classD1_iff hσ hn, not_and_or, not_le]

/-- Exact event decomposition of $\{d^* \notin \mathcal{D}_{0,n}(X)\}$. -/
theorem oracleEst_notMem_classD0_eq {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (b : ℝ) (θ : Fin n → ℝ) (X : Fin n → Ω → ℝ) :
    {ω | oracleEst σ θ ∉ classD0 hn b (fun i ↦ X i ω)} =
      {ω | sampleMin hn θ < sampleMin hn (fun i ↦ X i ω) - b} ∪
        {ω | sampleMax hn (fun i ↦ X i ω) + b < sampleMax hn θ} := by
  ext ω
  simp only [Set.mem_union, Set.mem_ofPred_eq, oracleEst_mem_classD0_iff hσ hn, not_and_or, not_le]

/-- Exact event decomposition of $\{d^* \notin \mathcal{C}_{0,n}(X)\}$. -/
theorem oracleEst_notMem_classC0_eq {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (b : ℝ) (θ : Fin n → ℝ) (X : Fin n → Ω → ℝ) :
    {ω | oracleEst σ θ ∉ classC0 hn b (fun i ↦ X i ω)} =
      {ω | sampleMin hn θ < sampleMin hn (fun i ↦ X i ω) - b} ∪
        {ω | sampleMax hn (fun i ↦ X i ω) + b < sampleMax hn θ} := by
  ext ω
  simp only [Set.mem_union, Set.mem_ofPred_eq, oracleEst_mem_classC0_iff hσ hn, not_and_or, not_le]

private lemma const_mem_classD1 (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) {c : ℝ}
    (hc : c ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b)) :
    (fun _ : ℝ ↦ c) ∈ classD1 σ hn b x := by
  refine ⟨fun _ ↦ hc, monotone_const, fun a k ↦
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  have hz : rightDeriv (fun _ : ℝ ↦ c) = 0 := funext fun t ↦
    (hasDerivWithinAt_const t (Set.Ici t) c).derivWithin (uniqueDiffWithinAt_Ici t)
  rw [hz, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp]
  exact bot_le

private lemma integral_tail_indep_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} {b C_n : ℝ} (hb : 0 ≤ b)
    (hCn : 0 ≤ C_n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) (i₀ : Fin n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    let E := {ω | ∀ j : Fin n, b < s * (X j ω - θ i₀)}
    let L : Ω → ℝ := fun ω ↦
      (s * (X i₀ ω - θ i₀) - b) ^ 2 + 4 * C_n * (s * (X i₀ ω - θ i₀) - b) + 4 * C_n ^ 2
    Integrable (E.indicator L) P ∧
      ∫ ω, E.indicator L ω ∂P ≤ (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) * P.real E := by
  intro E L
  have hY_law : HasLaw (fun ω ↦ s * (X i₀ ω - θ i₀)) (gaussianReal 0 (sigmaSq σ)) P := by
    have hsub : HasLaw (fun ω ↦ X i₀ ω - θ i₀) (gaussianReal 0 (sigmaSq σ)) P := by
      simpa only [sub_self] using gaussianReal_sub_const (hlaw i₀) (θ i₀)
    rcases hs with rfl | rfl
    · simpa only [one_mul] using hsub
    · have hneg := gaussianReal_neg hsub
      refine ⟨hneg.aemeasurable.congr (ae_of_all _ fun ω ↦ by simp [Pi.neg_apply]), ?_⟩
      simpa only [neg_zero, show (-fun ω ↦ X i₀ ω - θ i₀) = fun ω ↦ (-1 : ℝ) * (X i₀ ω - θ i₀)
        from funext fun ω ↦ by simp [Pi.neg_apply]] using hneg.map_eq
  have hZ_law : HasLaw (fun ω ↦ s * (X i₀ ω - θ i₀) / σ) (gaussianReal 0 1) P := by
    have hdiv := gaussianReal_div_const hY_law σ
    have hμ : gaussianReal (0 / σ) (sigmaSq σ / sigmaSq σ) = gaussianReal 0 1 := by
      rw [zero_div, div_self (sigmaSq_ne_zero_iff.mpr hσ.ne')]
    change HasLaw (fun ω ↦ s * (X i₀ ω - θ i₀) / σ)
      (gaussianReal (0 / σ) (sigmaSq σ / sigmaSq σ)) P at hdiv
    rwa [hμ] at hdiv
  let u := b / σ
  have hu : 0 ≤ u := div_nonneg hb hσ.le
  let hfun : ℝ → ℝ := fun z ↦
    if u < z then (σ * (z - u)) ^ 2 + 4 * C_n * (σ * (z - u)) + 4 * C_n ^ 2 else 0
  have hhfun_meas : Measurable hfun := Measurable.ite measurableSet_Ioi
    (((((measurable_id.sub_const u).const_mul σ).pow_const 2).add
      (((measurable_id.sub_const u).const_mul σ).const_mul (4 * C_n))).add_const _)
    measurable_const
  have hhfun_int : Integrable hfun (gaussianReal 0 1) := by
    have hpoly : Integrable (fun z : ℝ ↦
        (σ * (z - u)) ^ 2 + 4 * C_n * (σ * (z - u)) + 4 * C_n ^ 2) (gaussianReal 0 1) := by
      have hz : MemLp (fun z : ℝ ↦ z - u) 2 (gaussianReal 0 1) :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) 2).sub (memLp_const u)
      refine (((hz.integrable_sq.const_mul (σ ^ 2)).add
        ((hz.integrable one_le_two).const_mul (4 * C_n * σ))).add
        (integrable_const (4 * C_n ^ 2))).congr (ae_of_all _ fun z ↦ by
          simp only [Pi.add_apply]; ring)
    exact (hpoly.integrableOn.integrable_indicator (measurableSet_Ioi (a := u))).congr
      (ae_of_all _ fun z ↦ by dsimp only [hfun]; rw [Set.indicator_apply]; simp [Set.mem_Ioi])
  let S : Finset (Fin n) := {i₀}
  let T : Finset (Fin n) := Finset.univ.erase i₀
  have hST : Disjoint S T := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ _)
  have hind := hindep.indepFun_finset₀ S T hST fun i ↦ (hlaw i).aemeasurable
  let g₁ : (S → ℝ) → ℝ := fun v ↦ hfun (s * (v ⟨i₀, Finset.mem_singleton_self i₀⟩ - θ i₀) / σ)
  let gA : (S → ℝ) → ℝ := fun v ↦
    if u < s * (v ⟨i₀, Finset.mem_singleton_self i₀⟩ - θ i₀) / σ then 1 else 0
  let g₂ : (T → ℝ) → ℝ := fun v ↦ if ∀ j : T, b < s * (v j - θ i₀) then 1 else 0
  have harg : Measurable (fun v : S → ℝ ↦
      s * (v ⟨i₀, Finset.mem_singleton_self i₀⟩ - θ i₀) / σ) := by
    simpa only [Pi.sub_apply] using
      (((measurable_pi_apply (⟨i₀, Finset.mem_singleton_self i₀⟩ : S)).sub
        (measurable_const : Measurable (fun _ : S → ℝ ↦ θ i₀))).const_mul s).div_const σ
  have hg₁ : Measurable g₁ := hhfun_meas.comp harg
  have hgA : Measurable gA :=
    (Measurable.ite (measurableSet_Ioi (a := u)) measurable_const measurable_const).comp harg
  have hTset : MeasurableSet {v : T → ℝ | ∀ j : T, b < s * (v j - θ i₀)} := by
    rw [show {v : T → ℝ | ∀ j : T, b < s * (v j - θ i₀)} =
        ⋂ j : T, {v : T → ℝ | b < s * (v j - θ i₀)} by ext v; simp]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_const.mul ((measurable_pi_apply j).sub_const _)) measurableSet_Ioi)
  have hg₂ : Measurable g₂ := Measurable.ite hTset measurable_const measurable_const
  let F₁ : Ω → ℝ := g₁ ∘ (fun ω (j : S) ↦ X j ω)
  let FA : Ω → ℝ := gA ∘ (fun ω (j : S) ↦ X j ω)
  let F₂ : Ω → ℝ := g₂ ∘ (fun ω (j : T) ↦ X j ω)
  have hF₁_int : Integrable F₁ P := by
    have hF₁_eq : F₁ = fun ω ↦ hfun (s * (X i₀ ω - θ i₀) / σ) := rfl
    rw [hF₁_eq]; exact hZ_law.integrable_comp hhfun_int
  have hFA_int : Integrable FA P := by
    refine Integrable.of_bound ((hgA.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦
      (hlaw j.1).aemeasurable)).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [FA, Function.comp_def, gA]; split_ifs <;> norm_num
  have hF₂_int : Integrable F₂ P := by
    refine Integrable.of_bound ((hg₂.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦
      (hlaw j.1).aemeasurable)).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [F₂, Function.comp_def, g₂]; split_ifs <;> norm_num
  have hprod_eq : E.indicator L = fun ω ↦ F₁ ω * F₂ ω := by
    ext ω
    have hiff : (∀ j : Fin n, b < s * (X j ω - θ i₀)) ↔
        (u < s * (X i₀ ω - θ i₀) / σ ∧ ∀ j : T, b < s * (X j ω - θ i₀)) := by
      rw [lt_div_iff₀ hσ, show u * σ = b by dsimp [u]; exact div_mul_cancel₀ b hσ.ne']
      exact ⟨fun h ↦ ⟨h i₀, fun j ↦ h j.1⟩, fun ⟨hi₀, hj⟩ j ↦ by
        by_cases heq : j = i₀
        · exact heq ▸ hi₀
        · exact hj ⟨j, Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩⟩⟩
    have hZ_eq : σ * (s * (X i₀ ω - θ i₀) / σ - u) = s * (X i₀ ω - θ i₀) - b := by
      have hσ_ne : σ ≠ 0 := hσ.ne'; dsimp [u]; field_simp [hσ_ne]
    by_cases hE : ω ∈ E
    · have h2 := hiff.mp hE
      have hF₁ : F₁ ω = L ω := by
        dsimp only [F₁, Function.comp_def, g₁, hfun]
        rw [ite_eq_left h2.1, hZ_eq]
      have hF₂ : F₂ ω = 1 := by dsimp only [F₂, Function.comp_def, g₂]; exact ite_eq_left h2.2
      rw [Set.indicator_of_mem hE, hF₁, hF₂, mul_one]
    · have h2 : ¬ (u < s * (X i₀ ω - θ i₀) / σ ∧ ∀ j : T, b < s * (X j ω - θ i₀)) :=
        fun hc ↦ hE (hiff.mpr hc)
      rw [Set.indicator_of_notMem hE]
      rcases not_and_or.mp h2 with hA | hB
      · have hF₁ : F₁ ω = 0 := by
          dsimp only [F₁, Function.comp_def, g₁, hfun]; exact ite_eq_right hA
        rw [hF₁, zero_mul]
      · have hF₂ : F₂ ω = 0 := by
          dsimp only [F₂, Function.comp_def, g₂]; exact ite_eq_right hB
        rw [hF₂, mul_zero]
  have hprod_one : E.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ FA ω * F₂ ω := by
    ext ω
    have hiff : (∀ j : Fin n, b < s * (X j ω - θ i₀)) ↔
        (u < s * (X i₀ ω - θ i₀) / σ ∧ ∀ j : T, b < s * (X j ω - θ i₀)) := by
      rw [lt_div_iff₀ hσ, show u * σ = b by dsimp [u]; exact div_mul_cancel₀ b hσ.ne']
      exact ⟨fun h ↦ ⟨h i₀, fun j ↦ h j.1⟩, fun ⟨hi₀, hj⟩ j ↦ by
        by_cases heq : j = i₀
        · exact heq ▸ hi₀
        · exact hj ⟨j, Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩⟩⟩
    by_cases hE : ω ∈ E
    · have h2 := hiff.mp hE
      have hFA : FA ω = 1 := by dsimp only [FA, Function.comp_def, gA]; exact ite_eq_left h2.1
      have hF₂ : F₂ ω = 1 := by dsimp only [F₂, Function.comp_def, g₂]; exact ite_eq_left h2.2
      rw [Set.indicator_of_mem hE, hFA, hF₂, mul_one]
    · have h2 : ¬ (u < s * (X i₀ ω - θ i₀) / σ ∧ ∀ j : T, b < s * (X j ω - θ i₀)) :=
        fun hc ↦ hE (hiff.mpr hc)
      rw [Set.indicator_of_notMem hE]
      rcases not_and_or.mp h2 with hA | hB
      · have hFA : FA ω = 0 := by
          dsimp only [FA, Function.comp_def, gA]; exact ite_eq_right hA
        rw [hFA, zero_mul]
      · have hF₂ : F₂ ω = 0 := by
          dsimp only [F₂, Function.comp_def, g₂]; exact ite_eq_right hB
        rw [hF₂, mul_zero]
  have hind₁₂ : IndepFun F₁ F₂ P := hind.comp hg₁ hg₂
  have hindA₂ : IndepFun FA F₂ P := hind.comp hgA hg₂
  have hE_null : NullMeasurableSet E P := by
    rw [show E = ⋂ j : Fin n, {ω | b < s * (X j ω - θ i₀)} by ext ω; simp [E]]
    exact NullMeasurableSet.iInter fun j ↦
      ((measurable_const.mul (measurable_id.sub_const (θ i₀))).comp_aemeasurable
        (hlaw j).aemeasurable).nullMeasurable measurableSet_Ioi
  have hF₁_int_eq : ∫ ω, F₁ ω ∂P ≤ (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) * ∫ ω, FA ω ∂P := by
    have h1 : ∫ ω, F₁ ω ∂P = ∫ z in Set.Ioi u,
        ((σ * (z - u)) ^ 2 + 4 * C_n * (σ * (z - u)) + 4 * C_n ^ 2) ∂gaussianReal 0 1 := by
      rw [show F₁ = hfun ∘ (fun ω ↦ s * (X i₀ ω - θ i₀) / σ) from rfl,
        hZ_law.integral_comp hhfun_meas.aestronglyMeasurable]
      rw [show (fun z ↦ hfun z) = (Set.Ioi u).indicator (fun z ↦
          (σ * (z - u)) ^ 2 + 4 * C_n * (σ * (z - u)) + 4 * C_n ^ 2) by
        ext z; dsimp only [hfun]; simp only [Set.indicator_apply, Set.mem_Ioi]]
      exact integral_indicator measurableSet_Ioi
    have hA : ∫ ω, FA ω ∂P = (gaussianReal 0 1).real (Set.Ioi u) := by
      rw [show FA = ((Set.Ioi u).indicator (fun _ ↦ (1 : ℝ))) ∘
          (fun ω ↦ s * (X i₀ ω - θ i₀) / σ) by
        ext ω; dsimp only [FA, Function.comp_def, gA]; simp [Set.indicator_apply]]
      rw [hZ_law.integral_comp (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable,
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
    have hpt : ∀ z ∈ Set.Ioi u,
        (σ * (z - u)) ^ 2 + 4 * C_n * (σ * (z - u)) + 4 * C_n ^ 2 ≤
          (σ ^ 2 + 2 * C_n * σ) * (z - u) ^ 2 + (2 * C_n * σ + 4 * C_n ^ 2) := fun z hz ↦ by
      have hz_nn : 0 ≤ z - u := (sub_pos.mpr (Set.mem_Ioi.mp hz)).le
      have h2z : 2 * (z - u) ≤ 1 + (z - u) ^ 2 := by nlinarith [sq_nonneg (z - u - 1)]
      nlinarith [mul_nonneg hCn hσ.le]
    have hpoly_int : IntegrableOn (fun z : ℝ ↦
        (σ * (z - u)) ^ 2 + 4 * C_n * (σ * (z - u)) + 4 * C_n ^ 2)
        (Set.Ioi u) (gaussianReal 0 1) :=
      (integrable_indicator_iff measurableSet_Ioi).mp (hhfun_int.congr
        (ae_of_all _ fun z ↦ by dsimp only [hfun]; simp only [Set.indicator_apply, Set.mem_Ioi]))
    have hzu_sq_int : Integrable (fun z : ℝ ↦ (z - u) ^ 2) (gaussianReal 0 1) :=
      (((memLp_id_gaussianReal (μ := 0) (v := 1) 2).sub
        (memLp_const u)).integrable_sq).congr (ae_of_all _ fun z ↦ rfl)
    have hrhs_int : IntegrableOn (fun z : ℝ ↦
        (σ ^ 2 + 2 * C_n * σ) * (z - u) ^ 2 + (2 * C_n * σ + 4 * C_n ^ 2))
        (Set.Ioi u) (gaussianReal 0 1) :=
      ((hzu_sq_int.const_mul _).add (integrable_const _)).integrableOn
    have hres := gaussian_tail_residual_sq_le hu
    rw [h1, hA]
    calc ∫ z in Set.Ioi u, ((σ * (z - u)) ^ 2 + 4 * C_n * (σ * (z - u)) + 4 * C_n ^ 2)
            ∂gaussianReal 0 1
        ≤ ∫ z in Set.Ioi u, ((σ ^ 2 + 2 * C_n * σ) * (z - u) ^ 2 + (2 * C_n * σ + 4 * C_n ^ 2))
            ∂gaussianReal 0 1 := setIntegral_mono_on hpoly_int hrhs_int measurableSet_Ioi hpt
      _ = (σ ^ 2 + 2 * C_n * σ) * ∫ z in Set.Ioi u, (z - u) ^ 2 ∂gaussianReal 0 1 +
            (2 * C_n * σ + 4 * C_n ^ 2) * (gaussianReal 0 1).real (Set.Ioi u) := by
          rw [integral_add (hzu_sq_int.const_mul _).integrableOn
              (integrable_const _).integrableOn,
            integral_const_mul, setIntegral_const, smul_eq_mul,
            mul_comm ((gaussianReal 0 1).real (Set.Ioi u)) _]
      _ ≤ (σ ^ 2 + 2 * C_n * σ) * (gaussianReal 0 1).real (Set.Ioi u) +
            (2 * C_n * σ + 4 * C_n ^ 2) * (gaussianReal 0 1).real (Set.Ioi u) := by
          gcongr
      _ = (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) * (gaussianReal 0 1).real (Set.Ioi u) := by ring
  have hF₂_nn : 0 ≤ ∫ ω, F₂ ω ∂P := integral_nonneg fun ω ↦ by
    dsimp only [F₂, Function.comp_def, g₂]; split_ifs <;> norm_num
  have hPE : P.real E = (∫ ω, FA ω ∂P) * (∫ ω, F₂ ω ∂P) := by
    have hPE1 : P.real E = ∫ ω in E, (1 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [hPE1, ← integral_indicator₀ hE_null, hprod_one,
      hindA₂.integral_fun_mul_eq_mul_integral hFA_int.aestronglyMeasurable
        hF₂_int.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · rw [hprod_eq]; exact hind₁₂.integrable_mul hF₁_int hF₂_int
  · rw [hprod_eq, hind₁₂.integral_fun_mul_eq_mul_integral hF₁_int.aestronglyMeasurable
      hF₂_int.aestronglyMeasurable, hPE, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hF₁_int_eq hF₂_nn

private lemma log_gt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (n : ℝ) :=
    (Real.exp_one_lt_d9.trans (by norm_num)).trans_le (show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp

private lemma setIntegral_oracleLoss_sub_oracleEst_le_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (h_lo : ∀ ω, sampleMin (by omega : 0 < n) θ <
        sampleMin (by omega : 0 < n) (fun i ↦ X i ω) - b →
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ sampleMin (by omega : 0 < n) (fun i ↦ X i ω) - b)
          (fun i ↦ X i ω))
    (h_hi : ∀ ω, sampleMax (by omega : 0 < n) (fun i ↦ X i ω) + b <
        sampleMax (by omega : 0 < n) θ →
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ sampleMax (by omega : 0 < n) (fun i ↦ X i ω) + b)
          (fun i ↦ X i ω)) :
    let E := {ω | sampleMin (by omega : 0 < n) θ <
        sampleMin (by omega : 0 < n) (fun i ↦ X i ω) - b} ∪
      {ω | sampleMax (by omega : 0 < n) (fun i ↦ X i ω) + b < sampleMax (by omega : 0 < n) θ}
    ∫ ω in E, (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
        oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P ≤
      (5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) * P.real E := by
  intro E
  have hn0 : 0 < n := by omega
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn0⟩)).trans (hθ ⟨0, hn0⟩)
  have hlog1 : 1 < Real.log (n : ℝ) := log_gt_one_of_three_le hn
  have hsqrt1 : 1 < √(Real.log (n : ℝ)) := (Real.lt_sqrt_of_sq_lt (by simpa using hlog1))
  have hrhs_coeff : 2 * (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) ≤
      5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2) := by
    have h1 : 2 * σ ^ 2 ≤ 5 * σ ^ 2 * Real.log n := by nlinarith [sq_nonneg σ]
    have h2 : 8 * C_n * σ ≤ 4 * σ * (4 * C_n + b) * √(Real.log n) := by
      have ha : 8 * C_n * σ ≤ 4 * σ * (4 * C_n + b) := by nlinarith [mul_nonneg hσ.le hb]
      have h4 : 0 ≤ 4 * C_n + b := add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCn) hb
      nlinarith [hsqrt1, mul_nonneg hσ.le h4]
    have h3 : 8 * C_n ^ 2 ≤ b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2 := by
      nlinarith [sq_nonneg b, mul_nonneg hb hCn, sq_nonneg C_n]
    linarith
  have hrhs_nn : 0 ≤ (5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
      (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) * P.real E :=
    mul_nonneg ((by positivity : 0 ≤ 2 * (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2)).trans hrhs_coeff)
      measureReal_nonneg
  by_cases hint : IntegrableOn (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
      oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) E P; swap
  · rw [integral_undef hint]; exact hrhs_nn
  obtain ⟨i₀, hi₀⟩ := exists_eq_sampleMin' hn0 θ
  obtain ⟨i₁, hi₁⟩ := exists_eq_sampleMax' hn0 θ
  have hmin_eq : {ω | sampleMin hn0 θ < sampleMin hn0 (fun i ↦ X i ω) - b} =
      {ω | ∀ j : Fin n, b < 1 * (X j ω - θ i₀)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hi₀, one_mul, lt_sub_iff_add_lt']
    refine ⟨fun h j ↦ by have := sampleMin_le hn0 (fun i ↦ X i ω) j; linarith, fun h ↦ ?_⟩
    obtain ⟨j, hj⟩ := exists_eq_sampleMin' hn0 (fun i ↦ X i ω)
    linarith [h j]
  have hmax_eq : {ω | sampleMax hn0 (fun i ↦ X i ω) + b < sampleMax hn0 θ} =
      {ω | ∀ j : Fin n, b < (-1) * (X j ω - θ i₁)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hi₁, neg_one_mul, neg_sub]
    refine ⟨fun h j ↦ by linarith [le_sampleMax hn0 (fun i ↦ X i ω) j], fun h ↦ ?_⟩
    obtain ⟨j, hj⟩ := exists_eq_sampleMax' hn0 (fun i ↦ X i ω)
    linarith [h j]
  have ht_min := integral_tail_indep_le hσ hb hCn θ hindep hlaw i₀ (Or.inl rfl)
  have ht_max := integral_tail_indep_le hσ hb hCn θ hindep hlaw i₁ (Or.inr rfl)
  let E_min := {ω | ∀ j : Fin n, b < 1 * (X j ω - θ i₀)}
  let E_max := {ω | ∀ j : Fin n, b < (-1) * (X j ω - θ i₁)}
  let L_min : Ω → ℝ := fun ω ↦
    (1 * (X i₀ ω - θ i₀) - b) ^ 2 + 4 * C_n * (1 * (X i₀ ω - θ i₀) - b) + 4 * C_n ^ 2
  let L_max : Ω → ℝ := fun ω ↦
    ((-1) * (X i₁ ω - θ i₁) - b) ^ 2 + 4 * C_n * ((-1) * (X i₁ ω - θ i₁) - b) + 4 * C_n ^ 2
  have hL_min_nn : ∀ ω, 0 ≤ E_min.indicator L_min ω := fun ω ↦ by
    by_cases hω : ω ∈ E_min
    · rw [Set.indicator_of_mem hω]
      have hpos : 0 ≤ 1 * (X i₀ ω - θ i₀) - b := by linarith [hω i₀]
      positivity
    · rw [Set.indicator_of_notMem hω]
  have hL_max_nn : ∀ ω, 0 ≤ E_max.indicator L_max ω := fun ω ↦ by
    by_cases hω : ω ∈ E_max
    · rw [Set.indicator_of_mem hω]
      have hpos : 0 ≤ (-1) * (X i₁ ω - θ i₁) - b := by linarith [hω i₁]
      positivity
    · rw [Set.indicator_of_notMem hω]
  have hE_eq : E = E_min ∪ E_max := by dsimp only [E]; rw [hmin_eq, hmax_eq]
  have hpt_bound : ∀ ω ∈ E,
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) - oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω) ≤
        E_min.indicator L_min ω + E_max.indicator L_max ω := fun ω hω ↦ by
    have hloss_nn := oracleLoss_nonneg θ (oracleEst σ θ) (fun i ↦ X i ω)
    rw [hE_eq] at hω
    rcases hω with hω_min | hω_max
    · have hmin_lt : sampleMin hn0 θ < sampleMin hn0 (fun i ↦ X i ω) - b :=
        (Set.ext_iff.mp hmin_eq ω).mpr hω_min
      have hd_le := h_lo ω hmin_lt
      have hterm : ∀ i : Fin n, (θ i - (sampleMin hn0 (fun j ↦ X j ω) - b)) ^ 2 ≤ L_min ω :=
        fun i ↦ by
          have h1 : |θ i - θ i₀| ≤ 2 * C_n :=
            (abs_sub _ _).trans (by linarith [hθ i, hθ i₀])
          have h2 : 0 ≤ (sampleMin hn0 (fun j ↦ X j ω) - b) - θ i₀ := by linarith [hi₀]
          have h3 : (sampleMin hn0 (fun j ↦ X j ω) - b) - θ i₀ ≤ 1 * (X i₀ ω - θ i₀) - b := by
            linarith [sampleMin_le hn0 (fun j ↦ X j ω) i₀]
          have habs : |θ i - (sampleMin hn0 (fun j ↦ X j ω) - b)| ≤
              2 * C_n + (1 * (X i₀ ω - θ i₀) - b) := by
            refine (abs_sub_le (θ i) (θ i₀) (sampleMin hn0 (fun j ↦ X j ω) - b)).trans ?_
            rw [abs_sub_comm (θ i₀), abs_of_nonneg h2]; exact add_le_add h1 h3
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by dsimp [L_min]; ring)
      have hloss_le : oracleLoss θ (fun _ ↦ sampleMin hn0 (fun j ↦ X j ω) - b) (fun i ↦ X i ω) ≤
          L_min ω := by
        rw [oracleLoss_apply]
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - (sampleMin hn0 (fun j ↦ X j ω) - b)) ^ 2
            ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L_min ω :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
          _ = L_min ω := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn0).ne', one_mul]
      rw [Set.indicator_of_mem hω_min]
      linarith [hL_max_nn ω]
    · have hmax_lt : sampleMax hn0 (fun i ↦ X i ω) + b < sampleMax hn0 θ :=
        (Set.ext_iff.mp hmax_eq ω).mpr hω_max
      have hd_le := h_hi ω hmax_lt
      have hterm : ∀ i : Fin n, (θ i - (sampleMax hn0 (fun j ↦ X j ω) + b)) ^ 2 ≤ L_max ω :=
        fun i ↦ by
          have h1 : |θ i - θ i₁| ≤ 2 * C_n :=
            (abs_sub _ _).trans (by linarith [hθ i, hθ i₁])
          have h2 : 0 ≤ θ i₁ - (sampleMax hn0 (fun j ↦ X j ω) + b) := by linarith [hi₁]
          have h3 : θ i₁ - (sampleMax hn0 (fun j ↦ X j ω) + b) ≤
              (-1) * (X i₁ ω - θ i₁) - b := by
            linarith [le_sampleMax hn0 (fun j ↦ X j ω) i₁]
          have habs : |θ i - (sampleMax hn0 (fun j ↦ X j ω) + b)| ≤
              2 * C_n + ((-1) * (X i₁ ω - θ i₁) - b) := by
            refine (abs_sub_le (θ i) (θ i₁) (sampleMax hn0 (fun j ↦ X j ω) + b)).trans ?_
            rw [abs_of_nonneg h2]; exact add_le_add h1 h3
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by dsimp [L_max]; ring)
      have hloss_le : oracleLoss θ (fun _ ↦ sampleMax hn0 (fun j ↦ X j ω) + b) (fun i ↦ X i ω) ≤
          L_max ω := by
        rw [oracleLoss_apply]
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - (sampleMax hn0 (fun j ↦ X j ω) + b)) ^ 2
            ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L_max ω :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
          _ = L_max ω := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn0).ne', one_mul]
      rw [Set.indicator_of_mem hω_max]
      linarith [hL_min_nn ω]
  have hE_null : NullMeasurableSet E P := by
    have hX_vec : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
      AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
    exact (((measurable_sampleMin hn0).comp_aemeasurable hX_vec).sub_const b |>.nullMeasurable
      measurableSet_Ioi).union
      (((measurable_sampleMax hn0).comp_aemeasurable hX_vec).add_const b |>.nullMeasurable
        measurableSet_Iio)
  have hEmin_sub : E_min ⊆ E := hE_eq ▸ Set.subset_union_left
  have hEmax_sub : E_max ⊆ E := hE_eq ▸ Set.subset_union_right
  calc ∫ ω in E, (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
          oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P
      ≤ ∫ ω in E, (E_min.indicator L_min ω + E_max.indicator L_max ω) ∂P :=
        setIntegral_mono_on_ae₀ hint (ht_min.1.integrableOn.add ht_max.1.integrableOn) hE_null
          (ae_of_all _ hpt_bound)
    _ = (∫ ω in E, E_min.indicator L_min ω ∂P) + ∫ ω in E, E_max.indicator L_max ω ∂P :=
        integral_add ht_min.1.integrableOn ht_max.1.integrableOn
    _ ≤ (∫ ω, E_min.indicator L_min ω ∂P) + ∫ ω, E_max.indicator L_max ω ∂P :=
        add_le_add (setIntegral_le_integral ht_min.1 (ae_of_all _ hL_min_nn))
          (setIntegral_le_integral ht_max.1 (ae_of_all _ hL_max_nn))
    _ ≤ (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) * P.real E_min +
          (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) * P.real E_max :=
        add_le_add ht_min.2 ht_max.2
    _ ≤ (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) * P.real E +
          (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) * P.real E :=
        add_le_add
          (mul_le_mul_of_nonneg_left (measureReal_mono hEmin_sub (measure_ne_top P _))
            (by positivity))
          (mul_le_mul_of_nonneg_left (measureReal_mono hEmax_sub (measure_ne_top P _))
            (by positivity))
    _ = 2 * (σ ^ 2 + 4 * C_n * σ + 4 * C_n ^ 2) * P.real E := by ring
    _ ≤ (5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
          (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) * P.real E :=
        mul_le_mul_of_nonneg_right hrhs_coeff measureReal_nonneg

private lemma cond_expect_of_setIntegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {f : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hint : ∫ ω in E, f ω ∂P ≤ B * P.real E) :
    ((P E).toReal)⁻¹ * ∫ ω in E, f ω ∂P ≤ B := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := E)) with h0 | hpos
  · have hP0 : (P E).toReal = 0 := h0.symm
    rw [hP0, inv_zero, zero_mul]; exact hB
  · have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)
    rw [Measure.real_def] at hmul hpos
    rw [← mul_assoc, mul_comm ((P E).toReal)⁻¹ B, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      at hmul
    exact hmul

/-- Restricted approximation-error expectation bound on `{d^* ∉ classD1}` for any rule
`dhat` that improves on the two endpoint constant rules on the corresponding tail events. -/
theorem setIntegral_oracleLoss_sub_oracleEst_le_of_clip {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (h_lo : ∀ ω, sampleMin (by omega : 0 < n) θ <
        sampleMin (by omega : 0 < n) (fun i ↦ X i ω) - b →
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ sampleMin (by omega : 0 < n) (fun i ↦ X i ω) - b)
          (fun i ↦ X i ω))
    (h_hi : ∀ ω, sampleMax (by omega : 0 < n) (fun i ↦ X i ω) + b <
        sampleMax (by omega : 0 < n) θ →
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ sampleMax (by omega : 0 < n) (fun i ↦ X i ω) + b)
          (fun i ↦ X i ω)) :
    ∫ ω in {ω | oracleEst σ θ ∉ classD1 σ (by omega : 0 < n) b (fun i ↦ X i ω)},
        (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
          oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P ≤
      (5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) *
        P.real {ω | oracleEst σ θ ∉ classD1 σ (by omega : 0 < n) b (fun i ↦ X i ω)} := by
  rw [oracleEst_notMem_classD1_eq hσ (by omega : 0 < n)]
  exact setIntegral_oracleLoss_sub_oracleEst_le_core hσ hn hb θ hθ hindep hlaw h_lo h_hi

/-- Unconditional restricted approximation-error expectation bound on
$\{d^* \notin \mathcal{D}_{1,n}\}$ (`lemma-approximation-expectation-bounds`). -/
theorem setIntegral_oracleLoss_sub_oracleEst_le_classD1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, ∀ d ∈ classD1 σ (by omega : 0 < n) b (fun i ↦ X i ω),
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤ oracleLoss θ d (fun i ↦ X i ω)) :
    ∫ ω in {ω | oracleEst σ θ ∉ classD1 σ (by omega : 0 < n) b (fun i ↦ X i ω)},
        (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
          oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P ≤
      (5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) *
        P.real {ω | oracleEst σ θ ∉ classD1 σ (by omega : 0 < n) b (fun i ↦ X i ω)} := by
  rw [oracleEst_notMem_classD1_eq hσ (by omega : 0 < n)]
  exact setIntegral_oracleLoss_sub_oracleEst_le_core hσ hn hb θ hθ hindep hlaw
    (fun ω _ ↦ hdhat ω _ (const_mem_classD1 σ (by omega : 0 < n) b _
      ⟨le_rfl, by linarith [sampleMin_le_sampleMax (by omega : 0 < n) (fun i ↦ X i ω)]⟩))
    (fun ω _ ↦ hdhat ω _ (const_mem_classD1 σ (by omega : 0 < n) b _
      ⟨by linarith [sampleMin_le_sampleMax (by omega : 0 < n) (fun i ↦ X i ω)], le_rfl⟩))

/-- Unconditional restricted approximation-error expectation bound on
$\{d^* \notin \mathcal{D}_{0,n}\}$ (`lemma-approximation-expectation-bounds`). -/
theorem setIntegral_oracleLoss_sub_oracleEst_le_classD0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, ∀ d ∈ classD0 (by omega : 0 < n) b (fun i ↦ X i ω),
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤ oracleLoss θ d (fun i ↦ X i ω)) :
    ∫ ω in {ω | oracleEst σ θ ∉ classD0 (by omega : 0 < n) b (fun i ↦ X i ω)},
        (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
          oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P ≤
      (5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) *
        P.real {ω | oracleEst σ θ ∉ classD0 (by omega : 0 < n) b (fun i ↦ X i ω)} := by
  rw [oracleEst_notMem_classD0_eq hσ (by omega : 0 < n)]
  exact setIntegral_oracleLoss_sub_oracleEst_le_core hσ hn hb θ hθ hindep hlaw
    (fun ω _ ↦ hdhat ω _ (classD1_subset_classD0 σ (by omega : 0 < n) b _
      (const_mem_classD1 σ (by omega : 0 < n) b _
        ⟨le_rfl, by linarith [sampleMin_le_sampleMax (by omega : 0 < n) (fun i ↦ X i ω)]⟩)))
    (fun ω _ ↦ hdhat ω _ (classD1_subset_classD0 σ (by omega : 0 < n) b _
      (const_mem_classD1 σ (by omega : 0 < n) b _
        ⟨by linarith [sampleMin_le_sampleMax (by omega : 0 < n) (fun i ↦ X i ω)], le_rfl⟩)))

/-- Unconditional restricted approximation-error expectation bound on
$\{d^* \notin \mathcal{C}_{0,n}\}$ (`lemma-approximation-expectation-bounds`). -/
theorem setIntegral_oracleLoss_sub_oracleEst_le_classC0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, ∀ d ∈ classC0 (by omega : 0 < n) b (fun i ↦ X i ω),
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤ oracleLoss θ d (fun i ↦ X i ω)) :
    ∫ ω in {ω | oracleEst σ θ ∉ classC0 (by omega : 0 < n) b (fun i ↦ X i ω)},
        (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
          oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P ≤
      (5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) *
        P.real {ω | oracleEst σ θ ∉ classC0 (by omega : 0 < n) b (fun i ↦ X i ω)} := by
  rw [oracleEst_notMem_classC0_eq hσ (by omega : 0 < n)]
  exact setIntegral_oracleLoss_sub_oracleEst_le_core hσ hn hb θ hθ hindep hlaw
    (fun ω _ ↦ hdhat ω _ (classD0_subset_classC0 (by omega : 0 < n) b _
      (classD1_subset_classD0 σ (by omega : 0 < n) b _
        (const_mem_classD1 σ (by omega : 0 < n) b _
          ⟨le_rfl, by linarith [sampleMin_le_sampleMax (by omega : 0 < n) (fun i ↦ X i ω)]⟩))))
    (fun ω _ ↦ hdhat ω _ (classD0_subset_classC0 (by omega : 0 < n) b _
      (classD1_subset_classD0 σ (by omega : 0 < n) b _
        (const_mem_classD1 σ (by omega : 0 < n) b _
          ⟨by linarith [sampleMin_le_sampleMax (by omega : 0 < n) (fun i ↦ X i ω)], le_rfl⟩))))

/-- Lemma `lemma-approximation-expectation-bounds` (`supplement.tex:452-494`) for
$\mathcal{D}_{1,n}$:
$\mathbb{E}[R_n(\hat{d}^*; \theta) - R_n(d^*; \theta) \mid d^* \notin \mathcal{D}_{1,n}] \le
5\sigma^2 \log n + 4\sigma(4 C_n + b_n)\log^{1/2} n + (b_n^2 + 8 b_n C_n + 12 C_n^2)$. -/
theorem cond_expect_oracleLoss_sub_oracleEst_le_classD1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, ∀ d ∈ classD1 σ (by omega : 0 < n) b (fun i ↦ X i ω),
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤ oracleLoss θ d (fun i ↦ X i ω)) :
    ((P {ω | oracleEst σ θ ∉ classD1 σ (by omega : 0 < n) b (fun i ↦ X i ω)}).toReal)⁻¹ *
        ∫ ω in {ω | oracleEst σ θ ∉ classD1 σ (by omega : 0 < n) b (fun i ↦ X i ω)},
          (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
            oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P ≤
      5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2) := by
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, by omega⟩)).trans (hθ ⟨0, by omega⟩)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  exact cond_expect_of_setIntegral_le (by positivity)
    (setIntegral_oracleLoss_sub_oracleEst_le_classD1 hσ hn hb θ hθ hindep hlaw hdhat)

/-- Lemma `lemma-approximation-expectation-bounds` (`supplement.tex:452-494`) for
$\mathcal{D}_{0,n}$. -/
theorem cond_expect_oracleLoss_sub_oracleEst_le_classD0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, ∀ d ∈ classD0 (by omega : 0 < n) b (fun i ↦ X i ω),
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤ oracleLoss θ d (fun i ↦ X i ω)) :
    ((P {ω | oracleEst σ θ ∉ classD0 (by omega : 0 < n) b (fun i ↦ X i ω)}).toReal)⁻¹ *
        ∫ ω in {ω | oracleEst σ θ ∉ classD0 (by omega : 0 < n) b (fun i ↦ X i ω)},
          (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
            oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P ≤
      5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2) := by
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, by omega⟩)).trans (hθ ⟨0, by omega⟩)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  exact cond_expect_of_setIntegral_le (by positivity)
    (setIntegral_oracleLoss_sub_oracleEst_le_classD0 hσ hn hb θ hθ hindep hlaw hdhat)

/-- Lemma `lemma-approximation-expectation-bounds` (`supplement.tex:452-494`) for
$\mathcal{C}_{0,n}$. -/
theorem cond_expect_oracleLoss_sub_oracleEst_le_classC0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n)
    {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, ∀ d ∈ classC0 (by omega : 0 < n) b (fun i ↦ X i ω),
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤ oracleLoss θ d (fun i ↦ X i ω)) :
    ((P {ω | oracleEst σ θ ∉ classC0 (by omega : 0 < n) b (fun i ↦ X i ω)}).toReal)⁻¹ *
        ∫ ω in {ω | oracleEst σ θ ∉ classC0 (by omega : 0 < n) b (fun i ↦ X i ω)},
          (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
            oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P ≤
      5 * σ ^ 2 * Real.log n + 4 * σ * (4 * C_n + b) * √(Real.log n) +
        (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2) := by
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, by omega⟩)).trans (hθ ⟨0, by omega⟩)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  exact cond_expect_of_setIntegral_le (by positivity)
    (setIntegral_oracleLoss_sub_oracleEst_le_classC0 hσ hn hb θ hθ hindep hlaw hdhat)

end Papers.arxiv_2205_00336
