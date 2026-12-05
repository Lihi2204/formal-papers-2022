module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.BernoulliWindowProcess

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Weak Dependence and `(A3)` Moment Bounds for Bernoulli Window Processes

Proves $(\Lambda_1, \kappa, \epsilon)$-weak dependence and `(A3)`
for both the uniform `windowProcess` and the dyadically weighted `dyadicWindowProcess` /
`dyadicWindowProcessEuc` on `ℤ → Bool`.

Because uniform weights on a window of length $m \ge 2$ do not decay geometrically at lags $r < m$,
`windowProcess` satisfies `(A3)` with $m$-dependent constants `(L₁ = 2m³δ², L₂ = m, μ = 0)` (and
`(L₁ = 2δ², L₂ = 1, μ = 0)` at $m = 1$), while `dyadicWindowProcess` and `dyadicWindowProcessEuc`
satisfy $\kappa$-weak dependence with $\epsilon(r) = 2\delta^2 \cdot 2^{-r}$ for $r < m$ and
`(A3)` with $m$-independent constants `(L₁ = 4δ², L₂ = 2, μ = 1)` for all $m$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isPsiWeaklyDependent_windowProcess`, `assumptionA3_windowProcess_one`,
  `assumptionA3_windowProcess`: $\kappa$-weak dependence and `(A3)` for `windowProcess`.
- `isPsiWeaklyDependent_dyadicWindowProcess`, `isPsiWeaklyDependent_dyadicWindowProcessEuc`,
  `tsum_pow_mul_dyadic_decay_le`, `assumptionA3_dyadicWindowProcess`,
  `assumptionA3_dyadicWindowProcessEuc`: $\kappa$-weak dependence and $m$-independent `(A3)` for
  the dyadically weighted window processes.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2210_00088

section WeakDependenceAndA3

private lemma continuous_of_inLambdaOne {E : Type*} [NormedAddCommGroup E]
    {u : ℕ} {g : (Fin u → E) → ℝ} (hg : InLambdaOne E g) : Continuous g := by
  have hlip : LipschitzWith u g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    refine ((inLambdaOne_iff.mp hg).2 x y).trans ?_
    rw [l1TupleDist_def]
    calc ∑ i : Fin u, ‖x i - y i‖
        = ∑ i : Fin u, dist (x i) (y i) := by simp [dist_eq_norm]
      _ ≤ ∑ _i : Fin u, dist x y := Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x y i
      _ = (u : ℝ) * dist x y := by simp
  exact hlip.continuous

private lemma measurable_of_inLambdaOne {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {u : ℕ} {g : (Fin u → E) → ℝ} (hg : InLambdaOne E g) : Measurable g :=
  (continuous_of_inLambdaOne hg).measurable

private lemma measurable_toLp_one_prod {EX : Type*} [NormedAddCommGroup EX]
    [MeasurableSpace EX] [BorelSpace EX] :
    Measurable (WithLp.toLp 1 : EX × ℝ → WithLp 1 (EX × ℝ)) := by
  have : BorelSpace (WithLp 1 (EX × ℝ)) := inferInstance
  exact (WithLp.prod_continuous_toLp 1 EX ℝ).measurable

private lemma covariance_abs_le_two_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hAm : Measurable A) (hBm : Measurable B) {KA KB : ℝ} (hKA : 0 ≤ KA)
    (hA : ∀ ω, |A ω| ≤ KA) (hB : ∀ ω, |B ω| ≤ KB) :
    |cov[A, B; P]| ≤ 2 * (KA * KB) := by
  have hAmem : MemLp A 2 P := MemLp.of_bound hAm.aestronglyMeasurable KA (ae_of_all _ hA)
  have hBmem : MemLp B 2 P := MemLp.of_bound hBm.aestronglyMeasurable KB (ae_of_all _ hB)
  rw [ProbabilityTheory.covariance_eq_sub hAmem hBmem]
  have h1 : |∫ ω, (A * B) ω ∂P| ≤ KA * KB := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |(A * B) ω| ∂P
        ≤ ∫ _ω, KA * KB ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
          simpa [Pi.mul_apply, abs_mul] using mul_le_mul (hA ω) (hB ω) (abs_nonneg _) hKA
      _ = KA * KB := by simp
  have h2 : |∫ ω, A ω ∂P| ≤ KA := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |A ω| ∂P ≤ ∫ _ω, KA ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ hA)
      _ = KA := by simp
  have h3 : |∫ ω, B ω ∂P| ≤ KB := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |B ω| ∂P ≤ ∫ _ω, KB ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ hB)
      _ = KB := by simp
  calc |P[A * B] - P[A] * P[B]|
      ≤ |P[A * B]| + |P[A] * P[B]| := abs_sub _ _
    _ = |P[A * B]| + |P[A]| * |P[B]| := by rw [abs_mul]
    _ ≤ KA * KB + KA * KB := add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) hKA)
    _ = 2 * (KA * KB) := by ring

private lemma cov_weightedSum_le {EX : Type*} [NormedAddCommGroup EX] [MeasurableSpace EX]
    [BorelSpace EX] [SecondCountableTopology EX]
    (p : ℝ≥0) (hp : p ≤ 1) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (m : ℕ) (yConst : ℝ)
    (embed : ℝ → EX) (hembed_meas : Measurable embed)
    (hembed_sub : ∀ a b : ℝ, ‖embed a - embed b‖ = |a - b|)
    {u v : ℕ} (g₁ : (Fin u → WithLp 1 (EX × ℝ)) → ℝ)
    (g₂ : (Fin v → WithLp 1 (EX × ℝ)) → ℝ)
    (hg₁ : InLambdaOne (WithLp 1 (EX × ℝ)) g₁)
    (hg₂ : InLambdaOne (WithLp 1 (EX × ℝ)) g₂)
    (s : Fin u → ℤ) (t : Fin v → ℤ) (r : ℕ) (hst : ∀ i a, s i + (r : ℤ) ≤ t a) :
    |cov[fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (embed (weightedSum w m ω (s i)), yConst)),
      fun ω ↦ g₂ (fun a ↦ WithLp.toLp 1 (embed (weightedSum w m ω (t a)), yConst));
      twoSidedBernoulliMeasure p hp]| ≤
      2 * (∑ j ∈ Finset.range m, w j) * (∑ j ∈ Finset.Ico r m, w j) *
        (u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂ := by
  classical
  let P := twoSidedBernoulliMeasure p hp
  let S_s : Set ℤ := {k : ℤ | ∃ i : Fin u, k ≤ s i}
  have htoLp_meas : Measurable (WithLp.toLp 1 : EX × ℝ → WithLp 1 (EX × ℝ)) :=
    measurable_toLp_one_prod
  let W₁ : (S_s → Bool) → Fin u → WithLp 1 (EX × ℝ) := fun f i ↦
    WithLp.toLp 1 (embed (∑ j ∈ Finset.range m, w j *
      if f ⟨s i - (j : ℤ), ⟨i, Int.sub_le_self _ (Int.natCast_nonneg j)⟩⟩ then (1 : ℝ) else 0),
      yConst)
  let Ztilde : (ℤ → Bool) → Fin v → WithLp 1 (EX × ℝ) := fun ω a ↦
    WithLp.toLp 1 (embed (∑ j ∈ Finset.range m, w j *
      if t a - (j : ℤ) ∈ S_sᶜ then (if ω (t a - (j : ℤ)) then (1 : ℝ) else 0) else 0),
      yConst)
  let W₂tilde : (↥(S_sᶜ) → Bool) → Fin v → WithLp 1 (EX × ℝ) := fun f a ↦
    WithLp.toLp 1 (embed (∑ j ∈ Finset.range m, w j *
      if h : t a - (j : ℤ) ∈ S_sᶜ then
        (if f ⟨t a - (j : ℤ), h⟩ then (1 : ℝ) else 0) else 0),
      yConst)
  have hW₁_meas : Measurable W₁ := by
    refine measurable_pi_iff.mpr fun i ↦ htoLp_meas.comp ?_
    refine (hembed_meas.comp ?_).prodMk measurable_const
    refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
    exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply _)
  have hW₂tilde_meas : Measurable W₂tilde := by
    refine measurable_pi_iff.mpr fun a ↦ htoLp_meas.comp ?_
    refine (hembed_meas.comp ?_).prodMk measurable_const
    refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
    by_cases h : t a - (j : ℤ) ∈ S_sᶜ
    · have heq : (fun f : ↥(S_sᶜ) → Bool ↦ if h' : t a - (j : ℤ) ∈ S_sᶜ then
          (if f ⟨t a - (j : ℤ), h'⟩ then (1 : ℝ) else 0) else 0) =
          fun f ↦ if f ⟨t a - (j : ℤ), h⟩ then (1 : ℝ) else 0 := by
        ext f; simp [h]
      rw [heq]
      exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply _)
    · have heq : (fun f : ↥(S_sᶜ) → Bool ↦ if h' : t a - (j : ℤ) ∈ S_sᶜ then
          (if f ⟨t a - (j : ℤ), h'⟩ then (1 : ℝ) else 0) else 0) =
          fun _ ↦ 0 := by
        ext f; simp [h]
      rw [heq]
      exact measurable_const
  have hg₁_meas : Measurable g₁ := measurable_of_inLambdaOne hg₁
  have hg₂_meas : Measurable g₂ := measurable_of_inLambdaOne hg₂
  let G₁ : (ℤ → Bool) → ℝ := fun ω ↦
    g₁ (fun i ↦ WithLp.toLp 1 (embed (weightedSum w m ω (s i)), yConst))
  let G₂ : (ℤ → Bool) → ℝ := fun ω ↦
    g₂ (fun a ↦ WithLp.toLp 1 (embed (weightedSum w m ω (t a)), yConst))
  let G₂tilde : (ℤ → Bool) → ℝ := fun ω ↦ g₂ (Ztilde ω)
  have hG₁_eq : G₁ = (g₁ ∘ W₁) ∘ S_s.domRestrict := by
    ext ω
    change g₁ (fun i ↦ WithLp.toLp 1 (embed (weightedSum w m ω (s i)), yConst)) =
      g₁ (W₁ (S_s.domRestrict ω))
    congr 1; ext i; congr 2; rw [weightedSum_def]; rfl
  have hG₂tilde_eq : G₂tilde = (g₂ ∘ W₂tilde) ∘ S_sᶜ.domRestrict := by
    ext ω
    simp only [G₂tilde, Ztilde, W₂tilde, Function.comp_apply, Set.domRestrict_apply]
    congr 1
  have hG₁_meas : Measurable G₁ := by
    rw [hG₁_eq]
    exact (hg₁_meas.comp hW₁_meas).comp (Set.measurable_restrict S_s)
  have hG₂tilde_meas : Measurable G₂tilde := by
    rw [hG₂tilde_eq]
    exact (hg₂_meas.comp hW₂tilde_meas).comp (Set.measurable_restrict S_sᶜ)
  have hG₂_meas : Measurable G₂ := by
    refine hg₂_meas.comp (measurable_pi_iff.mpr fun a ↦ ?_)
    exact htoLp_meas.comp
      ((hembed_meas.comp (measurable_weightedSum w m (t a))).prodMk measurable_const)
  have hind : ProbabilityTheory.IndepFun G₁ G₂tilde P := by
    dsimp only [P]
    rw [hG₁_eq, hG₂tilde_eq, twoSidedBernoulliMeasure_def]
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℤ ↦ bernoulliBoolMeasure p hp) disjoint_compl_right).comp
      (hg₁_meas.comp hW₁_meas) (hg₂_meas.comp hW₂tilde_meas)
  let c₁ : ℝ := g₁ (fun _ ↦ WithLp.toLp 1 (embed 0, yConst))
  have hG₁_int : Integrable G₁ P := by
    obtain ⟨B, hB⟩ := (inLambdaOne_iff.mp hg₁).1
    exact Integrable.of_bound hG₁_meas.aestronglyMeasurable B (ae_of_all _ fun ω ↦ hB _)
  have hG₁c_mem : MemLp (fun ω ↦ G₁ ω - c₁) 2 P := by
    obtain ⟨B, hB⟩ := (inLambdaOne_iff.mp hg₁).1
    exact MemLp.of_bound (hG₁_meas.sub measurable_const).aestronglyMeasurable (B + |c₁|)
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using (abs_sub _ _).trans (add_le_add (hB _) le_rfl))
  have hG₂_mem : MemLp G₂ 2 P := by
    obtain ⟨B, hB⟩ := (inLambdaOne_iff.mp hg₂).1
    exact MemLp.of_bound hG₂_meas.aestronglyMeasurable B (ae_of_all _ fun ω ↦ hB _)
  have hG₂t_mem : MemLp G₂tilde 2 P := by
    obtain ⟨B, hB⟩ := (inLambdaOne_iff.mp hg₂).1
    exact MemLp.of_bound hG₂tilde_meas.aestronglyMeasurable B (ae_of_all _ fun ω ↦ hB _)
  have hcov_sub : cov[G₁, G₂; P] = cov[fun ω ↦ G₁ ω - c₁, fun ω ↦ G₂ ω - G₂tilde ω; P] := by
    have hind_sub : ProbabilityTheory.IndepFun (fun ω ↦ G₁ ω - c₁) G₂tilde P :=
      hind.comp (measurable_id.sub measurable_const) measurable_id
    have h0 : cov[fun ω ↦ G₁ ω - c₁, G₂tilde; P] = 0 :=
      hind_sub.covariance_eq_zero hG₁c_mem hG₂t_mem
    rw [← ProbabilityTheory.covariance_sub_const_left hG₁_int c₁]
    rw [ProbabilityTheory.covariance_fun_sub_right hG₁c_mem hG₂_mem hG₂t_mem, h0, sub_zero]
  have hnorm_lp : ∀ a b : ℝ,
      ‖WithLp.toLp 1 (embed a, yConst) - WithLp.toLp 1 (embed b, yConst)‖ = |a - b| := by
    intro a b
    rw [← WithLp.toLp_sub, WithLp.prod_norm_eq_add (by simp)]
    simp [hembed_sub]
  have hA_bd : ∀ ω, |G₁ ω - c₁| ≤ l1TupleLip g₁ * ((u : ℝ) * ∑ j ∈ Finset.range m, w j) := by
    intro ω
    refine (abs_sub_le_l1TupleLip_mul_l1TupleDist hg₁ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (l1TupleLip_nonneg g₁)
    rw [l1TupleDist_def]
    calc ∑ i : Fin u, ‖WithLp.toLp 1 (embed (weightedSum w m ω (s i)), yConst) -
            WithLp.toLp 1 (embed 0, yConst)‖
        = ∑ i : Fin u, |weightedSum w m ω (s i)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa only [sub_zero] using hnorm_lp (weightedSum w m ω (s i)) 0
      _ ≤ ∑ _i : Fin u, ∑ j ∈ Finset.range m, w j := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [weightedSum_def, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
            mul_nonneg (hw j) (by split_ifs <;> norm_num))]
          exact Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · simp
            · simpa using hw j
      _ = (u : ℝ) * ∑ j ∈ Finset.range m, w j := by simp
  have hB_bd : ∀ ω, |G₂ ω - G₂tilde ω| ≤
      l1TupleLip g₂ * ((v : ℝ) * ∑ j ∈ Finset.Ico r m, w j) := by
    intro ω
    refine (abs_sub_le_l1TupleLip_mul_l1TupleDist hg₂ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (l1TupleLip_nonneg g₂)
    rw [l1TupleDist_def]
    calc ∑ a : Fin v, ‖WithLp.toLp 1 (embed (weightedSum w m ω (t a)), yConst) -
            Ztilde ω a‖
        = ∑ a : Fin v, |weightedSum w m ω (t a) -
            ∑ j ∈ Finset.range m, w j *
              if t a - (j : ℤ) ∈ S_sᶜ then
                (if ω (t a - (j : ℤ)) then (1 : ℝ) else 0) else 0| :=
          Finset.sum_congr rfl fun a _ ↦ hnorm_lp _ _
      _ ≤ ∑ _a : Fin v, ∑ j ∈ Finset.Ico r m, w j := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [weightedSum_def, ← Finset.sum_sub_distrib]
          calc |∑ j ∈ Finset.range m, (w j * (if ω (t a - (j : ℤ)) then (1 : ℝ) else 0) -
                  w j * if t a - (j : ℤ) ∈ S_sᶜ then
                    (if ω (t a - (j : ℤ)) then (1 : ℝ) else 0) else 0)|
              ≤ ∑ j ∈ Finset.range m, |w j * (if ω (t a - (j : ℤ)) then (1 : ℝ) else 0) -
                  w j * if t a - (j : ℤ) ∈ S_sᶜ then
                    (if ω (t a - (j : ℤ)) then (1 : ℝ) else 0) else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.Ico r m, w j := by
                rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun j ↦ r ≤ j)]
                have hzero : ∑ j ∈ (Finset.range m).filter (fun j ↦ ¬ r ≤ j),
                    |w j * (if ω (t a - (j : ℤ)) then (1 : ℝ) else 0) -
                      w j * if t a - (j : ℤ) ∈ S_sᶜ then
                        (if ω (t a - (j : ℤ)) then (1 : ℝ) else 0) else 0| = 0 := by
                  refine Finset.sum_eq_zero fun j hj ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_range, not_le] at hj
                  have hmem : t a - (j : ℤ) ∈ S_sᶜ := by
                    rintro ⟨i, hi⟩
                    have hle := hst i a
                    omega
                  simp [hmem]
                rw [hzero, add_zero]
                have hIco : (Finset.range m).filter (fun j ↦ r ≤ j) = Finset.Ico r m := by
                  ext j; simp [and_comm]
                rw [hIco]
                refine Finset.sum_le_sum fun j _ ↦ ?_
                by_cases hmem : t a - (j : ℤ) ∈ S_sᶜ
                · simp [hmem, hw j]
                · simp only [hmem, ite_false, mul_zero, sub_zero, abs_mul, abs_of_nonneg (hw j)]
                  split_ifs <;> simp [hw j]
      _ = (v : ℝ) * ∑ j ∈ Finset.Ico r m, w j := by simp
  have hKA : 0 ≤ l1TupleLip g₁ * ((u : ℝ) * ∑ j ∈ Finset.range m, w j) :=
    mul_nonneg (l1TupleLip_nonneg g₁)
      (mul_nonneg (Nat.cast_nonneg u) (Finset.sum_nonneg fun j _ ↦ hw j))
  rw [hcov_sub]
  refine (covariance_abs_le_two_mul_of_abs_le P (hG₁_meas.sub measurable_const)
    (hG₂_meas.sub hG₂tilde_meas) hKA hA_bd hB_bd).trans_eq ?_
  ring

theorem isPsiWeaklyDependent_windowProcess (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (yConst : ℝ) :
    IsPsiWeaklyDependent (fun t ω ↦ WithLp.toLp 1 (windowProcess m δ yConst t ω))
      (twoSidedBernoulliMeasure p hp) PsiChoice.kappa.psi
      (fun r ↦ if r < m then 2 * ((m : ℝ) * δ) ^ 2 else 0) := by
  rw [isPsiWeaklyDependent_def]
  let ε : ℕ → ℝ := fun r ↦ if r < m then 2 * ((m : ℝ) * δ) ^ 2 else 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases hb : b < m
    · have ha : a < m := lt_of_le_of_lt hab hb
      simp [hb, ha]
    · by_cases ha : a < m
      · simp only [hb, ha, ↓reduceIte]; positivity
      · simp only [hb, ha, ↓reduceIte, le_rfl]
  · intro r; split_ifs <;> positivity
  · exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun r hr ↦ by
      simp [Nat.not_lt.mpr hr]⟩)
  · intro u v g₁ g₂ hg₁ hg₂ s t r _ _ hst
    have hcov := cov_weightedSum_le p hp (fun _ ↦ δ) (fun _ ↦ hδ) m yConst id measurable_id
      (fun _ _ ↦ rfl) g₁ g₂ hg₁ hg₂ s t r hst
    simp_rw [← windowSum_eq_weightedSum] at hcov
    simp only [windowProcess_apply, id_eq] at hcov ⊢
    refine hcov.trans ?_
    rw [PsiChoice.psi_kappa]
    by_cases hrm : r < m
    · have hIco : ∑ _j ∈ Finset.Ico r m, δ ≤ (m : ℝ) * δ := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hδ
        exact_mod_cast (Nat.sub_le m r)
      have hrng : ∑ _j ∈ Finset.range m, δ = (m : ℝ) * δ := by simp
      rw [hrng]
      have hfac : 0 ≤ (u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg u) (Nat.cast_nonneg v))
          (l1TupleLip_nonneg g₁)) (l1TupleLip_nonneg g₂)
      calc 2 * ((m : ℝ) * δ) * (∑ _j ∈ Finset.Ico r m, δ) *
              (u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂
          = (2 * ((m : ℝ) * δ) * (∑ _j ∈ Finset.Ico r m, δ)) *
              ((u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂) := by ring
        _ ≤ (2 * ((m : ℝ) * δ) * ((m : ℝ) * δ)) *
              ((u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂) := by
            refine mul_le_mul_of_nonneg_right ?_ hfac
            exact mul_le_mul_of_nonneg_left hIco (by positivity)
        _ = (u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂ * ε r := by
            simp [ε, hrm]; ring
    · have hIco_empty : Finset.Ico r m = ∅ := Finset.Ico_eq_empty_of_le (Nat.not_lt.mp hrm)
      simp [hIco_empty, hrm]

theorem assumptionA3_windowProcess_one (p : ℝ≥0) (hp : p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (yConst : ℝ) :
    AssumptionA3 (windowProcess 1 δ yConst) (twoSidedBernoulliMeasure p hp)
      PsiChoice.kappa (fun r ↦ if r < 1 then 2 * δ ^ 2 else 0) (2 * δ ^ 2) 1 0 := by
  rw [assumptionA3_def]
  refine ⟨isTwoSidedErgodic_windowProcess p hp 1 δ yConst, ?_, by positivity, by norm_num,
    by norm_num, ?_⟩
  · simpa using isPsiWeaklyDependent_windowProcess p hp 1 hδ yConst
  · intro k
    have hfin : (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ k *
        (if j < 1 then 2 * δ ^ 2 else 0)) =
        fun j : ℕ ↦ if j ∈ ({0} : Finset ℕ) then 2 * δ ^ 2 else 0 := by
      ext j
      cases j with
      | zero => simp
      | succ j => simp
    rw [hfin]
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun j hj ↦ by simp only [hj, ↓reduceIte]), ?_⟩
    rw [tsum_eq_sum (s := {0}) (fun j hj ↦ by simp only [hj, ↓reduceIte])]
    simp

theorem assumptionA3_windowProcess (p : ℝ≥0) (hp : p ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : 0 ≤ δ) (yConst : ℝ) :
    AssumptionA3 (windowProcess m δ yConst) (twoSidedBernoulliMeasure p hp)
      PsiChoice.kappa (fun r ↦ if r < m then 2 * ((m : ℝ) * δ) ^ 2 else 0)
      (2 * (m : ℝ) ^ 3 * δ ^ 2) (m : ℝ) 0 := by
  rw [assumptionA3_def]
  refine ⟨isTwoSidedErgodic_windowProcess p hp m δ yConst,
    isPsiWeaklyDependent_windowProcess p hp m hδ yConst,
    by positivity, Nat.cast_nonneg m, le_rfl, ?_⟩
  intro k
  have hsupp : ∀ j ∉ Finset.range m,
      ((j + 1 : ℕ) : ℝ) ^ k * (if j < m then 2 * ((m : ℝ) * δ) ^ 2 else 0) = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp [hj]
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) ^ k *
          (if j < m then 2 * ((m : ℝ) * δ) ^ 2 else 0)
      ≤ ∑ _j ∈ Finset.range m, (m : ℝ) ^ k * (2 * ((m : ℝ) * δ) ^ 2) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [hj, ↓reduceIte]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k
        exact_mod_cast hj
    _ = (2 * (m : ℝ) ^ 3 * δ ^ 2) * (m : ℝ) ^ k * ((k.factorial : ℝ) ^ (0 : ℝ)) := by
        simp; ring

private lemma sum_Ico_dyadic_le (r m : ℕ) :
    ∑ j ∈ Finset.Ico r m, (2 : ℝ)⁻¹ ^ (j + 1) ≤ if r < m then (2 : ℝ)⁻¹ ^ r else 0 := by
  by_cases hrm : r < m
  · simp only [hrm, ↓reduceIte]
    rw [Finset.sum_Ico_eq_sum_range]
    have hfac : ∑ x ∈ Finset.range (m - r), (2 : ℝ)⁻¹ ^ (r + x + 1) =
        (2 : ℝ)⁻¹ ^ r * ∑ x ∈ Finset.range (m - r), (2 : ℝ)⁻¹ ^ (x + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← pow_add]; ring_nf
    rw [hfac, sum_range_inv_two_pow_succ]
    refine mul_le_of_le_one_right (by positivity) ?_
    have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m - r) := by positivity
    linarith
  · simp only [hrm, ↓reduceIte, Finset.Ico_eq_empty_of_le (Nat.not_lt.mp hrm),
      Finset.sum_empty, le_refl]

private lemma isPsiWeaklyDependent_dyadic_aux {EX : Type*} [NormedAddCommGroup EX]
    [MeasurableSpace EX] [BorelSpace EX] [SecondCountableTopology EX]
    (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (yConst : ℝ)
    (embed : ℝ → EX) (hembed_meas : Measurable embed)
    (hembed_sub : ∀ a b : ℝ, ‖embed a - embed b‖ = |a - b|) :
    IsPsiWeaklyDependent
      (fun t ω ↦ WithLp.toLp 1 (embed (dyadicWindowSum m δ ω t), yConst))
      (twoSidedBernoulliMeasure p hp) PsiChoice.kappa.psi
      (fun r ↦ if r < m then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0) := by
  rw [isPsiWeaklyDependent_def]
  let ε : ℕ → ℝ := fun r ↦ if r < m then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases hb : b < m
    · have ha : a < m := lt_of_le_of_lt hab hb
      simp only [hb, ha, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hab
    · by_cases ha : a < m
      · simp only [hb, ha, ↓reduceIte]; positivity
      · simp only [hb, ha, ↓reduceIte, le_rfl]
  · intro r; split_ifs <;> positivity
  · exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun r hr ↦ by
      simp [Nat.not_lt.mpr hr]⟩)
  · intro u v g₁ g₂ hg₁ hg₂ s t r _ _ hst
    have hcov := cov_weightedSum_le p hp (fun j ↦ δ * (2 : ℝ)⁻¹ ^ (j + 1))
      (fun j ↦ mul_nonneg hδ (by positivity)) m yConst embed hembed_meas hembed_sub
      g₁ g₂ hg₁ hg₂ s t r hst
    simp_rw [← dyadicWindowSum_eq_weightedSum] at hcov
    refine hcov.trans ?_
    rw [PsiChoice.psi_kappa]
    have hsum1 : ∑ j ∈ Finset.range m, δ * (2 : ℝ)⁻¹ ^ (j + 1) ≤ δ := by
      rw [← Finset.mul_sum, sum_range_inv_two_pow_succ]
      refine mul_le_of_le_one_right hδ ?_
      have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
      linarith
    have hsum2 : ∑ j ∈ Finset.Ico r m, δ * (2 : ℝ)⁻¹ ^ (j + 1) ≤
        δ * (if r < m then (2 : ℝ)⁻¹ ^ r else 0) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Ico_dyadic_le r m) hδ
    have hfac : 0 ≤ (u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg u) (Nat.cast_nonneg v))
        (l1TupleLip_nonneg g₁)) (l1TupleLip_nonneg g₂)
    calc 2 * (∑ j ∈ Finset.range m, δ * (2 : ℝ)⁻¹ ^ (j + 1)) *
            (∑ j ∈ Finset.Ico r m, δ * (2 : ℝ)⁻¹ ^ (j + 1)) *
            (u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂
        = (2 * (∑ j ∈ Finset.range m, δ * (2 : ℝ)⁻¹ ^ (j + 1)) *
            (∑ j ∈ Finset.Ico r m, δ * (2 : ℝ)⁻¹ ^ (j + 1))) *
            ((u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂) := by ring
      _ ≤ (2 * δ * (δ * (if r < m then (2 : ℝ)⁻¹ ^ r else 0))) *
            ((u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂) := by
          refine mul_le_mul_of_nonneg_right ?_ hfac
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsum1 zero_le_two) hsum2
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (u : ℝ) * (v : ℝ) * l1TupleLip g₁ * l1TupleLip g₂ * ε r := by
          dsimp only [ε]; split_ifs <;> ring

theorem isPsiWeaklyDependent_dyadicWindowProcess (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (yConst : ℝ) :
    IsPsiWeaklyDependent (fun t ω ↦ WithLp.toLp 1 (dyadicWindowProcess m δ yConst t ω))
      (twoSidedBernoulliMeasure p hp) PsiChoice.kappa.psi
      (fun r ↦ if r < m then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0) := by
  simpa only [dyadicWindowProcess_apply, id_eq] using
    isPsiWeaklyDependent_dyadic_aux p hp m hδ yConst id measurable_id (fun _ _ ↦ rfl)

theorem isPsiWeaklyDependent_dyadicWindowProcessEuc (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (yConst : ℝ) :
    IsPsiWeaklyDependent (fun t ω ↦ WithLp.toLp 1 (dyadicWindowProcessEuc m δ yConst t ω))
      (twoSidedBernoulliMeasure p hp) PsiChoice.kappa.psi
      (fun r ↦ if r < m then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0) := by
  have hembed_cont : Continuous (fun r : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ r) :
      EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have haux := isPsiWeaklyDependent_dyadic_aux p hp m hδ yConst
    (fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) hembed_cont.measurable fun a b ↦ by
      rw [← WithLp.toLp_sub, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Pi.sub_apply,
        Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq_eq_abs (a - b)
  simpa only [dyadicWindowProcessEuc_def] using haux

private lemma pow_succ_le_descFactorial (j k : ℕ) :
    (j + 1) ^ k ≤ Nat.descFactorial (j + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', show j + (k + 1) = (j + k) + 1 by omega, Nat.succ_descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma sum_choose_mul_inv_two_pow_le (k m : ℕ) :
    ∑ j ∈ Finset.range m, ((Nat.choose (j + k) k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j ≤
      2 * (2 : ℝ) ^ k := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one]
    have hgeom : ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ j = 2 * (1 - (2 : ℝ)⁻¹ ^ m) := by
      have h := sum_range_inv_two_pow_succ m
      calc ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ j
          = 2 * ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ']; ring
        _ = 2 * (1 - (2 : ℝ)⁻¹ ^ m) := by rw [h]
    rw [hgeom]
    have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
    linarith
  | succ k ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hhalf : (2 : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (m + 1), ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) *
            (2 : ℝ)⁻¹ ^ j ≤
          ∑ j ∈ Finset.range (m + 1), ((Nat.choose (j + k) k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j := by
        have hLHS : ∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j =
            1 + ∑ j ∈ Finset.range m,
              ((Nat.choose (j + 1 + (k + 1)) (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := by
          rw [Finset.sum_range_succ']
          simp [add_comm]
        have hdrop : ∑ j ∈ Finset.range m,
              ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) ≤
            (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j := by
          rw [Finset.mul_sum, Finset.sum_range_succ]
          refine le_add_of_le_of_nonneg ?_ (by positivity)
          refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [pow_succ']; ring
        have hdiff : ∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j -
            ∑ j ∈ Finset.range m,
              ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) =
            ∑ j ∈ Finset.range (m + 1), ((Nat.choose (j + k) k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j := by
          rw [hLHS, add_sub_assoc, ← Finset.sum_sub_distrib]
          have hterm : ∀ j,
              ((Nat.choose (j + 1 + (k + 1)) (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) -
                ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) =
              ((Nat.choose ((j + 1) + k) k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := fun j ↦ by
            rw [← sub_mul]
            congr 1
            have hch : Nat.choose (j + k + 2) (k + 1) =
                Nat.choose (j + k + 1) k + Nat.choose (j + k + 1) (k + 1) :=
              Nat.choose_succ_succ (j + k + 1) k
            have hcast : ((Nat.choose (j + k + 2) (k + 1) : ℕ) : ℝ) =
                (Nat.choose (j + k + 1) k : ℝ) + (Nat.choose (j + k + 1) (k + 1) : ℝ) := by
              exact_mod_cast hch
            rw [show j + 1 + (k + 1) = j + k + 2 by omega,
              show j + (k + 1) = j + k + 1 by omega, show j + 1 + k = j + k + 1 by omega]
            linarith
          simp_rw [hterm]
          rw [Finset.sum_range_succ']
          simp [add_comm]
        linarith
      have hIH := ih (m + 1)
      have hcomb : (2 : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (m + 1), ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) *
            (2 : ℝ)⁻¹ ^ j ≤ 2 * (2 : ℝ) ^ k := hhalf.trans hIH
      calc ∑ j ∈ Finset.range (m + 1), ((Nat.choose (j + (k + 1)) (k + 1) : ℕ) : ℝ) *
              (2 : ℝ)⁻¹ ^ j
          ≤ 2 * (2 * (2 : ℝ) ^ k) := by linarith
        _ = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ']

theorem tsum_pow_mul_dyadic_decay_le {C : ℝ} (hC : 0 ≤ C) (m k : ℕ) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ k * (if j < m then C * (2 : ℝ)⁻¹ ^ j else 0)) ∧
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ k * (if j < m then C * (2 : ℝ)⁻¹ ^ j else 0) ≤
        (2 * C) * (2 : ℝ) ^ k * ((k.factorial : ℝ) ^ (1 : ℝ)) := by
  have hsupp : ∀ j ∉ Finset.range m,
      ((j + 1 : ℕ) : ℝ) ^ k * (if j < m then C * (2 : ℝ)⁻¹ ^ j else 0) = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp [hj]
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) ^ k *
          (if j < m then C * (2 : ℝ)⁻¹ ^ j else 0)
      ≤ ∑ j ∈ Finset.range m,
          ((k.factorial : ℝ) * ((Nat.choose (j + k) k : ℕ) : ℝ)) * (C * (2 : ℝ)⁻¹ ^ j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [hj, ↓reduceIte]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hnat : (j + 1) ^ k ≤ k.factorial * Nat.choose (j + k) k := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact pow_succ_le_descFactorial j k
        exact_mod_cast hnat
    _ = (C * (k.factorial : ℝ)) *
          ∑ j ∈ Finset.range m, ((Nat.choose (j + k) k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (C * (k.factorial : ℝ)) * (2 * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_inv_two_pow_le k m) (by positivity)
    _ = (2 * C) * (2 : ℝ) ^ k * ((k.factorial : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring

theorem assumptionA3_dyadicWindowProcess (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (yConst : ℝ) :
    AssumptionA3 (dyadicWindowProcess m δ yConst) (twoSidedBernoulliMeasure p hp)
      PsiChoice.kappa (fun r ↦ if r < m then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0)
      (4 * δ ^ 2) 2 1 := by
  rw [assumptionA3_def]
  refine ⟨isTwoSidedErgodic_dyadicWindowProcess p hp m δ yConst,
    isPsiWeaklyDependent_dyadicWindowProcess p hp m hδ yConst,
    by positivity, by norm_num, by norm_num, fun k ↦ ?_⟩
  have h := tsum_pow_mul_dyadic_decay_le (C := 2 * δ ^ 2) (by positivity) m k
  simpa only [show 2 * (2 * δ ^ 2) = 4 * δ ^ 2 by ring] using h

theorem assumptionA3_dyadicWindowProcessEuc (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (yConst : ℝ) :
    AssumptionA3 (dyadicWindowProcessEuc m δ yConst) (twoSidedBernoulliMeasure p hp)
      PsiChoice.kappa (fun r ↦ if r < m then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0)
      (4 * δ ^ 2) 2 1 := by
  rw [assumptionA3_def]
  refine ⟨isTwoSidedErgodic_dyadicWindowProcessEuc p hp m δ yConst,
    isPsiWeaklyDependent_dyadicWindowProcessEuc p hp m hδ yConst,
    by positivity, by norm_num, by norm_num, fun k ↦ ?_⟩
  have h := tsum_pow_mul_dyadic_decay_le (C := 2 * δ ^ 2) (by positivity) m k
  simpa only [show 2 * (2 * δ ^ 2) = 4 * δ ^ 2 by ring] using h

end WeakDependenceAndA3

end Papers.arxiv_2210_00088
