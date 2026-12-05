module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos E. Nikolakakis, Farzin
   Haddadpour, Dionysios S. Kalogerias, Amin Karbasi, "Black-Box Generalization: Stability of
   Zeroth-Order Learning", arXiv:2202.06880 (v1), https://arxiv.org/abs/2202.06880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06880.ZoSSAlgorithm

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Stability and Bounded-Loss Generalization for Single-Query ZoSS

Formalization of the single-query nonconvex and convex conditional stability lemmas and the
bounded-loss decreasing-stepsize generalization theorem from
Nikolakakis, Haddadpour, Kalogerias, and Karbasi,
*Black-Box Generalization: Stability of Zeroth-Order Learning* (`arXiv:2202.06880v1`):

- **Nonconvex and convex ZoSS conditional stability**:
  `lemma3_zoss_stability_nonconvex` and `lemma6_zoss_stability_convex`.
- **Product-measure generalization bridges**:
  `expected_lipschitz_generalization_le` and `expected_eventDeltaZero_split_le`.
- **Nonconvex bounded loss with decreasing stepsize**:
  `theorem1_nonconvex_bounded_decreasing_tight`,
  `theorem1_nonconvex_bounded_decreasing`, and `theorem1_canonical`.

## Source correspondence

- Lemma 3: `lemma3_zoss_stability_nonconvex`.
- Lemma 6 (, Appendix): `lemma6_zoss_stability_convex`.
- Theorem 1:
  `theorem1_nonconvex_bounded_decreasing_tight`,
  `theorem1_nonconvex_bounded_decreasing`, `theorem1_canonical`.

## Formalization Notes

None for single-query ZoSS results in this file.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set PaperLib
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2202_06880

/-! ### Section 1: Nonconvex and Convex ZoSS Conditional Stability (Lemmas 3 and 6) -/

section ConditionalStability

/-- **ZoSS Stability | Nonconvex Loss (Lemma 3):**
for `L`-Lipschitz and `β`-smooth losses `f (·, z)`, nonnegative stepsizes `α t`, and datasets
`S, S'` differing in a single entry `iStar`, conditional on `eventDeltaZero T t₀ iStar I`
(`t₀ ≤ T`), the expected iterate discrepancy satisfies
`E[‖W_T - W'_T‖ | ℰ_{δ_{t₀}}] ≤ ((2 L / n) Γ_K^d + μ β (3 + d)^{3/2}) *`
`∑_{t=t₀+1}^T α_t ∏_{j=t+1}^T (1 + β α_j Γ_K^d (1 - 1 / n))`. -/
theorem lemma3_zoss_stability_nonconvex {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Type*} {d n K T t₀ : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hK : 1 ≤ K) (ht₀ : t₀ ≤ T) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z)) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ α t)
    {S S' : Fin n → Z} {iStar : Fin n} (hdiff : differInOneEntry S S' iStar)
    (w₀ : EuclideanSpace ℝ (Fin d)) {I : ℕ → Ω → Fin n}
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hI_meas : ∀ t : ℕ, Measurable (I t))
    (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
        zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖
        ∂(P[|eventDeltaZero T t₀ iStar I]) ≤
      ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) := by
  have hβ_nn : 0 ≤ β := (hsmooth (S iStar)).nonneg
  let η : ℕ → ℝ := fun t ↦ 1 + β * α t
  have hη : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 ≤ η t :=
    fun t ht ↦ le_add_of_nonneg_right (mul_nonneg hβ_nn (hα t ht))
  have hsame : ∀ t ∈ Finset.Icc (t₀ + 1) T, ∀ z : Z, ∀ w w' : EuclideanSpace ℝ (Fin d),
      ∫ ω, ‖zossStep f K μ_sm (α t) z (fun k ↦ U t k ω) w -
        zossStep f K μ_sm (α t) z (fun k ↦ U t k ω) w'‖ ∂P ≤
        (η t + α t * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * β) * ‖w - w'‖ +
          μ_sm * β * α t * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := fun t ht z w w' ↦
    lemma2_zoss_growth_recursion_same hd hK (hsmooth z) hμ (hα t ht) (hUk_indep t ht)
      (fun k ↦ hU_law t (Finset.Icc_subset_Icc_left (by omega) ht) k) w w'
  have hcond := cond_zossIterate_norm_sub_le hd hn hK ht₀ hsmooth hL_nn hL hμ hα hη hdiff w₀
    hI_meas hU_meas hstep_indep hIU_indep hUk_indep hI_law hU_law hsame
  refine hcond.trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ congrArg (α t * ·) ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [η]
  rw [gammaKd_def]
  ring

/-- Pointwise monotonicity of finite products over integer intervals `Finset.Icc a b`. -/
lemma prod_Icc_le_prod_Icc {a b : ℕ} {f g : ℕ → ℝ}
    (h0 : ∀ j ∈ Finset.Icc a b, 0 ≤ f j) (hle : ∀ j ∈ Finset.Icc a b, f j ≤ g j) :
    ∏ j ∈ Finset.Icc a b, f j ≤ ∏ j ∈ Finset.Icc a b, g j := by
  induction b with
  | zero =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [Finset.Icc_self, Finset.prod_singleton]
      exact hle 0 (Finset.left_mem_Icc.2 le_rfl)
    · have hempty : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hempty]
  | succ k ih =>
    by_cases hak : a ≤ k.succ
    · have hsplit : Finset.Icc a k.succ = insert k.succ (Finset.Icc a k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k.succ ∉ Finset.Icc a k := by simp
      rw [hsplit, Finset.prod_insert hnot, Finset.prod_insert hnot]
      have hsub : Finset.Icc a k ⊆ Finset.Icc a k.succ :=
        Finset.Icc_subset_Icc_right (Nat.le_succ k)
      exact mul_le_mul
        (hle k.succ (Finset.right_mem_Icc.2 hak))
        (ih (fun j hj ↦ h0 j (hsub hj)) (fun j hj ↦ hle j (hsub hj)))
        (Finset.prod_nonneg fun j hj ↦ h0 j (hsub hj))
        ((h0 k.succ (Finset.right_mem_Icc.2 hak)).trans
          (hle k.succ (Finset.right_mem_Icc.2 hak)))
    · have hempty : Finset.Icc a k.succ = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hempty]

/-- **ZoSS Stability | Convex Loss (Lemma 6, Appendix):**
for convex, `L`-Lipschitz, `β`-smooth losses `f (·, z)`, stepsizes `0 ≤ α t` with `α t * β ≤ 2`,
and datasets `S, S'` differing in one entry `iStar`, conditional on `eventDeltaZero T t₀ iStar I`
(`t₀ ≤ T`), the expected iterate discrepancy satisfies
`E[‖W_T - W'_T‖ | ℰ_{δ_{t₀}}] ≤ ((2 L / n) Γ_K^d + μ β (3 + d)^{3/2}) *`
`∑_{t=t₀+1}^T α_t ∏_{j=t+1}^T (1 + β α_j √((3 d - 1) / K))`. -/
theorem lemma6_zoss_stability_convex {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Type*} {d n K T t₀ : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hK : 1 ≤ K) (ht₀ : t₀ ≤ T) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z)) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ α t)
    (hαβ : ∀ t ∈ Finset.Icc (t₀ + 1) T, α t * β ≤ 2) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (w₀ : EuclideanSpace ℝ (Fin d)) {I : ℕ → Ω → Fin n}
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hI_meas : ∀ t : ℕ, Measurable (I t))
    (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
        zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖
        ∂(P[|eventDeltaZero T t₀ iStar I]) ≤
      ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) := by
  have hβ_nn : 0 ≤ β := (hsmooth (S iStar)).nonneg
  have hC₀_nn : 0 ≤ (2 * L / (n : ℝ)) * gammaKd d K +
      μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
    have hγ := one_le_gammaKd d K; positivity
  have hsame : ∀ t ∈ Finset.Icc (t₀ + 1) T, ∀ z : Z, ∀ w w' : EuclideanSpace ℝ (Fin d),
      ∫ ω, ‖zossStep f K μ_sm (α t) z (fun k ↦ U t k ω) w -
        zossStep f K μ_sm (α t) z (fun k ↦ U t k ω) w'‖ ∂P ≤
        (1 + α t * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * β) * ‖w - w'‖ +
          μ_sm * β * α t * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := fun t ht z w w' ↦
    lemma2_zoss_growth_recursion_same_convex hd hK (hconv z) (hsmooth z) hμ (hα t ht)
      (hαβ t ht) (hUk_indep t ht)
      (fun k ↦ hU_law t (Finset.Icc_subset_Icc_left (by omega) ht) k) w w'
  have hcond := cond_zossIterate_norm_sub_le hd hn hK ht₀ hsmooth hL_nn hL hμ hα
    (fun _ _ ↦ le_rfl) hdiff w₀ hI_meas hU_meas hstep_indep hIU_indep hUk_indep hI_law hU_law
    hsame
  refine hcond.trans (mul_le_mul_of_nonneg_left ?_ hC₀_nn)
  refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (hα t ht)
  refine prod_Icc_le_prod_Icc (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hj_mem : j ∈ Finset.Icc (t₀ + 1) T :=
      Finset.Icc_subset_Icc_left (Nat.le_trans (Finset.mem_Icc.1 ht).1 (Nat.le_succ t)) hj
    have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.one_le_cast.2 hn) (by positivity)
    have h1 : 0 ≤
        (1 - 1 / (n : ℝ)) * α j * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 h1n) (hα j hj_mem)) hβ_nn)
        (Real.sqrt_nonneg _)
    linarith
  · have hj_mem : j ∈ Finset.Icc (t₀ + 1) T :=
      Finset.Icc_subset_Icc_left (Nat.le_trans (Finset.mem_Icc.1 ht).1 (Nat.le_succ t)) hj
    have hdiv_nn : 0 ≤
        (1 / (n : ℝ)) * (α j * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) :=
      mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (hα j hj_mem) hβ_nn) (Real.sqrt_nonneg _))
    linarith

end ConditionalStability

/-! ### Section 2: Measurability, Envelope Integrability, and Product Bridges -/

section TrajectoryEnvelopes

lemma zossBCoef_le {n : ℕ} {L μ_sm β c Γ d_dim : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hβ : 0 < β) (hd_pos : 0 < d_dim)
    (hμ_le : μ_sm ≤ c * L * Γ / ((n : ℝ) * β * d_dim)) :
    (2 * L / (n : ℝ)) * Γ + μ_sm * β * d_dim ≤ (2 + c) * L * Γ / (n : ℝ) := by
  have hden_pos : 0 < (n : ℝ) * β * d_dim := mul_pos (mul_pos hn_pos hβ) hd_pos
  have h1 : μ_sm * ((n : ℝ) * β * d_dim) ≤ c * L * Γ := (le_div_iff₀ hden_pos).1 hμ_le
  have h2 : μ_sm * β * d_dim ≤ c * L * Γ / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; linarith
  linarith [show (2 * L / (n : ℝ)) * Γ + c * L * Γ / (n : ℝ) =
    (2 + c) * L * Γ / (n : ℝ) by ring]

private lemma measurable_zossIterate_prod {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {d n K : ℕ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (μ_sm : ℝ) (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {I : ℕ → Ω → Fin n}
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hI : ∀ t : ℕ, Measurable (I t))
    (hU : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k)) (t : ℕ) :
    Measurable (fun q : (Fin n → Z) × Ω ↦
      zossIterate f K μ_sm α q.1 w₀ (fun s ↦ I s q.2) (fun s k ↦ U s k q.2) t) := by
  induction t with
  | zero => simpa only [zossIterate_zero] using measurable_const
  | succ s ih =>
    have hsel : Measurable (fun q : (Fin n → Z) × Ω ↦ q.1 (I (s + 1) q.2)) := by
      intro V hV
      have hpre : (fun q : (Fin n → Z) × Ω ↦ q.1 (I (s + 1) q.2)) ⁻¹' V =
          ⋃ i : Fin n, ((fun q : (Fin n → Z) × Ω ↦ q.1 i) ⁻¹' V) ∩
            ((fun q : (Fin n → Z) × Ω ↦ I (s + 1) q.2) ⁻¹' {i}) := by
        ext q; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun i ↦
        ((measurable_pi_apply i).comp measurable_fst hV).inter
          ((hI (s + 1)).comp measurable_snd (measurableSet_singleton i))
    have hdir : Measurable (fun q : (Fin n → Z) × Ω ↦ fun k : Fin K ↦ U (s + 1) k q.2) :=
      measurable_pi_iff.2 fun k ↦ (hU (s + 1) k).comp measurable_snd
    exact measurable_zossStep_comp hf μ_sm (α (s + 1)) hsel hdir ih

private lemma measurable_replaceCoord_prod {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {n : ℕ} (i : Fin n) :
    Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦
      (Optimization.replaceCoord p.1.1 i p.2, p.1.2)) := by
  have hcoord : Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦
      Optimization.replaceCoord p.1.1 i p.2) :=
    measurable_pi_iff.2 fun j ↦ by
      by_cases hj : j = i
      · subst hj
        have heq : (fun p : ((Fin n → Z) × Ω) × Z ↦
            Optimization.replaceCoord p.1.1 j p.2 j) = Prod.snd := by
          ext p; simp [Optimization.replaceCoord_apply]
        rw [heq]; exact measurable_snd
      · have heq : (fun p : ((Fin n → Z) × Ω) × Z ↦
            Optimization.replaceCoord p.1.1 i p.2 j) =
            (fun S : Fin n → Z ↦ S j) ∘ Prod.fst ∘ Prod.fst := by
          ext p; simp [Optimization.replaceCoord_apply, Function.update_of_ne hj]
        rw [heq]; exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
  exact hcoord.prodMk (measurable_snd.comp measurable_fst)

private noncomputable def zossNormEnvelope {Ω : Type*} {d K : ℕ} (T : ℕ) (L : ℝ) (α : ℕ → ℝ)
    (U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.Icc 1 T, (|α s| * L / (K : ℝ)) * ∑ k : Fin K, ‖U s k ω‖ ^ 2

private lemma norm_zossIterate_sub_initial_le' {Ω Z : Type*} {d n K : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L μ_sm : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d))
    (I : ℕ → Ω → Fin n) (U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d))
    {t T : ℕ} (ht : t ≤ T) (ω : Ω) :
    ‖zossIterate f K μ_sm α S w₀ (fun s ↦ I s ω) (fun s k ↦ U s k ω) t - w₀‖ ≤
      zossNormEnvelope T L α U ω := by
  have hstep : ∀ s : ℕ, ∀ w : EuclideanSpace ℝ (Fin d),
      ‖zossStep f K μ_sm (α (s + 1)) (S (I (s + 1) ω)) (fun k ↦ U (s + 1) k ω) w - w₀‖ ≤
        ‖w - w₀‖ + (|α (s + 1)| * L / (K : ℝ)) * ∑ k : Fin K, ‖U (s + 1) k ω‖ ^ 2 := by
    intro s w
    have hsub : zossStep f K μ_sm (α (s + 1)) (S (I (s + 1) ω)) (fun k ↦ U (s + 1) k ω) w - w₀ =
        (w - w₀) - α (s + 1) •
          zossDir f K μ_sm w (S (I (s + 1) ω)) (fun k ↦ U (s + 1) k ω) := by
      rw [zossStep_apply]; abel
    rw [hsub]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs, zossDir_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ k : Fin K, ((f (w + μ_sm • U (s + 1) k ω) (S (I (s + 1) ω)) -
        f w (S (I (s + 1) ω))) / μ_sm) • U (s + 1) k ω‖ ≤
        L * ∑ k : Fin K, ‖U (s + 1) k ω‖ ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hμ.le]
      have hlip := hL (S (I (s + 1) ω)) (w + μ_sm • U (s + 1) k ω) w
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le] at hlip
      have hdiv : |f (w + μ_sm • U (s + 1) k ω) (S (I (s + 1) ω)) -
          f w (S (I (s + 1) ω))| / μ_sm ≤ L * ‖U (s + 1) k ω‖ :=
        (div_le_iff₀ hμ).2 (hlip.trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum (by positivity)) (abs_nonneg _)).trans_eq (by ring)
  have hprefix : ∀ r : ℕ,
      ‖zossIterate f K μ_sm α S w₀ (fun s ↦ I s ω) (fun s k ↦ U s k ω) r - w₀‖ ≤
        ∑ s ∈ Finset.Icc 1 r, (|α s| * L / (K : ℝ)) * ∑ k : Fin K, ‖U s k ω‖ ^ 2 := by
    intro r
    induction r with
    | zero => simp [zossIterate_zero]
    | succ s ih =>
      rw [zossIterate_succ]
      have hs := (hstep s _).trans (add_le_add_left ih _)
      refine hs.trans_eq ?_
      have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
  refine (hprefix t).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right ht) fun s _ _ ↦ ?_)
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

private lemma integrable_zossNormEnvelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K : ℕ} (T : ℕ) (L : ℝ) (α : ℕ → ℝ)
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    Integrable (zossNormEnvelope T L α U) P := by
  refine integrable_finsetSum (Finset.Icc 1 T) fun s hs ↦ ?_
  refine (integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul _
  exact (hU_law s hs k).integrable_fun_comp (ProbabilityTheory.integrable_norm_pow_stdGaussian 2)

private lemma integrable_zoss_triple {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K : ℕ} (T : ℕ) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {L μ_sm : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    let M : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
    let μ : Measure (((Fin n → Z) × Ω) × Z) := (M.prod P).prod D
    let Alg : (Fin n → Z) → Ω → EuclideanSpace ℝ (Fin d) :=
      fun S ω ↦ zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T
    Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) p.2) μ ∧
      (∀ i : Fin n,
        Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) (p.1.1 i)) μ) ∧
      (∀ i : Fin n, Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦
        ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖) μ) ∧
      (∀ i : Fin n, ∀ S : Fin n → Z, Integrable (fun q : Ω × Z ↦
        ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖) (P.prod D)) := by
  intro M μ Alg
  have hM_prob : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  have hMP_prob : IsProbabilityMeasure (M.prod P) := by infer_instance
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hPD_prob : IsProbabilityMeasure (P.prod D) := by infer_instance
  have hAlg_meas : Measurable (Function.uncurry Alg) :=
    measurable_zossIterate_prod hf_meas μ_sm α w₀ hI_meas hU_meas T
  have hEnv_P : Integrable (zossNormEnvelope T L α U) P :=
    integrable_zossNormEnvelope T L α hU_law
  have hEnv_μ : Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦ zossNormEnvelope T L α U p.1.2) μ :=
    (hEnv_P.comp_snd (μ := M)).comp_fst (ν := D)
  have hAlg_bound : ∀ (S : Fin n → Z) (ω : Ω), ‖Alg S ω - w₀‖ ≤ zossNormEnvelope T L α U ω :=
    fun S ω ↦ norm_zossIterate_sub_initial_le' hL_nn hL hμ α S w₀ I U le_rfl ω
  have hf_bound : ∀ (w : EuclideanSpace ℝ (Fin d)) (z : Z),
      |f w z| ≤ |f w₀ z| + L * ‖w - w₀‖ := fun w z ↦ by
    have htri : |f w z| ≤ |f w z - f w₀ z| + |f w₀ z| := by
      simpa only [sub_zero] using abs_sub_le (f w z) (f w₀ z) 0
    linarith [hL z w w₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have haesm : AEStronglyMeasurable
        (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) p.2) μ :=
      (hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    have hdom : Integrable
        (fun p : ((Fin n → Z) × Ω) × Z ↦ |f w₀ p.2| + L * zossNormEnvelope T L α U p.1.2) μ :=
      (hf₀_int.abs.comp_snd (μ := M.prod P)).add (hEnv_μ.const_mul L)
    refine hdom.mono' haesm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf_bound (Alg p.1.1 p.1.2) p.2
    have h2 : L * ‖Alg p.1.1 p.1.2 - w₀‖ ≤ L * zossNormEnvelope T L α U p.1.2 :=
      mul_le_mul_of_nonneg_left (hAlg_bound p.1.1 p.1.2) hL_nn
    linarith
  · intro i
    have hpi : Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦ p.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have haesm : AEStronglyMeasurable
        (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) (p.1.1 i)) μ :=
      (hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk hpi)).aestronglyMeasurable
    have hf₀_M : Integrable (fun S : Fin n → Z ↦ |f w₀ (S i)|) M :=
      (measurePreserving_eval (fun _ : Fin n ↦ D) i).integrable_comp_of_integrable hf₀_int.abs
    have hdom : Integrable
        (fun p : ((Fin n → Z) × Ω) × Z ↦ |f w₀ (p.1.1 i)| + L * zossNormEnvelope T L α U p.1.2)
        μ :=
      ((hf₀_M.comp_fst (ν := P)).comp_fst (ν := D)).add (hEnv_μ.const_mul L)
    refine hdom.mono' haesm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf_bound (Alg p.1.1 p.1.2) (p.1.1 i)
    have h2 : L * ‖Alg p.1.1 p.1.2 - w₀‖ ≤ L * zossNormEnvelope T L α U p.1.2 :=
      mul_le_mul_of_nonneg_left (hAlg_bound p.1.1 p.1.2) hL_nn
    linarith
  · intro i
    have haesm : AEStronglyMeasurable (fun p : ((Fin n → Z) × Ω) × Z ↦
        ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖) μ :=
      ((hAlg_meas.comp measurable_fst).sub
        (hAlg_meas.comp (measurable_replaceCoord_prod i))).norm.aestronglyMeasurable
    refine (hEnv_μ.const_mul 2).mono' haesm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have htri : ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖ ≤
        ‖Alg p.1.1 p.1.2 - w₀‖ + ‖Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2 - w₀‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (Alg p.1.1 p.1.2 - w₀) (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2 - w₀)
    linarith [hAlg_bound p.1.1 p.1.2, hAlg_bound (Optimization.replaceCoord p.1.1 i p.2) p.1.2]
  · intro i S
    have hrep_S : Measurable (fun q : Ω × Z ↦ (Optimization.replaceCoord S i q.2, q.1)) := by
      have hcoord : Measurable (fun q : Ω × Z ↦ Optimization.replaceCoord S i q.2) :=
        measurable_pi_iff.2 fun j ↦ by
          by_cases hj : j = i
          · subst hj
            have heq : (fun q : Ω × Z ↦ Optimization.replaceCoord S j q.2 j) = Prod.snd := by
              ext q; simp [Optimization.replaceCoord_apply]
            rw [heq]; exact measurable_snd
          · have heq : (fun q : Ω × Z ↦ Optimization.replaceCoord S i q.2 j) =
                fun _ ↦ S j := by
              ext q; simp [Optimization.replaceCoord_apply, Function.update_of_ne hj]
            rw [heq]; exact measurable_const
      exact hcoord.prodMk measurable_fst
    have hAlg_S : Measurable (fun q : Ω × Z ↦ Alg S q.1) :=
      hAlg_meas.comp (measurable_const.prodMk measurable_fst)
    have haesm : AEStronglyMeasurable (fun q : Ω × Z ↦
        ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖) (P.prod D) :=
      (hAlg_S.sub (hAlg_meas.comp hrep_S)).norm.aestronglyMeasurable
    refine ((hEnv_P.comp_fst (ν := D)).const_mul 2).mono' haesm (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have htri : ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖ ≤
        ‖Alg S q.1 - w₀‖ + ‖Alg (Optimization.replaceCoord S i q.2) q.1 - w₀‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (Alg S q.1 - w₀) (Alg (Optimization.replaceCoord S i q.2) q.1 - w₀)
    linarith [hAlg_bound S q.1, hAlg_bound (Optimization.replaceCoord S i q.2) q.1]

/-- **Fubini Product Generalization Bridge for Lipschitzean Losses:**
bounds `|ε_gen|` on `((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D` by `L * B_stab` whenever
expected parameter sensitivity between single-entry-differing datasets `S, S'` under `P` is bounded
by `B_stab ≥ 0`. -/
lemma expected_lipschitz_generalization_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K : ℕ} (hn : 1 ≤ n) (T : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {L μ_sm : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (B_stab : ℝ)
    (h_stab : ∀ S S' : Fin n → Z, ∀ iStar : Fin n, differInOneEntry S S' iStar →
      ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
          zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖ ∂P ≤ B_stab) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      L * B_stab := by
  set M : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
  set μ : Measure (((Fin n → Z) × Ω) × Z) := (M.prod P).prod D
  have hM_prob : IsProbabilityMeasure M := inferInstance
  have hMP_prob : IsProbabilityMeasure (M.prod P) := inferInstance
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  obtain ⟨h_int, h_emp_int, h_norm_int, h_pair_int⟩ :=
    integrable_zoss_triple T hf_meas hL_nn hL hμ α w₀ hf₀_int hI_meas hU_meas hU_law
  let Alg : (Fin n → Z) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun S ω ↦ zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T
  have hAlg_meas : Measurable (Function.uncurry Alg) :=
    measurable_zossIterate_prod hf_meas μ_sm α w₀ hI_meas hU_meas T
  have h_loss_meas : Measurable
      (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) p.2) :=
    hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk measurable_snd)
  have hunif := Optimization.abs_expected_generalizationError_le_of_uniformStability_pi
    (loss := fun z w ↦ f w z) (Alg := Alg) hn h_loss_meas h_int h_emp_int
  have hcoord : ∀ i : Fin n,
      ∫ p : ((Fin n → Z) × Ω) × Z,
          |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
            f (Alg p.1.1 p.1.2) (p.1.1 i)| ∂μ ≤ L * B_stab := by
    intro i
    have hpi : Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦ p.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hΔ_int : Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦
        |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
          f (Alg p.1.1 p.1.2) (p.1.1 i)|) μ := by
      have haesm : AEStronglyMeasurable (fun p : ((Fin n → Z) × Ω) × Z ↦
          |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
            f (Alg p.1.1 p.1.2) (p.1.1 i)|) μ :=
        (continuous_abs.measurable.comp
          ((hf_meas.comp ((hAlg_meas.comp (measurable_replaceCoord_prod i)).prodMk hpi)).sub
            (hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk hpi)))).aestronglyMeasurable
      refine ((h_norm_int i).const_mul L).mono' haesm (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (hL (p.1.1 i) _ _).trans_eq (by rw [norm_sub_rev])
    have hmono :
        ∫ p : ((Fin n → Z) × Ω) × Z,
            |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
              f (Alg p.1.1 p.1.2) (p.1.1 i)| ∂μ ≤
          L * ∫ p : ((Fin n → Z) × Ω) × Z,
            ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖ ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hΔ_int ((h_norm_int i).const_mul L) fun p ↦
        (hL (p.1.1 i) _ _).trans_eq (by rw [norm_sub_rev])
    have hinner :
        ∫ p : ((Fin n → Z) × Ω) × Z,
            ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖ ∂μ ≤ B_stab := by
      rw [integral_prod _ (h_norm_int i), integral_prod _ (h_norm_int i).integral_prod_left]
      have hS : ∀ S : Fin n → Z,
          ∫ ω, ∫ z', ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖ ∂D ∂P ≤ B_stab := by
        intro S
        have hswap : ∫ ω, ∫ z', ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖ ∂D ∂P =
            ∫ z', ∫ ω, ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖ ∂P ∂D :=
          (integral_prod
            (fun q : Ω × Z ↦ ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖)
            (h_pair_int i S)).symm.trans
          (integral_prod_symm
            (fun q : Ω × Z ↦ ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖)
            (h_pair_int i S))
        rw [hswap]
        have hz' : ∀ z' : Z,
            ∫ ω, ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖ ∂P ≤ B_stab := fun z' ↦
          h_stab S (Optimization.replaceCoord S i z') i (differInOneEntry_replaceCoord S i z')
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
          norm_nonneg _) (integrable_const B_stab) (Eventually.of_forall hz')).trans_eq ?_
        rw [integral_const, probReal_univ, one_smul]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
        integral_nonneg fun _ ↦ norm_nonneg _) (integrable_const B_stab)
        (Eventually.of_forall hS)).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    exact hmono.trans (mul_le_mul_of_nonneg_left hinner hL_nn)
  refine hunif.trans ?_
  have hsum : (1 / (n : ℝ)) * ∑ i : Fin n,
      ∫ p : ((Fin n → Z) × Ω) × Z,
        |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
          f (Alg p.1.1 p.1.2) (p.1.1 i)| ∂μ ≤
      (1 / (n : ℝ)) * ∑ _i : Fin n, (L * B_stab) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i) (by positivity)
  refine hsum.trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- **Time-Splitting Product Generalization Bridge for `[0, 1]`-Bounded Lipschitzean Losses:**
splits each coordinate replacement over the burn-in event `eventDeltaZero T t₀ i I` and its
complement, bounding `|ε_gen|` by `(t₀ : ℝ) / (n : ℝ) + L * B_cond`. -/
lemma expected_eventDeltaZero_split_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {d n K T t₀ : ℕ} (hn : 1 ≤ n) (ht₀ : t₀ ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hf_bound : ∀ w z, 0 ≤ f w z ∧ f w z ≤ 1)
    {L μ_sm : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {P : Measure Ω} {D : Measure Z}
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hI_indep : iIndepFun I P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    [IsProbabilityMeasure P] [IsProbabilityMeasure D]
    (B_cond : ℝ)
    (h_cond_stab : ∀ S S' : Fin n → Z, ∀ iStar : Fin n, differInOneEntry S S' iStar →
      ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
          zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖
          ∂(P[|eventDeltaZero T t₀ iStar I]) ≤ B_cond) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      (t₀ : ℝ) / (n : ℝ) + L * B_cond := by
  set M : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
  set μ : Measure (((Fin n → Z) × Ω) × Z) := (M.prod P).prod D
  have hM_prob : IsProbabilityMeasure M := inferInstance
  have hMP_prob : IsProbabilityMeasure (M.prod P) := inferInstance
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hPD_prob : IsProbabilityMeasure (P.prod D) := inferInstance
  have hf₀_int : Integrable (fun z ↦ f w₀ z) D :=
    Integrable.of_bound (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hf_bound w₀ z).1]; exact (hf_bound w₀ z).2)
  obtain ⟨h_int, h_emp_int, h_norm_int, h_pair_int⟩ :=
    integrable_zoss_triple T hf_meas hL_nn hL hμ α w₀ hf₀_int hI_meas hU_meas hU_law
  let Alg : (Fin n → Z) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun S ω ↦ zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T
  have hAlg_meas : Measurable (Function.uncurry Alg) :=
    measurable_zossIterate_prod hf_meas μ_sm α w₀ hI_meas hU_meas T
  have h_loss_meas : Measurable
      (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) p.2) :=
    hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk measurable_snd)
  have hunif := Optimization.abs_expected_generalizationError_le_of_uniformStability_pi
    (loss := fun z w ↦ f w z) (Alg := Alg) hn h_loss_meas h_int h_emp_int
  have hE₀_meas : ∀ i : Fin n, MeasurableSet (eventDeltaZero T t₀ i I) := fun i ↦ by
    rw [eventDeltaZero_eq_biInter ht₀ i I]
    exact Finset.measurableSet_biInter (Finset.Icc 1 t₀) fun t _ ↦
      (hI_meas t) (measurableSet_singleton i).compl
  have hcoord : ∀ i : Fin n,
      ∫ p : ((Fin n → Z) × Ω) × Z,
          |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
            f (Alg p.1.1 p.1.2) (p.1.1 i)| ∂μ ≤
        (t₀ : ℝ) / (n : ℝ) + L * B_cond := by
    intro i
    let E₀ : Set Ω := eventDeltaZero T t₀ i I
    let E : Set (((Fin n → Z) × Ω) × Z) := {p | p.1.2 ∈ E₀}
    have hE_meas : MeasurableSet E := (hE₀_meas i).preimage (measurable_snd.comp measurable_fst)
    let Δ : (((Fin n → Z) × Ω) × Z) → ℝ := fun p ↦
      |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
        f (Alg p.1.1 p.1.2) (p.1.1 i)|
    have hpi : Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦ p.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hΔ_int : Integrable Δ μ := by
      have haesm : AEStronglyMeasurable Δ μ :=
        (continuous_abs.measurable.comp
          ((hf_meas.comp ((hAlg_meas.comp (measurable_replaceCoord_prod i)).prodMk hpi)).sub
            (hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk hpi)))).aestronglyMeasurable
      exact Integrable.of_bound haesm 1 (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_sub_le_of_nonneg_of_le (hf_bound _ _).1 (hf_bound _ _).2
          (hf_bound _ _).1 (hf_bound _ _).2)
    have hsplit : ∫ p, Δ p ∂μ = (∫ p in E, Δ p ∂μ) + (∫ p in Eᶜ, Δ p ∂μ) :=
      (integral_add_compl hE_meas hΔ_int).symm
    have hbad : ∫ p in Eᶜ, Δ p ∂μ ≤ (t₀ : ℝ) / (n : ℝ) := by
      have h1 : ∫ p in Eᶜ, Δ p ∂μ ≤ ∫ _ in Eᶜ, (1 : ℝ) ∂μ :=
        setIntegral_mono_on hΔ_int.integrableOn integrableOn_const hE_meas.compl fun p _ ↦
          abs_sub_le_of_nonneg_of_le (hf_bound _ _).1 (hf_bound _ _).2
            (hf_bound _ _).1 (hf_bound _ _).2
      have hmp_snd : MeasurePreserving (fun p : ((Fin n → Z) × Ω) × Z ↦ p.1.2) μ P :=
        measurePreserving_snd.comp measurePreserving_fst
      have hEc_eq : Eᶜ = (fun p : ((Fin n → Z) × Ω) × Z ↦ p.1.2) ⁻¹' E₀ᶜ := rfl
      have hprob_Ec : μ.real Eᶜ = P.real E₀ᶜ := by
        rw [measureReal_def, measureReal_def, hEc_eq,
          hmp_snd.measure_preimage (hE₀_meas i).compl.nullMeasurableSet]
      have hbadP := prob_compl_eventDeltaZero_le hn ht₀ i hI_meas hI_indep
        (fun t ht ↦ hI_law t (Finset.Icc_subset_Icc_right ht₀ ht))
      rw [setIntegral_const, smul_eq_mul, mul_one, hprob_Ec] at h1
      exact h1.trans hbadP
    have hgood : ∫ p in E, Δ p ∂μ ≤ L * B_cond := by
      let N : (((Fin n → Z) × Ω) × Z) → ℝ := fun p ↦
        ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖
      have h1 : ∫ p in E, Δ p ∂μ ≤ ∫ p in E, L * N p ∂μ :=
        setIntegral_mono_on hΔ_int.integrableOn ((h_norm_int i).const_mul L).integrableOn hE_meas
          fun p _ ↦ (hL (p.1.1 i) _ _).trans_eq (by rw [norm_sub_rev])
      have h2 : ∫ p in E, L * N p ∂μ = L * ∫ p in E, N p ∂μ := integral_const_mul _ _
      have hind_eq : ∫ p in E, N p ∂μ = ∫ p, E.indicator N p ∂μ :=
        (integral_indicator hE_meas).symm
      have hind_split : ∀ p : ((Fin n → Z) × Ω) × Z,
          E.indicator N p = E₀.indicator (fun ω ↦
            ‖Alg p.1.1 ω - Alg (Optimization.replaceCoord p.1.1 i p.2) ω‖) p.1.2 := fun p ↦ by
        by_cases hp : p.1.2 ∈ E₀
        · have hpE : p ∈ E := hp
          simp [hpE, hp, N]
        · have hpE : p ∉ E := hp
          simp [hpE, hp]
      have hint_ind : Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦ E₀.indicator (fun ω ↦
          ‖Alg p.1.1 ω - Alg (Optimization.replaceCoord p.1.1 i p.2) ω‖) p.1.2) μ := by
        simpa only [← hind_split] using (h_norm_int i).indicator hE_meas
      have hinner_int : ∫ p : ((Fin n → Z) × Ω) × Z, E₀.indicator (fun ω ↦
          ‖Alg p.1.1 ω - Alg (Optimization.replaceCoord p.1.1 i p.2) ω‖) p.1.2 ∂μ ≤ B_cond := by
        have hS : ∀ S : Fin n → Z,
            ∫ ω, ∫ z', E₀.indicator (fun ω ↦
              ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖) ω ∂D ∂P ≤ B_cond := by
          intro S
          let F_S : Ω → Z → ℝ := fun ω z' ↦
            ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖
          have hind_pull : ∀ ω : Ω,
              (∫ z', E₀.indicator (fun x ↦ F_S x z') ω ∂D) =
                E₀.indicator (fun ω ↦ ∫ z', F_S ω z' ∂D) ω := by
            intro ω
            by_cases hω : ω ∈ E₀
            · rw [Set.indicator_of_mem hω]
              refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
              exact Set.indicator_of_mem hω _
            · rw [Set.indicator_of_notMem hω]
              exact (integral_congr_ae (Eventually.of_forall fun z' ↦
                Set.indicator_of_notMem hω _)).trans (integral_zero (α := Z) (G := ℝ) (μ := D))
          have hind_pull_fn :
              (fun ω ↦ ∫ z', E₀.indicator (fun ω ↦ F_S ω z') ω ∂D) =
                E₀.indicator (fun ω ↦ ∫ z', F_S ω z' ∂D) := funext hind_pull
          rw [hind_pull_fn, integral_indicator (hE₀_meas i)]
          have hcond_eq : ∫ ω in E₀, (∫ z', F_S ω z' ∂D) ∂P =
              (P.real E₀) * ∫ ω, (∫ z', F_S ω z' ∂D) ∂(P[|E₀]) := by
            rw [ProbabilityTheory.cond, integral_smul_measure]
            by_cases h0 : P E₀ = 0
            · simp [h0, Measure.restrict_eq_zero.2 h0]
            · have hr0 : P.real E₀ ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top P E₀⟩
              rw [ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ hr0, one_mul]
          have hswap_cond :
              ∫ ω, (∫ z', F_S ω z' ∂D) ∂(P[|E₀]) = ∫ z', (∫ ω, F_S ω z' ∂(P[|E₀])) ∂D := by
            have h_pair_cond : Integrable (Function.uncurry F_S) ((P[|E₀]).prod D) := by
              by_cases h0 : P E₀ = 0
              · have hcond0 : P[|E₀] = 0 := by simp [ProbabilityTheory.cond, h0]
                rw [hcond0, Measure.zero_prod]
                exact integrable_zero_measure
              · have hc_ne : (P E₀)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
                have h1 : Integrable (Function.uncurry F_S) ((P.restrict E₀).prod D) :=
                  (h_pair_int i S).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
                rw [ProbabilityTheory.cond, Measure.prod_smul_left]
                exact h1.smul_measure hc_ne
            exact (integral_prod (Function.uncurry F_S) h_pair_cond).symm.trans
              (integral_prod_symm (Function.uncurry F_S) h_pair_cond)
          have h1 : ∫ ω, (∫ z', F_S ω z' ∂D) ∂(P[|E₀]) ≤ B_cond := by
            rw [hswap_cond]
            have hz' : ∀ z' : Z, ∫ ω, F_S ω z' ∂(P[|E₀]) ≤ B_cond := fun z' ↦
              h_cond_stab S (Optimization.replaceCoord S i z') i
                (differInOneEntry_replaceCoord S i z')
            refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
              norm_nonneg _) (integrable_const B_cond) (Eventually.of_forall hz')).trans_eq ?_
            rw [integral_const, probReal_univ, one_smul]
          have h2 : P.real E₀ ≤ 1 := by
            simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using
              ENNReal.toReal_mono ENNReal.one_ne_top
                ((measure_mono (Set.subset_univ E₀)).trans measure_univ.le)
          have h3 : 0 ≤ ∫ ω, (∫ z', F_S ω z' ∂D) ∂(P[|E₀]) :=
            integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
          rw [hcond_eq]
          nlinarith
        let G : ((Fin n → Z) × Ω) × Z → ℝ := fun p ↦
          E₀.indicator (fun ω ↦ ‖Alg p.1.1 ω - Alg (Optimization.replaceCoord p.1.1 i p.2) ω‖)
            p.1.2
        have hG1 : ∫ p, G p ∂μ = ∫ x : (Fin n → Z) × Ω, ∫ z' : Z, G (x, z') ∂D ∂(M.prod P) :=
          integral_prod G hint_ind
        have hG2 :
            ∫ x : (Fin n → Z) × Ω, ∫ z' : Z, G (x, z') ∂D ∂(M.prod P) =
              ∫ S : Fin n → Z, ∫ ω : Ω, ∫ z' : Z, G ((S, ω), z') ∂D ∂P ∂M :=
          integral_prod (fun x : (Fin n → Z) × Ω ↦ ∫ z' : Z, G (x, z') ∂D)
            hint_ind.integral_prod_left
        have hS_G : ∀ S : Fin n → Z,
            ∫ ω : Ω, ∫ z' : Z, G ((S, ω), z') ∂D ∂P ≤ B_cond := fun S ↦ by
          simpa only [G] using hS S
        have hG3 : ∫ S : Fin n → Z, ∫ ω : Ω, ∫ z' : Z, G ((S, ω), z') ∂D ∂P ∂M ≤ B_cond := by
          refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
            integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
            (integrable_const B_cond) (Eventually.of_forall hS_G)).trans_eq ?_
          rw [integral_const, probReal_univ, one_smul]
        exact (hG1.trans hG2).trans_le hG3
      have hgood1 : ∫ p in E, N p ∂μ ≤ B_cond := by
        calc ∫ p in E, N p ∂μ
            = ∫ p, E.indicator N p ∂μ := hind_eq
          _ = ∫ p, E₀.indicator (fun ω ↦
                ‖Alg p.1.1 ω - Alg (Optimization.replaceCoord p.1.1 i p.2) ω‖) p.1.2 ∂μ := by
              congr 1
          _ ≤ B_cond := hinner_int
      calc ∫ p in E, Δ p ∂μ
          ≤ ∫ p in E, L * N p ∂μ := h1
        _ = L * ∫ p in E, N p ∂μ := h2
        _ ≤ L * B_cond := mul_le_mul_of_nonneg_left hgood1 hL_nn
    calc ∫ p, Δ p ∂μ
        = (∫ p in E, Δ p ∂μ) + (∫ p in Eᶜ, Δ p ∂μ) := hsplit
      _ ≤ L * B_cond + (t₀ : ℝ) / (n : ℝ) := add_le_add hgood hbad
      _ = (t₀ : ℝ) / (n : ℝ) + L * B_cond := add_comm _ _
  calc |generalizationError μ D f (fun p ↦ p.1.1) (fun p ↦ Alg p.1.1 p.1.2)|
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∫ p,
          |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
            f (Alg p.1.1 p.1.2) (p.1.1 i)| ∂μ := hunif
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, ((t₀ : ℝ) / (n : ℝ) + L * B_cond) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i) (by positivity)
    _ = (t₀ : ℝ) / (n : ℝ) + L * B_cond := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp

end TrajectoryEnvelopes

/-! ### Section 3: Nonconvex Bounded Loss with Decreasing Stepsize (Theorem 1) -/

section TheoremOne

private lemma tight_time_split_formula_eq {n : ℕ} {T C β c L : ℝ}
    (hT : 0 < T) (hC : 0 < C) (hβ : 0 < β) (hc : 0 < c) (hL : 0 ≤ L) :
    (1 / (n : ℝ)) * max
      (((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) *
        (Real.exp 1 * T) ^ (C * β / (C * β + 1)))
      ((1 + 1 / (C * β)) * ((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) *
        (Real.exp 1 * T) ^ (C * β / (C * β + 1)) -
        (((2 + c) * C * L ^ 2) / (C * β)) * Real.exp (C * β)) =
    (((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) *
      (Real.exp 1 * T) ^ (C * β / (C * β + 1)) / (n : ℝ)) *
      max 1 (1 + (C * β)⁻¹ -
        (Real.exp (β * C) / (β * C ^ (1 / (C * β + 1)))) *
          (((2 + c) * L ^ 2 / (Real.exp 1 * T)) ^ (C * β / (C * β + 1)))) := by
  have hq_pos : 0 < C * β := mul_pos hC hβ
  have hq1_pos : 0 < C * β + 1 := by linarith
  have hq1_ne : C * β + 1 ≠ 0 := hq1_pos.ne'
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [hq1_ne, (div_pos hq_pos hq1_pos).ne']
  · have hc2 : 0 < 2 + c := by linarith
    have heT_pos : 0 < Real.exp 1 * T := mul_pos (Real.exp_pos 1) hT
    set X : ℝ := ((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) *
      (Real.exp 1 * T) ^ (C * β / (C * β + 1))
    have hX_pos : 0 < X := by positivity
    have hprod :
        X * (Real.exp (β * C) / (β * C ^ (1 / (C * β + 1)))) *
          (((2 + c) * L ^ 2 / (Real.exp 1 * T)) ^ (C * β / (C * β + 1))) =
        (((2 + c) * C * L ^ 2) / (C * β)) * Real.exp (C * β) := by
      have h1 : ((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) =
          (2 + c) ^ (1 / (C * β + 1)) * C ^ (1 / (C * β + 1)) * (L ^ 2) ^ (1 / (C * β + 1)) := by
        rw [Real.mul_rpow (mul_nonneg hc2.le hC.le) (sq_nonneg L), Real.mul_rpow hc2.le hC.le]
      have h2 : (((2 + c) * L ^ 2 / (Real.exp 1 * T)) ^ (C * β / (C * β + 1))) =
          ((2 + c) ^ (C * β / (C * β + 1)) * (L ^ 2) ^ (C * β / (C * β + 1))) /
            (Real.exp 1 * T) ^ (C * β / (C * β + 1)) := by
        rw [Real.div_rpow (mul_nonneg hc2.le (sq_nonneg L)) heT_pos.le,
          Real.mul_rpow hc2.le (sq_nonneg L)]
      have hexp1 : 1 / (C * β + 1) + C * β / (C * β + 1) = 1 := by
        rw [← add_div, add_comm 1 (C * β), div_self hq1_ne]
      have hadd2c : (2 + c) ^ (1 / (C * β + 1)) * (2 + c) ^ (C * β / (C * β + 1)) = 2 + c := by
        rw [← Real.rpow_add hc2, hexp1, Real.rpow_one]
      have haddL : (L ^ 2) ^ (1 / (C * β + 1)) * (L ^ 2) ^ (C * β / (C * β + 1)) = L ^ 2 := by
        rw [← Real.rpow_add (sq_pos_of_pos hL_pos), hexp1, Real.rpow_one]
      have hC_ne : (C ^ (1 / (C * β + 1))) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
      have heT_ne : ((Real.exp 1 * T) ^ (C * β / (C * β + 1))) ≠ 0 :=
        (Real.rpow_pos_of_pos heT_pos _).ne'
      dsimp only [X]
      rw [h1, h2]
      calc (2 + c) ^ (1 / (C * β + 1)) * C ^ (1 / (C * β + 1)) * (L ^ 2) ^ (1 / (C * β + 1)) *
            (Real.exp 1 * T) ^ (C * β / (C * β + 1)) *
            (Real.exp (β * C) / (β * C ^ (1 / (C * β + 1)))) *
              ((2 + c) ^ (C * β / (C * β + 1)) * (L ^ 2) ^ (C * β / (C * β + 1)) /
                (Real.exp 1 * T) ^ (C * β / (C * β + 1)))
          = ((2 + c) ^ (1 / (C * β + 1)) * (2 + c) ^ (C * β / (C * β + 1))) *
              ((L ^ 2) ^ (1 / (C * β + 1)) * (L ^ 2) ^ (C * β / (C * β + 1))) *
              (C ^ (1 / (C * β + 1)) / C ^ (1 / (C * β + 1))) *
              ((Real.exp 1 * T) ^ (C * β / (C * β + 1)) /
                (Real.exp 1 * T) ^ (C * β / (C * β + 1))) *
              (Real.exp (β * C) / β) := by ring
        _ = (2 + c) * L ^ 2 * 1 * 1 * (Real.exp (β * C) / β) := by
              rw [hadd2c, haddL, div_self hC_ne, div_self heT_ne]
        _ = (((2 + c) * C * L ^ 2) / (C * β)) * Real.exp (C * β) := by
              rw [mul_comm β C]; field_simp
    have hrhs_eq :
        (X / (n : ℝ)) * max 1 (1 + (C * β)⁻¹ -
          (Real.exp (β * C) / (β * C ^ (1 / (C * β + 1)))) *
            (((2 + c) * L ^ 2 / (Real.exp 1 * T)) ^ (C * β / (C * β + 1)))) =
        (1 / (n : ℝ)) * (X * max 1 (1 + (C * β)⁻¹ -
          (Real.exp (β * C) / (β * C ^ (1 / (C * β + 1)))) *
            (((2 + c) * L ^ 2 / (Real.exp 1 * T)) ^ (C * β / (C * β + 1))))) := by ring
    rw [hrhs_eq, mul_max_of_nonneg _ _ hX_pos.le, mul_one, mul_sub, mul_add, mul_one,
      ← mul_assoc X (Real.exp (β * C) / _) _, one_div, hprod]
    have hlhs_term : (1 + 1 / (C * β)) *
        ((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) * (Real.exp 1 * T) ^ (C * β / (C * β + 1)) =
        X + X * (C * β)⁻¹ := by
      dsimp only [X]; ring
    rw [hlhs_term]

/-- **Nonconvex Bounded Loss with Decreasing Stepsize (Theorem 1, Tight Form):**
for `[0, 1]`-bounded, `L`-Lipschitz (`0 ≤ L`), and `β`-smooth (`0 < β`) losses `f`, stepsizes
`0 ≤ α t ≤ C / (t * Γ_K^d)` (`C > 0`), and smoothing parameter
`0 < μ_sm ≤ c * L * Γ_K^d / (n * β * (3 + d)^{3/2})` (`c > 0`), the expected generalization error of
`T`-step single-query ZoSS (`1 ≤ T`, `1 ≤ n`, `1 ≤ d`, `1 ≤ K`) satisfies Eq. (15) of
`arXiv:2202.06880v1`. -/
theorem theorem1_nonconvex_bounded_decreasing_tight {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hf_bound : ∀ w z, 0 ≤ f w z ∧ f w z ≤ 1) {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((t : ℝ) * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) {I : ℕ → Ω → Fin n}
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hI_meas : ∀ t : ℕ, Measurable (I t))
    (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      (((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) *
        (Real.exp 1 * (T : ℝ)) ^ (C * β / (C * β + 1)) / (n : ℝ)) *
        max 1 (1 + (C * β)⁻¹ -
          (Real.exp (β * C) / (β * C ^ (1 / (C * β + 1)))) *
            (((2 + c) * L ^ 2 / (Real.exp 1 * (T : ℝ))) ^ (C * β / (C * β + 1)))) := by
  set M : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
  set μ : Measure (((Fin n → Z) × Ω) × Z) := (M.prod P).prod D
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hγ_ge : 1 ≤ gammaKd d K := one_le_gammaKd d K
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one hγ_ge
  have hq_pos : 0 < C * β := mul_pos hC hβ
  have hA_nn : 0 ≤ (2 + c) * C * L ^ 2 := by positivity
  obtain ⟨t₀, ht₀, ht₀_bound⟩ :=
    Optimization.exists_time_split_le_max_generalization_bound hT hn hq_pos hA_nn
  let B_cond : ℝ := ((2 * L / (n : ℝ)) * gammaKd d K +
      μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
    ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ)))
  have h_cond_stab : ∀ S S' : Fin n → Z, ∀ iStar : Fin n, differInOneEntry S S' iStar →
      ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
          zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖
          ∂(P[|eventDeltaZero T t₀ iStar I]) ≤ B_cond := by
    intro S S' iStar hdiff
    exact lemma3_zoss_stability_nonconvex hd hn hK ht₀ hsmooth hL_nn hL hμ_pos
      (fun t ht ↦ hα_nn t (Finset.Icc_subset_Icc_left (by omega) ht)) hdiff w₀ hI_meas hU_meas
      hstep_indep (fun t ht ↦ hIU_indep t (Finset.Icc_subset_Icc_left (by omega) ht))
      (fun t ht ↦ hUk_indep t (Finset.Icc_subset_Icc_left (by omega) ht))
      (fun t ht ↦ hI_law t (Finset.Icc_subset_Icc_left (by omega) ht)) hU_law
  have hgen := expected_eventDeltaZero_split_le (P := P) (D := D) hn ht₀ hf_meas hf_bound hL_nn
    hL hμ_pos α w₀ hI_meas hU_meas (hstep_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
    hI_law hU_law B_cond h_cond_stab
  have hC₀_le := zossBCoef_le hn_pos hβ (by positivity) hμ_le
  have hsum_le : ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
        (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤
      (C / gammaKd d K) * ∑ t ∈ Finset.Icc (t₀ + 1) T,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : t ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) ht
    have hαt : α t ≤ (C / gammaKd d K) * (1 / (t : ℝ)) := (hα_le t ht1).trans_eq (by ring)
    have hprod_le : ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤
        ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) := by
      refine prod_Icc_le_prod_Icc (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
        have h1n : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) :=
          sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le)
        have hterm : 0 ≤ β * α j * gammaKd d K * (1 - 1 / (n : ℝ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hα_nn j hj1)) hγ_pos.le) h1n
        linarith
      · have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (Finset.mem_Icc.1 hj1).1
        have h1 : β * α j * gammaKd d K ≤ (C * β) / (j : ℝ) := by
          have h := mul_le_mul_of_nonneg_left (hα_le j hj1) hβ.le
          have h' := mul_le_mul_of_nonneg_right h hγ_pos.le
          refine h'.trans_eq ?_; field_simp
        have h1n : 1 - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
        have h2 : (β * α j * gammaKd d K) * (1 - 1 / (n : ℝ)) ≤ β * α j * gammaKd d K :=
          mul_le_of_le_one_right (mul_nonneg (mul_nonneg hβ.le (hα_nn j hj1)) hγ_pos.le) h1n
        linarith
    have hmul := mul_le_mul hαt hprod_le
      (Finset.prod_nonneg fun j hj ↦ by
        have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
        have h1n : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) :=
          sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le)
        have hterm : 0 ≤ β * α j * gammaKd d K * (1 - 1 / (n : ℝ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hα_nn j hj1)) hγ_pos.le) h1n
        linarith) (by positivity)
    exact hmul.trans_eq (by ring)
  have hLB : L * B_cond ≤ (((2 + c) * C * L ^ 2) / (n : ℝ)) *
      ∑ t ∈ Finset.Icc (t₀ + 1) T,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) := by
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
        (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) :=
      Finset.sum_nonneg fun t ht ↦ mul_nonneg
        (hα_nn t (Finset.Icc_subset_Icc_left (by omega) ht))
        (Finset.prod_nonneg fun j hj ↦ by
          have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
          have h1n : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) :=
            sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le)
          have hterm : 0 ≤ β * α j * gammaKd d K * (1 - 1 / (n : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hα_nn j hj1)) hγ_pos.le) h1n
          linarith)
    have hB_le : B_cond ≤ ((2 + c) * L * gammaKd d K / (n : ℝ)) *
        ((C / gammaKd d K) * ∑ t ∈ Finset.Icc (t₀ + 1) T,
          (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ))) :=
      mul_le_mul hC₀_le hsum_le hsum_nn (by positivity)
    have hL_mul := mul_le_mul_of_nonneg_left hB_le hL_nn
    refine hL_mul.trans_eq ?_
    field_simp
  have hcombined : |generalizationError μ D f (fun p ↦ p.1.1)
      (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      (t₀ : ℝ) / (n : ℝ) + (((2 + c) * C * L ^ 2) / (n : ℝ)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T,
          (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) :=
    hgen.trans (add_le_add_right hLB _)
  exact hcombined.trans (ht₀_bound.trans_eq (tight_time_split_formula_eq hT_pos hC hβ hc hL_nn))

/-- **Nonconvex Bounded Loss with Decreasing Stepsize (Theorem 1, Short Form):**
corresponds to Eq. (16) of `arXiv:2202.06880v1`:
`ε_gen ≤ ((1 + (C β)⁻¹) ((2 + c) C L²)^{1 / (C β + 1)} / n) (e T)^{C β / (C β + 1)}`. -/
theorem theorem1_nonconvex_bounded_decreasing {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hf_bound : ∀ w z, 0 ≤ f w z ∧ f w z ≤ 1) {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((t : ℝ) * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) {I : ℕ → Ω → Fin n}
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hI_meas : ∀ t : ℕ, Measurable (I t))
    (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      ((1 + (C * β)⁻¹) * ((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) / (n : ℝ)) *
        (Real.exp 1 * (T : ℝ)) ^ (C * β / (C * β + 1)) := by
  have htight := theorem1_nonconvex_bounded_decreasing_tight (P := P) (D := D) hd hn hK hT
    hf_meas hf_bound hβ hL_nn hL hsmooth hC hc hμ_pos hμ_le hα_nn hα_le w₀ hI_meas hU_meas
    hstep_indep hIU_indep hUk_indep hI_law hU_law
  have hpre_nn : 0 ≤ (((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) *
      (Real.exp 1 * (T : ℝ)) ^ (C * β / (C * β + 1)) / (n : ℝ)) := by positivity
  have hmax_le : max (1 : ℝ) (1 + (C * β)⁻¹ -
      (Real.exp (β * C) / (β * C ^ (1 / (C * β + 1)))) *
        (((2 + c) * L ^ 2 / (Real.exp 1 * (T : ℝ))) ^ (C * β / (C * β + 1)))) ≤
      1 + (C * β)⁻¹ := by
    refine max_le ?_ (sub_le_self _ (by positivity))
    linarith [inv_pos.2 (mul_pos hC hβ)]
  refine htight.trans ((mul_le_mul_of_nonneg_left hmax_le hpre_nn).trans_eq (by ring))

/-- **Canonical Trajectory-Measure Specialization of Theorem 1:**
instantiates `theorem1_nonconvex_bounded_decreasing` on the canonical product trajectory measure
`zossTrajectoryMeasure T n d K` with `zossTrajIndex hn` and `zossTrajDir`. -/
theorem theorem1_canonical {Z : Type*} [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
    {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hf_bound : ∀ w z, 0 ≤ f w z ∧ f w z ≤ 1) {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((t : ℝ) * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod (zossTrajectoryMeasure T n d K)).prod D)
        D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀
          (fun t ↦ zossTrajIndex hn t p.1.2) (fun t k ↦ zossTrajDir t k p.1.2) T)| ≤
      ((1 + (C * β)⁻¹) * ((2 + c) * C * L ^ 2) ^ (1 / (C * β + 1)) / (n : ℝ)) *
        (Real.exp 1 * (T : ℝ)) ^ (C * β / (C * β + 1)) := by
  have hprobP : IsProbabilityMeasure (zossTrajectoryMeasure T n d K) :=
    isProbabilityMeasure_zossTrajectoryMeasure hn
  exact theorem1_nonconvex_bounded_decreasing hd hn hK hT hf_meas hf_bound hβ hL_nn hL hsmooth hC
    hc hμ_pos hμ_le hα_nn hα_le w₀ (fun t ↦ measurable_zossTrajIndex hn t)
    (fun t k ↦ measurable_zossTrajDir t k) (iIndepFun_zossTrajStep hn)
    (fun t ht ↦ indepFun_zossTrajIndex_zossTrajDir hn ht) (fun t ht ↦ iIndepFun_zossTrajDir hn ht)
    (fun t ht ↦ hasLaw_zossTrajIndex hn ht) (fun t ht k ↦ hasLaw_zossTrajDir hn ht k)

end TheoremOne

end Papers.arxiv_2202_06880

end
