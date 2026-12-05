module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
 -/

public import Papers.arxiv_2210_01443.GeneralConvergence
public import Papers.arxiv_2210_01443.InteractionConvergence
public import Papers.arxiv_2210_01443.ScaledMultiscaleApprox

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence Rate Theorems for `(p, C)`-Smooth and Interaction Regression Models (Theorems 2–3)

Derives the `O(n ^ (-1 / (1 + d) + eps))` convergence rate for `(p, C)`-smooth regression
functions (`th2_rate_of_convergence`) and the intrinsic-dimension
`O(n ^ (-1 / (1 + d*) + eps))` convergence rate for `d*`-interaction regression models
(`th3_interaction_rate_of_convergence`) under standard Lean axioms for Kohler and
Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `th2_rate_of_convergence`
* `th3_interaction_rate_of_convergence`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - Section 3.2 `\label{th2}` (lines 736–777) and Section 4.4 `\label{se4sub4}` (lines 2550–2605):
    `th2_rate_of_convergence`.
  - Section 3.3 `\label{th3}` (lines 867–918) and Section 4.6 `\label{se4sub6}` (lines 2731–2787):
    `th3_interaction_rate_of_convergence`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

section RateCorollaries

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real μ s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_kn_div_rpow_succ (a : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n ^ a : ℕ) : ℝ) / (n : ℝ) ^ ((a + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Nat.cast_pow, Real.rpow_natCast, pow_succ]
  field_simp [hnpos.ne']

private lemma rpow_div_self_le_rpow_eps {d_eff n : ℕ} (hn : 1 ≤ n) {eps : ℝ} (heps : 0 < eps) :
    (n : ℝ) ^ ((1 / ((d_eff : ℝ) + 1)) * (d_eff : ℝ) + eps / 2) / (n : ℝ) ≤
      (n : ℝ) ^ (-1 / ((d_eff : ℝ) + 1) + eps) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hdne : (d_eff : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hnpos]
  refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
  have heq : (1 / ((d_eff : ℝ) + 1)) * (d_eff : ℝ) + eps / 2 + -1 =
      -1 / ((d_eff : ℝ) + 1) + eps / 2 := by
    field_simp [hdne]; ring
  linarith [heps, heq]

private lemma inv_max_le_rpow_neg_inv_add_eps {d_eff N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {eps : ℝ} (heps : 0 < eps) :
    1 / (max N 1 : ℝ) ≤ (n : ℝ) ^ (-1 / ((d_eff : ℝ) + 1) + eps) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hinv_le : 1 / (max N 1 : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le hnpos (by exact_mod_cast le_trans hnN.le (le_max_left _ _))
  refine hinv_le.trans (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
  have hle1 : -1 ≤ -1 / ((d_eff : ℝ) + 1) := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) d_eff])
  linarith

private lemma bddAbove_abs_image_unitCube {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ EuclideanSpace.unitCube d, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := ((EuclideanSpace.isCompact_unitCube d).image
    (continuous_abs.comp hf)).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
  exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)

private lemma support_map_coordSubspaceProj_subset_unitCube {d dStar : ℕ}
    (I : {S : Finset (Fin d) // S.card = dStar})
    (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (hsupp : P_X.support ⊆ EuclideanSpace.unitCube d) :
    (P_X.map (coordSubspaceProj I)).support ⊆ EuclideanSpace.unitCube dStar := by
  refine Measure.support_subset_of_isClosed (EuclideanSpace.isClosed_unitCube dStar) ?_
  have hm : Measurable (coordSubspaceProj (d := d) (dStar := dStar) I) :=
    (coordSubspaceProjCLM I).continuous.measurable
  rw [mem_ae_iff, Measure.map_apply hm
    (EuclideanSpace.isClosed_unitCube dStar).isOpen_compl.measurableSet]
  have hsub : coordSubspaceProj I ⁻¹' (EuclideanSpace.unitCube dStar)ᶜ ⊆ P_X.supportᶜ :=
    fun x hx hx_supp ↦ hx (coordSubspaceProj_mem_unitCube I (hsupp hx_supp))
  exact measure_mono_null hsub (ae_iff.mp Measure.support_mem_ae)

private lemma small_n_l2_integral_le {d d_eff n N₃ : ℕ} {c4 eps : ℝ} (hc4 : 0 < c4)
    (heps : 0 < eps) (hn : 1 ≤ n) (h_lt : n < N₃)
    {ΩW : Type*} [MeasurableSpace ΩW] (μW : Measure ΩW) [IsProbabilityMeasure μW]
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (hsupp : (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support ⊆
      EuclideanSpace.unitCube d)
    {g : ΩW × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {M_m : ℝ} (hMm_nn : 0 ≤ M_m) (hM_m_cube : ∀ x ∈ EuclideanSpace.unitCube d, |m x| ≤ M_m)
    (hg_meas : ∀ q, Measurable (g q)) (hg_bdd : ∀ q x, |g q x| ≤ c4 * Real.log n)
    (hint : Integrable (fun q ↦ ∫ x, (g q x - m x) ^ 2 ∂(P.map Prod.fst))
      (μW.prod (Measure.pi fun _ : Fin n ↦ P))) :
    (∫ q, ∫ x, (g q x - m x) ^ 2 ∂(P.map Prod.fst)
      ∂(μW.prod (Measure.pi fun _ : Fin n ↦ P))) ≤
      ((max N₃ 1 : ℝ) * (c4 * Real.log (max N₃ 1) + M_m) ^ 2) *
        (n : ℝ) ^ (-1 / ((d_eff : ℝ) + 1) + eps) := by
  let P_X := P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
  have hP_X : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let B_fin : ℝ := (c4 * Real.log (max N₃ 1) + M_m) ^ 2
  have hlog_ge : 0 ≤ Real.log (max N₃ 1) :=
    Real.log_nonneg (by exact_mod_cast le_max_right N₃ 1)
  have hB_nn : 0 ≤ c4 * Real.log (max N₃ 1) + M_m := by positivity
  have hlog_le : Real.log n ≤ Real.log (max N₃ 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast le_trans h_lt.le (le_max_left _ _))
  have hβ_le : c4 * Real.log n ≤ c4 * Real.log (max N₃ 1) :=
    mul_le_mul_of_nonneg_left hlog_le hc4.le
  have hf_le : (∫ q, ∫ x, (g q x - m x) ^ 2 ∂P_X
      ∂(μW.prod (Measure.pi fun _ : Fin n ↦ P))) ≤ B_fin := by
    refine (integral_mono_ae hint (integrable_const B_fin) (ae_of_all _ fun q ↦ ?_)).trans_eq
      (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
    refine (integral_mono_ae ?_ (integrable_const B_fin) ?_).trans_eq
      (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
    · refine Integrable.of_bound (((hg_meas q).sub hm_meas).pow_const 2 |>.aestronglyMeasurable)
        B_fin ?_
      filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 := (hg_bdd q x).trans hβ_le
      have h2 := hM_m_cube x (hsupp hx)
      exact (sq_le_sq₀ (abs_nonneg _) hB_nn).mpr ((abs_sub _ _).trans (add_le_add h1 h2))
    · filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
      rw [← sq_abs]
      have h1 := (hg_bdd q x).trans hβ_le
      have h2 := hM_m_cube x (hsupp hx)
      exact (sq_le_sq₀ (abs_nonneg _) hB_nn).mpr ((abs_sub _ _).trans (add_le_add h1 h2))
  have hpow_ge : 1 / (max N₃ 1 : ℝ) ≤ (n : ℝ) ^ (-1 / ((d_eff : ℝ) + 1) + eps) :=
    inv_max_le_rpow_neg_inv_add_eps hn h_lt heps
  calc _ ≤ B_fin := hf_le
    _ = ((max N₃ 1 : ℝ) * B_fin) * (1 / (max N₃ 1 : ℝ)) := by
        have hne : (max N₃ 1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : max N₃ 1 ≠ 0)
        field_simp [hne]
    _ ≤ ((max N₃ 1 : ℝ) * B_fin) * (n : ℝ) ^ (-1 / ((d_eff : ℝ) + 1) + eps) :=
        mul_le_mul_of_nonneg_left hpow_ge (by positivity)

/-- **Theorem 2**: Convergence rate `O(n ^ (-1 / (1 + d) + eps))` for the
gradient-descent parallel deep neural network regression estimator on a `(p, C)`-smooth
regression function (`1/2 ≤ p ≤ 1`) under standard Lean axioms. -/
theorem th2_rate_of_convergence (d r L : ℕ) (hd : 1 ≤ d) (hL : 2 ≤ L) (hr : 2 * d ≤ r)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (hsupp : (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))).support ⊆
      EuclideanSpace.unitCube d)
    {p C c1 c2 c3 c4 c5 c6 : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) (hC : 0 < C)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4) (hc5 : 0 < c5) (hc6 : 0 < c6)
    (hhyper : SatisfiesHyperparamCond c3 c4 c5 c6)
    (hexp : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : IsPCSmooth p C m)
    (hcond : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ m z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance])
    {L_n : ℕ → ℝ} {t_n : ℕ → ℕ}
    (hL_lb : ∀ n : ℕ, 1 ≤ n →
      Real.log n ^ (10 * L + 10) *
        ((n ^ (6 * d + r + 2) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n n)
    (ht_eq : ∀ n : ℕ, 1 ≤ n → t_n n = Nat.ceil (c6 * L_n n * Real.log n)) :
    ∀ eps : ℝ, 0 < eps → ∃ c8 > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∫ p : ParallelDNNWeights (n ^ (6 * d + r + 2)) d r L ×
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
        ∫ x : EuclideanSpace ℝ (Fin d),
          (dnnEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n)
            (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2
          ∂(P.map Prod.fst)
        ∂((initWeightLaw (K := n ^ (6 * d + r + 2)) (d := d) (r := r) (L := L)
            c1 c2 (1 / ((d : ℝ) + 1)) n).prod (Measure.pi fun _ : Fin n ↦ P))) ≤
      c8 * (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) := by
  intro eps heps
  let P_X : Measure (EuclideanSpace ℝ (Fin d)) :=
    P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
  have hP_X : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hsupp_bdd : Bornology.IsBounded P_X.support :=
    (EuclideanSpace.isCompact_unitCube d).isBounded.subset hsupp
  have hm_cont : Continuous m := hm.continuous_of_le_one hp_hi
  have hm_meas : Measurable m := hm_cont.measurable
  obtain ⟨M_m, hMm_nn, hM_m_cube⟩ := bddAbove_abs_image_unitCube hm_cont
  have hm_bdd : ∃ M_m : ℝ, ∀ x ∈ P_X.support, |m x| ≤ M_m :=
    ⟨M_m, fun x hx ↦ hM_m_cube x (hsupp hx)⟩
  obtain ⟨C_sup, C_err, N₀, hC_sup, hC_err, happrox⟩ :=
    exists_scaled_multiscale_approx_weights hd hp_lo hp_hi hC hm hc1 hc2 hL hr
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C_sup / c4))
  let N₁ : ℕ := max (max N₀ N_log) 2
  have hN₁_ge2 : 2 ≤ N₁ := le_max_right _ _
  have hlog_sup : ∀ n : ℕ, N₁ ≤ n → C_sup ≤ c4 * Real.log n := fun n hn ↦ by
    have hn_log : N_log ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    exact (div_le_iff₀' hc4).mp (hN_log n hn_log)
  let w : ∀ n : ℕ, ParallelDNNWeights (multiscaleKTilde d c2 n) d r L := fun n ↦
    if h : N₁ ≤ n then
      (happrox P_X hsupp n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h)).choose
    else 0
  have hw_spec : ∀ {n : ℕ} (h : N₁ ≤ n),
      (∀ k : Fin (multiscaleKTilde d c2 n), |w n (.outer k)| ≤ c1 * Real.log n ^ 2) ∧
      (∀ (l' : Fin (L - 1)) (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (t : Fin (r + 1)),
        |w n (.hidden l' k i t)| ≤ c1 * Real.log n ^ 2) ∧
      (∀ (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (t : Fin (d + 1)),
        |w n (.input k i t)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((d : ℝ) + 1))) ∧
      (∀ wBar : ParallelDNNWeights (multiscaleKTilde d c2 n) d r L,
        (∀ (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (t : Fin (d + 1)),
          |wBar (.input k i t) - w n (.input k i t)| ≤ Real.log n) →
        (∀ (l' : Fin (L - 1)) (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (t : Fin (r + 1)),
          |wBar (.hidden l' k i t) - w n (.hidden l' k i t)| ≤ Real.log n) →
        (∫ x, ((∑ k : Fin (multiscaleKTilde d c2 n),
              w n (.outer k) * parallelSubNet Real.sigmoid wBar k x) - m x) ^ 2 ∂P_X ≤
            C_err * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) ∧
        (∀ x ∈ EuclideanSpace.unitCube d,
          |∑ k : Fin (multiscaleKTilde d c2 n),
            w n (.outer k) * parallelSubNet Real.sigmoid wBar k x| ≤ C_sup)) ∧
      (∑ k : Fin (multiscaleKTilde d c2 n), (w n (.outer k)) ^ 2 ≤
        C_err * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) := fun {n} h ↦ by
    dsimp [w]
    split_ifs
    exact (happrox P_X hsupp n
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h)).choose_spec
  have hw_out : ∀ n, 1 ≤ n → ∀ k : Fin (multiscaleKTilde d c2 n),
      |w n (.outer k)| ≤ c1 * Real.log n ^ 2 := fun n hn k ↦ by
    by_cases h : N₁ ≤ n
    · exact (hw_spec h).1 k
    · dsimp [w]; split_ifs; change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  have hw_hid : ∀ n, 1 ≤ n → ∀ (l : Fin (L - 1)) (k : Fin (multiscaleKTilde d c2 n))
      (i : Fin r) (j : Fin (r + 1)), |w n (.hidden l k i j)| ≤ c1 * Real.log n ^ 2 :=
    fun n hn l k i j ↦ by
      by_cases h : N₁ ≤ n
      · exact (hw_spec h).2.1 l k i j
      · dsimp [w]; split_ifs; change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  have hw_in : ∀ n, 1 ≤ n → ∀ (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (j : Fin (d + 1)),
      |w n (.input k i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((d : ℝ) + 1)) :=
    fun n hn k i j ↦ by
      by_cases h : N₁ ≤ n
      · exact (hw_spec h).2.2.1 k i j
      · dsimp [w]; split_ifs; change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  have hw_pert_bdd : ∀ n, 1 ≤ n → ∀ wBar : ParallelDNNWeights (multiscaleKTilde d c2 n) d r L,
      (∀ (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (j : Fin (d + 1)),
        |wBar (.input k i j) - w n (.input k i j)| ≤ Real.log n) →
      (∀ (l : Fin (L - 1)) (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (j : Fin (r + 1)),
        |wBar (.hidden l k i j) - w n (.hidden l k i j)| ≤ Real.log n) →
      ∀ x ∈ P_X.support,
        |∑ k : Fin (multiscaleKTilde d c2 n),
            w n (.outer k) * parallelSubNet Real.sigmoid wBar k x| ≤
          c4 * Real.log n := fun n hn wBar hin hhid x hx ↦ by
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    by_cases h : N₁ ≤ n
    · exact ((hw_spec h).2.2.2.1 wBar hin hhid).2 x (hsupp hx) |>.trans (hlog_sup n h)
    · have hzero : ∀ k : Fin (multiscaleKTilde d c2 n), w n (.outer k) = 0 := fun k ↦ by
        dsimp [w]; split_ifs; rfl
      simp_rw [hzero, zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
  let K_n : ℕ → ℕ := fun n ↦ n ^ (6 * d + r + 2)
  let tau : ℝ := 1 / ((d : ℝ) + 1)
  let kappa : ℝ := ((6 * d + r + 3 : ℕ) : ℝ)
  have htau : 0 < tau := by positivity
  have hkappa : 0 < kappa := by positivity
  have hK_cap : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) / (n : ℝ) ^ kappa) atTop (𝓝 0) :=
    tendsto_kn_div_rpow_succ (6 * d + r + 2)
  have hK_ovp : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) /
      ((multiscaleKTilde d c2 n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((d : ℝ) + 1) * tau + 1)))
      atTop atTop :=
    tendsto_kn_div_multiscaleKTilde d r hd hc2
  obtain ⟨c7, hc7, hth1⟩ := th1_general_convergence d r L P hsupp_bdd hc1 hc2 hc3 hc4 hc5 hc6 htau
    hkappa hhyper hexp hm_meas hm_bdd hcond hK_cap hK_ovp hL_lb ht_eq hw_out hw_hid hw_in
    hw_pert_bdd (eps / 2) (half_pos heps)
  obtain ⟨N_rpow, hN_rpow⟩ := Filter.eventually_atTop.mp (eventually_log_pow_le_rpow 2 heps)
  let N₃ : ℕ := max N₁ N_rpow
  let B_fin : ℝ := (c4 * Real.log (max N₃ 1) + M_m) ^ 2
  let c8 : ℝ := max (c7 * (1 + 2 * C_err)) ((max N₃ 1 : ℝ) * B_fin)
  refine ⟨c8, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n hn ↦ ?_⟩
  rcases le_or_gt N₃ n with h_ge | h_lt
  · have hn_N1 : N₁ ≤ n := le_trans (le_max_left N₁ N_rpow) h_ge
    have hn_rpow : N_rpow ≤ n := le_trans (le_max_right N₁ N_rpow) h_ge
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have h1 : (n : ℝ) ^ (tau * (d : ℝ) + eps / 2) / (n : ℝ) ≤
        (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) :=
      rpow_div_self_le_rpow_eps hn heps
    have hrpow_le : (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) ≤
        (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [neg_div]; linarith
    have h2 : ∑ k : Fin (multiscaleKTilde d c2 n), (w n (.outer k)) ^ 2 ≤
        C_err * (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) :=
      (hw_spec hn_N1).2.2.2.2.trans (mul_le_mul_of_nonneg_left hrpow_le hC_err.le)
    let S : Set ℝ := {val : ℝ | ∃ wBar : ParallelDNNWeights (multiscaleKTilde d c2 n) d r L,
      (∀ (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (j : Fin (d + 1)),
        |wBar (.input k i j) - w n (.input k i j)| ≤ Real.log n) ∧
      (∀ (l : Fin (L - 1)) (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (j : Fin (r + 1)),
        |wBar (.hidden l k i j) - w n (.hidden l k i j)| ≤ Real.log n) ∧
      val = ∫ x : EuclideanSpace ℝ (Fin d),
        ((∑ k : Fin (multiscaleKTilde d c2 n),
          w n (.outer k) * parallelSubNet Real.sigmoid wBar k x) - m x) ^ 2 ∂P_X}
    have hS_ne : S.Nonempty := by
      refine ⟨_, w n, fun _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, rfl⟩ <;>
        · rw [sub_self, abs_zero]; exact hlog_nn
    have hS_bd : sSup S ≤ C_err * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
      refine csSup_le hS_ne ?_
      rintro val ⟨wBar, hin, hhid, rfl⟩
      exact ((hw_spec hn_N1).2.2.2.1 wBar hin hhid).1
    have h3 : sSup S ≤ C_err * (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) := by
      have hlog_sq : Real.log n ^ 2 ≤ (n : ℝ) ^ eps := hN_rpow n hn_rpow
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc sSup S
          ≤ C_err * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := hS_bd
        _ ≤ C_err * (n : ℝ) ^ eps * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by gcongr
        _ = C_err * ((n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) * (n : ℝ) ^ eps) := by ring
        _ = C_err * (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) := by
            rw [← Real.rpow_add hnpos, neg_div]
    have hth1_n := hth1 n hn
    calc _ ≤ c7 * ((n : ℝ) ^ (tau * (d : ℝ) + eps / 2) / (n : ℝ) +
            (∑ k : Fin (multiscaleKTilde d c2 n), (w n (.outer k)) ^ 2) + sSup S) := hth1_n
      _ ≤ c7 * ((n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) +
            C_err * (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) +
            C_err * (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps)) := by gcongr
      _ = (c7 * (1 + 2 * C_err)) * (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) := by ring
      _ ≤ c8 * (n : ℝ) ^ (-1 / ((d : ℝ) + 1) + eps) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h_small := small_n_l2_integral_le (d_eff := d) hc4 heps hn h_lt
      (initWeightLaw (K := K_n n) (d := d) (r := r) (L := L) c1 c2 tau n) P hsupp hm_meas
      hMm_nn hM_m_cube
      (fun q ↦ measurable_dnnEstimator_x continuous_sigmoid c3 c4 (t_n n) (1 / L_n n)
        (fun i ↦ (q.2 i).1) (fun i ↦ (q.2 i).2) q.1)
      (fun q x ↦ abs_dnnEstimator_le Real.sigmoid (c3 := c3) hc4.le hn (t_n n) (1 / L_n n)
        (fun i ↦ (q.2 i).1) (fun i ↦ (q.2 i).2) q.1 x)
      (integrable_dnnEstimator_l2_error_support P _ (t_n n) (1 / L_n n) hm_meas hm_bdd)
    exact h_small.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Theorem 3**: Intrinsic-dimension convergence rate
`O(n ^ (-1 / (1 + d*) + eps))` for the gradient-descent interaction-model deep neural network
regression estimator when `m` is an additive sum of `(p, C)`-smooth `d*`-variate coordinate
components (`1 ≤ d*`, `1/2 ≤ p ≤ 1`) under standard Lean axioms. -/
theorem th3_interaction_rate_of_convergence (d dStar r L : ℕ) (hdStar : 1 ≤ dStar)
    (hL : 2 ≤ L) (hr : 2 * dStar ≤ r)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (hsupp : (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))).support ⊆
      EuclideanSpace.unitCube d)
    {p C c1 c2 c3 c4 c5 c6 : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) (hC : 0 < C)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4) (hc5 : 0 < c5) (hc6 : 0 < c6)
    (hhyper : SatisfiesHyperparamCond c3 c4 c5 c6)
    (hexp : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {m_comp : {S : Finset (Fin d) // S.card = dStar} → EuclideanSpace ℝ (Fin dStar) → ℝ}
    (hm_comp : ∀ I, IsPCSmooth p C (m_comp I))
    (hm_eq : ∀ x ∈ EuclideanSpace.unitCube d,
      m x = ∑ I : {S : Finset (Fin d) // S.card = dStar}, m_comp I (coordSubspaceProj I x))
    (hcond : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ m z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance])
    {L_n : ℕ → ℝ} {t_n : ℕ → ℕ}
    (hL_lb : ∀ n : ℕ, 1 ≤ n →
      Real.log n ^ (10 * L + 10) *
        ((n ^ (6 * dStar + r + 2) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n n)
    (ht_eq : ∀ n : ℕ, 1 ≤ n → t_n n = Nat.ceil (c6 * L_n n * Real.log n)) :
    ∀ eps : ℝ, 0 < eps → ∃ c9 > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∫ p : InteractionDNNWeights (n ^ (6 * dStar + r + 2)) d dStar r L ×
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
        ∫ x : EuclideanSpace ℝ (Fin d),
          (interactionEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n)
            (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2
          ∂(P.map Prod.fst)
        ∂((interactionInitWeightLaw (K := n ^ (6 * dStar + r + 2)) (d := d) (dStar := dStar)
            (r := r) (L := L) c1 c2 (1 / ((dStar : ℝ) + 1)) n).prod
          (Measure.pi fun _ : Fin n ↦ P))) ≤
      c9 * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) := by
  intro eps heps
  let P_X : Measure (EuclideanSpace ℝ (Fin d)) :=
    P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
  have hP_X : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hsupp_bdd : Bornology.IsBounded P_X.support :=
    (EuclideanSpace.isCompact_unitCube d).isBounded.subset hsupp
  let m' : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ I : {S : Finset (Fin d) // S.card = dStar}, m_comp I (coordSubspaceProj I x)
  have hm_comp_cont : ∀ I, Continuous (m_comp I) :=
    fun I ↦ (hm_comp I).continuous_of_le_one hp_hi
  have hm'_cont : Continuous m' := continuous_sum_univ _ fun I ↦
    (hm_comp_cont I).comp (coordSubspaceProjCLM I).continuous
  have hm'_meas : Measurable m' := hm'_cont.measurable
  obtain ⟨M_m', hMm'_nn, hM_m'_cube⟩ := bddAbove_abs_image_unitCube hm'_cont
  have hm'_bdd : ∃ M_m : ℝ, ∀ x ∈ P_X.support, |m' x| ≤ M_m :=
    ⟨M_m', fun x hx ↦ hM_m'_cube x (hsupp hx)⟩
  have hm_ae_P_X : m =ᵐ[P_X] m' := by
    filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
    exact hm_eq x (hsupp hx)
  have hcond' : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ m' z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] := by
    have hae_P : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ m' z.1) =ᵐ[P] fun z ↦ m z.1 :=
      Filter.EventuallyEq.symm (ae_of_ae_map measurable_fst.aemeasurable hm_ae_P_X)
    exact hae_P.trans hcond
  let P_I : {S : Finset (Fin d) // S.card = dStar} → Measure (EuclideanSpace ℝ (Fin dStar)) :=
    fun I ↦ P_X.map (coordSubspaceProj I)
  have hP_I_prob : ∀ I, IsProbabilityMeasure (P_I I) := fun I ↦
    (Measure.isProbabilityMeasure_map_iff
      (coordSubspaceProjCLM I).continuous.measurable.aemeasurable).mpr inferInstance
  have hsupp_I : ∀ I, (P_I I).support ⊆ EuclideanSpace.unitCube dStar :=
    fun I ↦ support_map_coordSubspaceProj_subset_unitCube I P_X hsupp
  let approxI (I : {S : Finset (Fin d) // S.card = dStar}) :=
    exists_scaled_multiscale_approx_weights hdStar hp_lo hp_hi hC (hm_comp I) hc1 hc2 hL hr
  let C_sup_I : {S : Finset (Fin d) // S.card = dStar} → ℝ := fun I ↦ (approxI I).choose
  let C_err_I : {S : Finset (Fin d) // S.card = dStar} → ℝ :=
    fun I ↦ (approxI I).choose_spec.choose
  let N₀_I : {S : Finset (Fin d) // S.card = dStar} → ℕ :=
    fun I ↦ (approxI I).choose_spec.choose_spec.choose
  have hC_sup_pos : ∀ I, 0 < C_sup_I I :=
    fun I ↦ (approxI I).choose_spec.choose_spec.choose_spec.1
  have hC_err_pos : ∀ I, 0 < C_err_I I :=
    fun I ↦ (approxI I).choose_spec.choose_spec.choose_spec.2.1
  have happrox_I : ∀ I n, N₀_I I ≤ n →
      ∃ wI : ParallelDNNWeights (multiscaleKTilde dStar c2 n) dStar r L,
        (∀ k : Fin (multiscaleKTilde dStar c2 n), |wI (.outer k)| ≤ c1 * Real.log n ^ 2) ∧
        (∀ (l' : Fin (L - 1)) (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (t : Fin (r + 1)),
          |wI (.hidden l' k i t)| ≤ c1 * Real.log n ^ 2) ∧
        (∀ (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (t : Fin (dStar + 1)),
          |wI (.input k i t)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((dStar : ℝ) + 1))) ∧
        (∀ wBar : ParallelDNNWeights (multiscaleKTilde dStar c2 n) dStar r L,
          (∀ (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (t : Fin (dStar + 1)),
            |wBar (.input k i t) - wI (.input k i t)| ≤ Real.log n) →
          (∀ (l' : Fin (L - 1)) (k : Fin (multiscaleKTilde dStar c2 n))
              (i : Fin r) (t : Fin (r + 1)),
            |wBar (.hidden l' k i t) - wI (.hidden l' k i t)| ≤ Real.log n) →
          (∫ y, ((∑ k : Fin (multiscaleKTilde dStar c2 n),
                wI (.outer k) * parallelSubNet Real.sigmoid wBar k y) - m_comp I y) ^ 2 ∂(P_I I) ≤
              C_err_I I * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1))) ∧
          (∀ y ∈ EuclideanSpace.unitCube dStar,
            |∑ k : Fin (multiscaleKTilde dStar c2 n),
              wI (.outer k) * parallelSubNet Real.sigmoid wBar k y| ≤ C_sup_I I)) ∧
        (∑ k : Fin (multiscaleKTilde dStar c2 n), (wI (.outer k)) ^ 2 ≤
          C_err_I I * (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1))) :=
    fun I n hn ↦ (approxI I).choose_spec.choose_spec.choose_spec.2.2 (P_I I) (hsupp_I I) n hn
  let C_sup_tot : ℝ := ∑ I : {S : Finset (Fin d) // S.card = dStar}, C_sup_I I
  let C_err_tot : ℝ := ∑ I : {S : Finset (Fin d) // S.card = dStar}, C_err_I I
  have hC_sup_nn : 0 ≤ C_sup_tot := Finset.sum_nonneg fun I _ ↦ (hC_sup_pos I).le
  have hC_err_nn : 0 ≤ C_err_tot := Finset.sum_nonneg fun I _ ↦ (hC_err_pos I).le
  let N₀_tot : ℕ := Finset.univ.sup N₀_I
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (C_sup_tot / c4))
  let N₁ : ℕ := max (max N₀_tot N_log) 2
  have hlog_sup : ∀ n : ℕ, N₁ ≤ n → C_sup_tot ≤ c4 * Real.log n := fun n hn ↦ by
    have hn_log : N_log ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    exact (div_le_iff₀' hc4).mp (hN_log n hn_log)
  let w : ∀ n : ℕ, InteractionDNNWeights (multiscaleKTilde dStar c2 n) d dStar r L := fun n ↦
    if h : N₁ ≤ n then
      (EuclideanSpace.equiv (InteractionDNNIdx (multiscaleKTilde dStar c2 n) d dStar r L) ℝ).symm
        fun p ↦ match p with
          | .mk I idx =>
            (happrox_I I n
              (le_trans (le_trans (Finset.le_sup (Finset.mem_univ I))
                (le_trans (le_max_left _ _) (le_max_left _ _))) h)).choose idx
    else 0
  have hw_slice : ∀ {n : ℕ} (h : N₁ ≤ n) (I : {S : Finset (Fin d) // S.card = dStar}),
      interactionSlice I (w n) =
        (happrox_I I n
          (le_trans (le_trans (Finset.le_sup (Finset.mem_univ I))
            (le_trans (le_max_left _ _) (le_max_left _ _))) h)).choose :=
    fun {n} h I ↦ by ext idx; dsimp [w]; split_ifs; rfl
  have hw_spec : ∀ {n : ℕ} (h : N₁ ≤ n) (I : {S : Finset (Fin d) // S.card = dStar}),
      (∀ k : Fin (multiscaleKTilde dStar c2 n),
        |interactionSlice I (w n) (.outer k)| ≤ c1 * Real.log n ^ 2) ∧
      (∀ (l' : Fin (L - 1)) (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (t : Fin (r + 1)),
        |interactionSlice I (w n) (.hidden l' k i t)| ≤ c1 * Real.log n ^ 2) ∧
      (∀ (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (t : Fin (dStar + 1)),
        |interactionSlice I (w n) (.input k i t)| ≤
          c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((dStar : ℝ) + 1))) ∧
      (∀ wBar : ParallelDNNWeights (multiscaleKTilde dStar c2 n) dStar r L,
        (∀ (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (t : Fin (dStar + 1)),
          |wBar (.input k i t) - interactionSlice I (w n) (.input k i t)| ≤ Real.log n) →
        (∀ (l' : Fin (L - 1)) (k : Fin (multiscaleKTilde dStar c2 n))
            (i : Fin r) (t : Fin (r + 1)),
          |wBar (.hidden l' k i t) - interactionSlice I (w n) (.hidden l' k i t)| ≤ Real.log n) →
        (∫ y, ((∑ k : Fin (multiscaleKTilde dStar c2 n),
              interactionSlice I (w n) (.outer k) * parallelSubNet Real.sigmoid wBar k y) -
              m_comp I y) ^ 2 ∂(P_I I) ≤
            C_err_I I * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1))) ∧
        (∀ y ∈ EuclideanSpace.unitCube dStar,
          |∑ k : Fin (multiscaleKTilde dStar c2 n),
            interactionSlice I (w n) (.outer k) * parallelSubNet Real.sigmoid wBar k y| ≤
            C_sup_I I)) ∧
      (∑ k : Fin (multiscaleKTilde dStar c2 n), (interactionSlice I (w n) (.outer k)) ^ 2 ≤
        C_err_I I * (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1))) := fun {n} h I ↦ by
    rw [hw_slice h I]
    exact (happrox_I I n
      (le_trans (le_trans (Finset.le_sup (Finset.mem_univ I))
        (le_trans (le_max_left _ _) (le_max_left _ _))) h)).choose_spec
  have hw_out : ∀ n, 1 ≤ n → ∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (k : Fin (multiscaleKTilde dStar c2 n)),
      |interactionSlice I (w n) (.outer k)| ≤ c1 * Real.log n ^ 2 := fun n hn I k ↦ by
    by_cases h : N₁ ≤ n
    · exact (hw_spec h I).1 k
    · dsimp [w]; split_ifs; change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  have hw_hid : ∀ n, 1 ≤ n → ∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (l : Fin (L - 1)) (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (j : Fin (r + 1)),
      |interactionSlice I (w n) (.hidden l k i j)| ≤ c1 * Real.log n ^ 2 :=
    fun n hn I l k i j ↦ by
      by_cases h : N₁ ≤ n
      · exact (hw_spec h I).2.1 l k i j
      · dsimp [w]; split_ifs; change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  have hw_in : ∀ n, 1 ≤ n → ∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (j : Fin (dStar + 1)),
      |interactionSlice I (w n) (.input k i j)| ≤
        c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((dStar : ℝ) + 1)) :=
    fun n hn I k i j ↦ by
      by_cases h : N₁ ≤ n
      · exact (hw_spec h I).2.2.1 k i j
      · dsimp [w]; split_ifs; change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  have hw_pert_bdd : ∀ n, 1 ≤ n →
      ∀ wBar : InteractionDNNWeights (multiscaleKTilde dStar c2 n) d dStar r L,
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I wBar (.input k i j) -
          interactionSlice I (w n) (.input k i j)| ≤ Real.log n) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I wBar (.hidden l k i j) -
          interactionSlice I (w n) (.hidden l k i j)| ≤ Real.log n) →
      ∀ x ∈ P_X.support,
        |∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (multiscaleKTilde dStar c2 n),
          interactionSlice I (w n) (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)| ≤
          c4 * Real.log n := fun n hn wBar hin hhid x hx ↦ by
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    by_cases h : N₁ ≤ n
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun I _ ↦ ?_).trans (hlog_sup n h)
      exact ((hw_spec h I).2.2.2.1 (interactionSlice I wBar) (hin I) (hhid I)).2
        (coordSubspaceProj I x) (coordSubspaceProj_mem_unitCube I (hsupp hx))
    · have hzero : ∀ I (k : Fin (multiscaleKTilde dStar c2 n)),
          interactionSlice I (w n) (.outer k) = 0 := fun I k ↦ by
        dsimp [w]; split_ifs; rfl
      simp_rw [hzero, zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
  let K_n : ℕ → ℕ := fun n ↦ n ^ (6 * dStar + r + 2)
  let tau : ℝ := 1 / ((dStar : ℝ) + 1)
  let kappa : ℝ := ((6 * dStar + r + 3 : ℕ) : ℝ)
  have htau : 0 < tau := by positivity
  have hkappa : 0 < kappa := by positivity
  have hK_cap : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) / (n : ℝ) ^ kappa) atTop (𝓝 0) :=
    tendsto_kn_div_rpow_succ (6 * dStar + r + 2)
  have hK_ovp : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) /
      ((multiscaleKTilde dStar c2 n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((dStar : ℝ) + 1) * tau + 1)))
      atTop atTop :=
    tendsto_kn_div_multiscaleKTilde dStar r hdStar hc2
  obtain ⟨c7, hc7, hth1⟩ := interaction_general_convergence d dStar r L P hsupp_bdd hc1 hc2 hc3 hc4
    hc5 hc6 htau hkappa hhyper hexp hm'_meas hm'_bdd hcond' hK_cap hK_ovp hL_lb ht_eq
    hw_out hw_hid hw_in hw_pert_bdd (eps / 2) (half_pos heps)
  obtain ⟨N_rpow, hN_rpow⟩ := Filter.eventually_atTop.mp (eventually_log_pow_le_rpow 2 heps)
  let N₃ : ℕ := max N₁ N_rpow
  let B_fin : ℝ := (c4 * Real.log (max N₃ 1) + M_m') ^ 2
  let coeff_asym : ℝ := c7 * (1 + (1 + (d.choose dStar : ℝ)) * C_err_tot)
  let c9 : ℝ := max coeff_asym ((max N₃ 1 : ℝ) * B_fin)
  refine ⟨c9, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n hn ↦ ?_⟩
  have hm_congr : ∀ q : InteractionDNNWeights (K_n n) d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n)
          (fun i ↦ (q.2 i).1) (fun i ↦ (q.2 i).2) q.1 x - m x) ^ 2 ∂P_X =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n)
          (fun i ↦ (q.2 i).1) (fun i ↦ (q.2 i).2) q.1 x - m' x) ^ 2 ∂P_X := fun q ↦
    integral_congr_ae (hm_ae_P_X.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_eq : (∫ q : InteractionDNNWeights (K_n n) d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n)
          (fun i ↦ (q.2 i).1) (fun i ↦ (q.2 i).2) q.1 x - m x) ^ 2 ∂P_X
      ∂((interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r) (L := L)
          c1 c2 tau n).prod (Measure.pi fun _ : Fin n ↦ P))) =
    (∫ q : InteractionDNNWeights (K_n n) d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator Real.sigmoid c3 c4 (t_n n) (1 / L_n n)
          (fun i ↦ (q.2 i).1) (fun i ↦ (q.2 i).2) q.1 x - m' x) ^ 2 ∂P_X
      ∂((interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r) (L := L)
          c1 c2 tau n).prod (Measure.pi fun _ : Fin n ↦ P))) := by
    congr 1; ext q; exact hm_congr q
  rw [hint_eq]
  rcases le_or_gt N₃ n with h_ge | h_lt
  · have hn_N1 : N₁ ≤ n := le_trans (le_max_left N₁ N_rpow) h_ge
    have hn_rpow : N_rpow ≤ n := le_trans (le_max_right N₁ N_rpow) h_ge
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) ^ (tau * (dStar : ℝ) + eps / 2) / (n : ℝ) ≤
        (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) :=
      rpow_div_self_le_rpow_eps hn heps
    have hrpow_le : (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) ≤
        (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [neg_div]; linarith
    have h2 : (∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin (multiscaleKTilde dStar c2 n), (interactionSlice I (w n) (.outer k)) ^ 2) ≤
        C_err_tot * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) := by
      calc (∑ I : {S : Finset (Fin d) // S.card = dStar},
              ∑ k : Fin (multiscaleKTilde dStar c2 n), (interactionSlice I (w n) (.outer k)) ^ 2)
          ≤ ∑ I : {S : Finset (Fin d) // S.card = dStar},
              C_err_I I * (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) :=
            Finset.sum_le_sum fun I _ ↦ (hw_spec hn_N1 I).2.2.2.2
        _ = C_err_tot * (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) := by
            rw [← Finset.sum_mul]
        _ ≤ C_err_tot * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) :=
            mul_le_mul_of_nonneg_left hrpow_le hC_err_nn
    let S : Set ℝ :=
      {val : ℝ | ∃ wBar : InteractionDNNWeights (multiscaleKTilde dStar c2 n) d dStar r L,
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (j : Fin (dStar + 1)),
          |interactionSlice I wBar (.input k i j) -
            interactionSlice I (w n) (.input k i j)| ≤ Real.log n) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (l : Fin (L - 1)) (k : Fin (multiscaleKTilde dStar c2 n)) (i : Fin r) (j : Fin (r + 1)),
          |interactionSlice I wBar (.hidden l k i j) -
            interactionSlice I (w n) (.hidden l k i j)| ≤ Real.log n) ∧
        val = ∫ x : EuclideanSpace ℝ (Fin d),
          ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (multiscaleKTilde dStar c2 n),
            interactionSlice I (w n) (.outer k) *
              parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)) -
            m' x) ^ 2 ∂P_X}
    have hS_ne : S.Nonempty := by
      refine ⟨_, w n, fun _ _ _ _ ↦ ?_, fun _ _ _ _ _ ↦ ?_, rfl⟩ <;>
        · rw [sub_self, abs_zero]; exact hlog_nn
    have hS_bd : sSup S ≤ (d.choose dStar : ℝ) * C_err_tot * Real.log n ^ 2 *
        (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) := by
      refine csSup_le hS_ne ?_
      rintro val ⟨wBar, hin, hhid, rfl⟩
      let diffI : {S : Finset (Fin d) // S.card = dStar} →
          EuclideanSpace ℝ (Fin dStar) → ℝ := fun I y ↦
        (∑ k : Fin (multiscaleKTilde dStar c2 n),
          interactionSlice I (w n) (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k y) - m_comp I y
      have hdiffI_cont : ∀ I, Continuous (diffI I) := fun I ↦ by
        refine (continuous_sum_univ _ fun k ↦
          continuous_const.mul ((contDiff_parallelSubNet_x contDiff_sigmoid_top
            (interactionSlice I wBar) k).continuous)).sub (hm_comp_cont I)
      have hdiffI_sq_int : ∀ I, Integrable
          (fun x : EuclideanSpace ℝ (Fin d) ↦ (diffI I (coordSubspaceProj I x)) ^ 2) P_X :=
        fun I ↦ by
          have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
              (diffI I (coordSubspaceProj I x)) ^ 2) :=
            ((hdiffI_cont I).comp (coordSubspaceProjCLM I).continuous).pow 2
          obtain ⟨M_I, _, hM_I⟩ := bddAbove_abs_image_unitCube hc
          refine Integrable.of_bound hc.aestronglyMeasurable M_I ?_
          filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
          exact (Real.norm_eq_abs _).trans_le (hM_I x (hsupp hx))
      have hpt_cs : ∀ x : EuclideanSpace ℝ (Fin d),
          ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (multiscaleKTilde dStar c2 n),
            interactionSlice I (w n) (.outer k) *
              parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)) -
            m' x) ^ 2 ≤
          (d.choose dStar : ℝ) *
            ∑ I : {S : Finset (Fin d) // S.card = dStar}, (diffI I (coordSubspaceProj I x)) ^ 2 :=
        fun x ↦ by
          have hsub : (∑ I : {S : Finset (Fin d) // S.card = dStar},
                ∑ k : Fin (multiscaleKTilde dStar c2 n),
                  interactionSlice I (w n) (.outer k) *
                    parallelSubNet Real.sigmoid (interactionSlice I wBar) k
                      (coordSubspaceProj I x)) - m' x =
              ∑ I : {S : Finset (Fin d) // S.card = dStar}, diffI I (coordSubspaceProj I x) := by
            dsimp [m', diffI]
            rw [← Finset.sum_sub_distrib]
          rw [hsub, ← card_interactionSubsets d dStar]
          simpa only [Finset.card_univ] using
            sq_sum_le_card_mul_sum_sq (s := (Finset.univ :
              Finset {S : Finset (Fin d) // S.card = dStar}))
              (f := fun I ↦ diffI I (coordSubspaceProj I x))
      have hsum_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (d.choose dStar : ℝ) * ∑ I : {S : Finset (Fin d) // S.card = dStar},
            (diffI I (coordSubspaceProj I x)) ^ 2) P_X :=
        (integrable_finset_sum_real P_X Finset.univ _ fun I _ ↦ hdiffI_sq_int I).const_mul _
      have hlhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (multiscaleKTilde dStar c2 n),
            interactionSlice I (w n) (.outer k) *
              parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)) -
            m' x) ^ 2) P_X := by
        have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
            ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin (multiscaleKTilde dStar c2 n),
              interactionSlice I (w n) (.outer k) *
                parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)) -
              m' x) ^ 2) := by
          refine ((continuous_sum_univ _ fun I ↦
            continuous_sum_univ _ fun k ↦ continuous_const.mul
              ((contDiff_parallelSubNet_x contDiff_sigmoid_top
                (interactionSlice I wBar) k).continuous.comp
                  (coordSubspaceProjCLM I).continuous)).sub hm'_cont).pow 2
        obtain ⟨M_l, _, hM_l⟩ := bddAbove_abs_image_unitCube hc
        refine Integrable.of_bound hc.aestronglyMeasurable M_l ?_
        filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
        exact (Real.norm_eq_abs _).trans_le (hM_l x (hsupp hx))
      have hmap_eq : ∀ I : {S : Finset (Fin d) // S.card = dStar},
          ∫ x : EuclideanSpace ℝ (Fin d), (diffI I (coordSubspaceProj I x)) ^ 2 ∂P_X =
            ∫ y : EuclideanSpace ℝ (Fin dStar), (diffI I y) ^ 2 ∂(P_I I) := fun I ↦ by
        refine (integral_map (coordSubspaceProjCLM I).continuous.measurable.aemeasurable
          ((hdiffI_cont I).pow 2).aestronglyMeasurable).symm
      calc ∫ x : EuclideanSpace ℝ (Fin d),
              ((∑ I : {S : Finset (Fin d) // S.card = dStar},
                ∑ k : Fin (multiscaleKTilde dStar c2 n),
                  interactionSlice I (w n) (.outer k) *
                    parallelSubNet Real.sigmoid (interactionSlice I wBar) k
                      (coordSubspaceProj I x)) - m' x) ^ 2 ∂P_X
          ≤ ∫ x : EuclideanSpace ℝ (Fin d),
              (d.choose dStar : ℝ) * ∑ I : {S : Finset (Fin d) // S.card = dStar},
                (diffI I (coordSubspaceProj I x)) ^ 2 ∂P_X :=
            integral_mono hlhs_int hsum_int hpt_cs
        _ = (d.choose dStar : ℝ) * ∑ I : {S : Finset (Fin d) // S.card = dStar},
              ∫ x : EuclideanSpace ℝ (Fin d), (diffI I (coordSubspaceProj I x)) ^ 2 ∂P_X := by
            rw [integral_const_mul,
              integral_finset_sum_real P_X Finset.univ _ fun I _ ↦ hdiffI_sq_int I]
        _ = (d.choose dStar : ℝ) * ∑ I : {S : Finset (Fin d) // S.card = dStar},
              ∫ y : EuclideanSpace ℝ (Fin dStar), (diffI I y) ^ 2 ∂(P_I I) := by
            congr 1; exact Finset.sum_congr rfl fun I _ ↦ hmap_eq I
        _ ≤ (d.choose dStar : ℝ) * ∑ I : {S : Finset (Fin d) // S.card = dStar},
              C_err_I I * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun I _ ↦
                ((hw_spec hn_N1 I).2.2.2.1 (interactionSlice I wBar) (hin I) (hhid I)).1)
              (Nat.cast_nonneg _)
        _ = (d.choose dStar : ℝ) * C_err_tot * Real.log n ^ 2 *
              (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) := by
            dsimp [C_err_tot]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    have h3 : sSup S ≤
        (d.choose dStar : ℝ) * C_err_tot * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) := by
      have hlog_sq : Real.log n ^ 2 ≤ (n : ℝ) ^ eps := hN_rpow n hn_rpow
      calc sSup S
          ≤ (d.choose dStar : ℝ) * C_err_tot * Real.log n ^ 2 *
              (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) := hS_bd
        _ ≤ (d.choose dStar : ℝ) * C_err_tot * (n : ℝ) ^ eps *
              (n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) := by gcongr
        _ = (d.choose dStar : ℝ) * C_err_tot *
              ((n : ℝ) ^ (-(1 : ℝ) / ((dStar : ℝ) + 1)) * (n : ℝ) ^ eps) := by ring
        _ = (d.choose dStar : ℝ) * C_err_tot * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) := by
            rw [← Real.rpow_add hnpos, neg_div]
    have hth1_n := hth1 n hn
    calc _ ≤ c7 * ((n : ℝ) ^ (tau * (dStar : ℝ) + eps / 2) / (n : ℝ) +
            (∑ I : {S : Finset (Fin d) // S.card = dStar},
              ∑ k : Fin (multiscaleKTilde dStar c2 n), (interactionSlice I (w n) (.outer k)) ^ 2) +
            sSup S) := hth1_n
      _ ≤ c7 * ((n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) +
            C_err_tot * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) +
            (d.choose dStar : ℝ) * C_err_tot * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps)) := by
          gcongr
      _ = coeff_asym * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) := by
          dsimp [coeff_asym]; ring
      _ ≤ c9 * (n : ℝ) ^ (-1 / ((dStar : ℝ) + 1) + eps) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h_small := small_n_l2_integral_le (d_eff := dStar) hc4 heps hn h_lt
      (interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r) (L := L)
        c1 c2 tau n)
      P hsupp hm'_meas hMm'_nn hM_m'_cube
      (fun q ↦ measurable_interactionEstimator_x continuous_sigmoid c3 c4 (t_n n) (1 / L_n n)
        (fun i ↦ (q.2 i).1) (fun i ↦ (q.2 i).2) q.1)
      (fun q x ↦ abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn (t_n n)
        (1 / L_n n) (fun i ↦ (q.2 i).1) (fun i ↦ (q.2 i).2) q.1 x)
      (integrable_interactionEstimator_l2_error_support P _ (t_n n) (1 / L_n n) hm'_meas hm'_bdd)
    exact h_small.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end RateCorollaries

end Papers.arxiv_2210_01443

end
