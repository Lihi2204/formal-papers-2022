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

public import Papers.arxiv_2210_01443.GeneralConvergenceHelpers

/-!
# Step 3 Initialization and Response Tail Concentration Bounds

Asymptotic single-slice `l_∞` ball probability lower bounds and `O(1 / n)` Step 3 failure
probability bounds for both parallel (`step3_bad_event_prob_le_div_n`) and interaction
(`step3_interaction_bad_event_prob_le_div_n`) gradient-descent deep neural networks under standard
Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `prob_initSlice_ball_ge_rpow`
* `step3_bad_event_prob_le_div_n`
* `step3_interaction_bad_event_prob_le_div_n`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}`
  (lines 1423–1503) and `\label{se4sub6}` (lines 2744–2785).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

section Step3Bounds

/-- Asymptotic single-slice `l_∞` ball probability lower bound `(n : ℝ) ^ (-(r * (d + 1)) * tau -
1/2) ≤ p_in ^ (r * (d + 1)) * p_hid ^ ((L - 1) * r * (r + 1))` at radius `δ = 1/4 log n`. -/
theorem prob_initSlice_ball_ge_rpow (d r L : ℕ) {c1 c2 tau : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (htau : 0 < tau) :
    ∀ᶠ n : ℕ in atTop,
      let R_in := c2 * Real.log n ^ 2 * (n : ℝ) ^ tau
      let R_hid := c1 * Real.log n ^ 2
      let δ := (1 / 4 : ℝ) * Real.log n
      let p_min := min 1 (δ / (2 * R_in)) ^ (r * (d + 1)) *
        min 1 (δ / (2 * R_hid)) ^ ((L - 1) * (r * (r + 1)))
      0 < δ ∧ 0 < R_in ∧ 0 < R_hid ∧
        (n : ℝ) ^ (-((r : ℝ) * ((d : ℝ) + 1)) * tau - 1 / 2) ≤ p_min := by
  let a1 : ℕ := r * (d + 1)
  let a2 : ℕ := (L - 1) * (r * (r + 1))
  let C_den : ℝ := (8 * max c2 1) ^ a1 * (8 * max c1 1) ^ a2
  have hC_pos : 0 < C_den := by positivity
  let k_tot : ℕ := a1 + a2
  have hnat_lim : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h_log : ∀ᶠ n : ℕ in atTop,
      C_den * Real.log n ^ k_tot ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hC_n : ∀ᶠ n : ℕ in atTop, C_den ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat_lim).eventually_ge_atTop
        C_den
    have hl := eventually_log_pow_le_rpow k_tot (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [hC_n, hl, eventually_ge_atTop 2] with n hnC hnl hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc C_den * Real.log n ^ k_tot
        ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul hnC hnl (pow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))) _)
            (by positivity)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have h_in_1 : ∀ᶠ n : ℕ in atTop,
      (1 / 4 : ℝ) * Real.log n ≤ 2 * (c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (8 * c2) ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp hnat_lim).eventually_ge_atTop _
    filter_upwards [h1, eventually_ge_atTop 2] with n hn1 hn2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hntau : 1 ≤ (n : ℝ) ^ tau := Real.one_le_rpow hn_ge1 htau.le
    have hc2log : 1 ≤ 8 * c2 * Real.log n := by
      have := (div_le_iff₀' (by positivity : 0 < 8 * c2)).mp hn1
      linarith
    calc (1 / 4 : ℝ) * Real.log n
        ≤ (1 / 4 : ℝ) * Real.log n * (8 * c2 * Real.log n) :=
          le_mul_of_one_le_right (by positivity) hc2log
      _ = 2 * (c2 * Real.log n ^ 2) := by ring
      _ ≤ 2 * (c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hntau) zero_le_two
  have h_hid_1 : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) * Real.log n ≤ 2 * (c1 * Real.log n ^ 2) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (8 * c1) ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp hnat_lim).eventually_ge_atTop _
    filter_upwards [h1, eventually_ge_atTop 2] with n hn1 hn2
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hc1log : 1 ≤ 8 * c1 * Real.log n := by
      have := (div_le_iff₀' (by positivity : 0 < 8 * c1)).mp hn1
      linarith
    calc (1 / 4 : ℝ) * Real.log n
        ≤ (1 / 4 : ℝ) * Real.log n * (8 * c1 * Real.log n) :=
          le_mul_of_one_le_right (by positivity) hc1log
      _ = 2 * (c1 * Real.log n ^ 2) := by ring
  filter_upwards [h_log, h_in_1, h_hid_1, eventually_ge_atTop 2]
    with n hn_log hle_in hle_hid hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set R_in := c2 * Real.log n ^ 2 * (n : ℝ) ^ tau
  set R_hid := c1 * Real.log n ^ 2
  set δ := (1 / 4 : ℝ) * Real.log n
  have hδ : 0 < δ := by positivity
  have hRin : 0 < R_in := by positivity
  have hRhid : 0 < R_hid := by positivity
  refine ⟨hδ, hRin, hRhid, ?_⟩
  have hmin_in : min 1 (δ / (2 * R_in)) = δ / (2 * R_in) :=
    min_eq_right ((div_le_one (by positivity)).mpr hle_in)
  have hmin_hid : min 1 (δ / (2 * R_hid)) = δ / (2 * R_hid) :=
    min_eq_right ((div_le_one (by positivity)).mpr hle_hid)
  rw [hmin_in, hmin_hid]
  have hpin_ge : 1 / ((8 * max c2 1) * Real.log n * (n : ℝ) ^ tau) ≤ δ / (2 * R_in) := by
    have h1 : δ / (2 * R_in) = 1 / ((8 * c2) * Real.log n * (n : ℝ) ^ tau) := by
      dsimp [δ, R_in]; field_simp [hlog_pos.ne', hn_pos.ne', hc2.ne']; ring
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left c2 1) (by norm_num)) hlog_pos.le)
        (Real.rpow_nonneg hn_pos.le _))
  have hphid_ge : 1 / ((8 * max c1 1) * Real.log n) ≤ δ / (2 * R_hid) := by
    have h1 : δ / (2 * R_hid) = 1 / ((8 * c1) * Real.log n) := by
      dsimp [δ, R_hid]; field_simp [hlog_pos.ne', hc1.ne']; ring
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left c1 1) (by norm_num)) hlog_pos.le)
  have hpow_ge : (1 / ((8 * max c2 1) * Real.log n * (n : ℝ) ^ tau)) ^ a1 *
      (1 / ((8 * max c1 1) * Real.log n)) ^ a2 ≤
      (δ / (2 * R_in)) ^ a1 * (δ / (2 * R_hid)) ^ a2 :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hpin_ge a1)
      (pow_le_pow_left₀ (by positivity) hphid_ge a2) (by positivity) (by positivity)
  refine le_trans ?_ hpow_ge
  have hsimp : (1 / ((8 * max c2 1) * Real.log n * (n : ℝ) ^ tau)) ^ a1 *
      (1 / ((8 * max c1 1) * Real.log n)) ^ a2 =
      1 / (C_den * Real.log n ^ k_tot * (n : ℝ) ^ ((a1 : ℝ) * tau)) := by
    rw [one_div_pow, one_div_pow, one_div_mul_one_div, mul_pow, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ tau) a1, ← Real.rpow_mul hn_pos.le, mul_comm tau a1]
    dsimp [C_den, k_tot]
    rw [pow_add]
    congr 1; ring
  rw [hsimp, show (-((r : ℝ) * ((d : ℝ) + 1)) * tau - 1 / 2) =
      -((a1 : ℝ) * tau + 1 / 2) by dsimp [a1]; push_cast; ring,
    Real.rpow_neg hn_pos.le, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc C_den * Real.log n ^ k_tot * (n : ℝ) ^ ((a1 : ℝ) * tau)
      ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((a1 : ℝ) * tau) :=
        mul_le_mul_of_nonneg_right hn_log (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ ((a1 : ℝ) * tau + 1 / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring

private lemma prob_mean_sq_and_max_abs_le_two_div_n {α : Type*} [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {c4 c5 : ℝ} (hc4 : 0 < c4) (hc5 : 0 < c5)
    (hc45 : 1 ≤ c4 * c5) (hexp : Integrable (fun z : α × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P) :
    ∀ᶠ n : ℕ in atTop,
      let μn := Measure.pi fun _ : Fin n ↦ P
      let β := c4 * Real.log n
      μn.real {z : Fin n → α × ℝ | β < (n : ℝ)⁻¹ * ∑ i : Fin n, (z i).2 ^ 2} ≤ 1 / (n : ℝ) ∧
        μn.real {z : Fin n → α × ℝ | ∃ i : Fin n, β < |(z i).2|} ≤ 1 / (n : ℝ) := by
  let Mexp : ℝ := ∫ z : α × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P
  have hMexp_nn : 0 ≤ Mexp := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hexp_sq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (2 : ℝ) * Real.exp (-(c5 * c4 ^ 2) * Real.log n ^ 2) ≤ 1 / (n : ℝ) :=
    eventually_rpow_mul_exp_neg_sq_log_le_inv 2 (by positivity)
  have hMexp_n : ∀ᶠ n : ℕ in atTop, 2 * Mexp ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually_ge_atTop
      (2 * Mexp)
  filter_upwards [hexp_sq, hMexp_n, eventually_ge_atTop 2] with n hexp_s hMn hn2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
  let β := c4 * Real.log n
  have hβ_nn : 0 ≤ β := mul_nonneg hc4.le hlog_nn
  refine ⟨?_, ?_⟩
  · have hch := prob_mean_sq_gt_le_chernoff P hc5 hexp hn1 (β := β)
    have hexp_ge : (n : ℝ) ≤ Real.exp (c5 * β) := by
      have hc5β : c5 * β = Real.log n * (c4 * c5) := by dsimp [β]; ring
      rw [hc5β, ← Real.rpow_def_of_pos hn_pos]
      exact Real.self_le_rpow_of_one_le hn_ge1 hc45
    have hbase_le : Mexp / Real.exp (c5 * β) ≤ 1 / 2 := by
      have h1 : Mexp / Real.exp (c5 * β) ≤ Mexp / (n : ℝ) :=
        div_le_div_of_nonneg_left hMexp_nn hn_pos hexp_ge
      have h2 : Mexp / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
      exact h1.trans h2
    have hpow_le : (Mexp / Real.exp (c5 * β)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (div_nonneg hMexp_nn (Real.exp_pos _).le) hbase_le n
    have hhalf_le : (1 / 2 : ℝ) ^ n ≤ 1 / (n : ℝ) := by
      rw [one_div_pow, one_div, one_div]
      refine inv_anti₀ hn_pos ?_
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact hch.trans (hpow_le.trans hhalf_le)
  · have hbd := prob_exists_abs_gt_le_exp_sq P hc5 hexp n hβ_nn
    have hsq_eq : c5 * β ^ 2 = c5 * c4 ^ 2 * Real.log n ^ 2 := by dsimp [β]; ring
    have hterm : (n : ℝ) * Mexp / Real.exp (c5 * β ^ 2) =
        (Mexp / (n : ℝ)) * ((n : ℝ) ^ (2 : ℝ) * Real.exp (-(c5 * c4 ^ 2) * Real.log n ^ 2)) := by
      rw [hsq_eq, show -(c5 * c4 ^ 2) * Real.log n ^ 2 = -(c5 * c4 ^ 2 * Real.log n ^ 2) by ring,
        Real.exp_neg, show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) by norm_num]
      field_simp [hn_pos.ne']
    have hMn_half : Mexp / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
    refine hbd.trans ?_
    rw [hterm]
    calc (Mexp / (n : ℝ)) * ((n : ℝ) ^ (2 : ℝ) * Real.exp (-(c5 * c4 ^ 2) * Real.log n ^ 2))
        ≤ 1 * (1 / (n : ℝ)) :=
          mul_le_mul hMn_half hexp_s (by positivity) zero_le_one
      _ = 1 / (n : ℝ) := one_mul _

private lemma prod_bad_union_measureReal_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E₁ : Set Ω₁} {E₂ E₃ : Set Ω₂} {Bad : Set (Ω₁ × Ω₂)}
    (hBad_sub : Bad ⊆ (E₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ E₂) ∪ (Set.univ ×ˢ E₃))
    {b : ℝ} (h1 : μ₁.real E₁ ≤ b) (h2 : μ₂.real E₂ ≤ b) (h3 : μ₂.real E₃ ≤ b) :
    (μ₁.prod μ₂).real Bad ≤ 3 * b := by
  have hprod1 : (μ₁.prod μ₂).real (E₁ ×ˢ Set.univ) = μ₁.real E₁ := by
    rw [Measure.real_def, Measure.prod_prod, measure_univ, mul_one]; rfl
  have hprod2 : (μ₁.prod μ₂).real (Set.univ ×ˢ E₂) = μ₂.real E₂ := by
    rw [Measure.real_def, Measure.prod_prod, measure_univ, one_mul]; rfl
  have hprod3 : (μ₁.prod μ₂).real (Set.univ ×ˢ E₃) = μ₂.real E₃ := by
    rw [Measure.real_def, Measure.prod_prod, measure_univ, one_mul]; rfl
  calc (μ₁.prod μ₂).real Bad
      ≤ (μ₁.prod μ₂).real ((E₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ E₂) ∪ (Set.univ ×ˢ E₃)) :=
        measureReal_mono hBad_sub
    _ ≤ (μ₁.prod μ₂).real ((E₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ E₂)) +
          (μ₁.prod μ₂).real (Set.univ ×ˢ E₃) := measureReal_union_le _ _
    _ ≤ ((μ₁.prod μ₂).real (E₁ ×ˢ Set.univ) + (μ₁.prod μ₂).real (Set.univ ×ˢ E₂)) +
          (μ₁.prod μ₂).real (Set.univ ×ˢ E₃) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ = μ₁.real E₁ + μ₂.real E₂ + μ₂.real E₃ := by rw [hprod1, hprod2, hprod3]
    _ ≤ b + b + b := add_le_add (add_le_add h1 h2) h3
    _ = 3 * b := by ring

/-- Step 3 failure probability bound `≤ 3 / n` for parallel initialization (`|w0 - v| ≤ 1/4 log n`),
empirical mean response second moment (`n⁻¹ ∑ Y_i^2 ≤ β_n`), and response supremum
(`|Y_i| ≤ β_n`). -/
theorem step3_bad_event_prob_le_div_n (d r L : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {c1 c2 c4 c5 tau kappa : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hc4 : 0 < c4) (hc5 : 0 < c5)
    (hc45 : 1 ≤ c4 * c5) (htau : 0 < tau)
    (hexp : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {K_n K_tilde : ℕ → ℕ}
    (hK_cap : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) / (n : ℝ) ^ kappa) atTop (𝓝 0))
    (hK_ovp : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) /
      ((K_tilde n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((d : ℝ) + 1) * tau + 1))) atTop atTop)
    {v : ∀ n : ℕ, Fin (K_tilde n) → ParallelDNNWeights 1 d r L}
    (hv_in : ∀ n, 1 ≤ n → ∀ s i j, |v n s (.input 0 i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau)
    (hv_hid : ∀ n, 1 ≤ n → ∀ l s i j, |v n s (.hidden l 0 i j)| ≤ c1 * Real.log n ^ 2) :
    ∀ᶠ n : ℕ in atTop,
      let μW := initWeightLaw (K := K_n n) (d := d) (r := r) (L := L) c1 c2 tau n
      let μn := Measure.pi fun _ : Fin n ↦ P
      let δ := (1 / 4 : ℝ) * Real.log n
      let β := c4 * Real.log n
      let Bad : Set (ParallelDNNWeights (K_n n) d r L ×
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) :=
        {p | ¬ (∃ ι : Fin (K_tilde n) ↪ Fin (K_n n), ∀ s : Fin (K_tilde n),
          (∀ (i : Fin r) (j : Fin (d + 1)),
            |subNetSlice (ι s) p.1 (.input 0 i j) - v n s (.input 0 i j)| ≤ δ) ∧
          (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
            |subNetSlice (ι s) p.1 (.hidden l 0 i j) - v n s (.hidden l 0 i j)| ≤ δ)) ∨
          β < (n : ℝ)⁻¹ * ∑ i : Fin n, (p.2 i).2 ^ 2 ∨
          (∃ i : Fin n, β < |(p.2 i).2|)}
      (μW.prod μn).real Bad ≤ 3 / (n : ℝ) := by
  have hcap_le : ∀ᶠ n : ℕ in atTop, (K_n n : ℝ) ≤ (n : ℝ) ^ kappa := by
    filter_upwards [hK_cap.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1]
      with n hn hn1
    have hnpos : 0 < (n : ℝ) ^ kappa := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) kappa
    exact ((div_lt_one hnpos).mp hn).le
  have hovp_ge : ∀ᶠ n : ℕ in atTop,
      (K_tilde n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((d : ℝ) + 1) * tau + 1) ≤ (K_n n : ℝ) := by
    filter_upwards [hK_ovp.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1
    rcases Nat.eq_zero_or_pos (K_tilde n) with hKt0 | hKtpos
    · rw [hKt0]; simp
    · have hden : 0 < (K_tilde n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((d : ℝ) + 1) * tau + 1) := by
        positivity
      exact (one_le_div hden).mp hn
  have hexp_half : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ kappa * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ 1 / (n : ℝ) :=
    eventually_rpow_mul_exp_neg_rpow_le_inv kappa (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hp_min_ev := prob_initSlice_ball_ge_rpow d r L hc1 hc2 htau
  have hy_tail := prob_mean_sq_and_max_abs_le_two_div_n P hc4 hc5 hc45 hexp
  filter_upwards [hcap_le, hovp_ge, hexp_half, hp_min_ev, hy_tail, eventually_ge_atTop 2]
    with n hcap hovp hexp_h hp_ev hy_ev hn2
  intro μW μn δ β Bad
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨hδ, hRin, hRhid, hp_min_le⟩ := hp_ev
  let E_w : Set (ParallelDNNWeights (K_n n) d r L) :=
    {w0 | ¬ ∃ ι : Fin (K_tilde n) ↪ Fin (K_n n), ∀ s : Fin (K_tilde n),
      (∀ (i : Fin r) (j : Fin (d + 1)),
        |subNetSlice (ι s) w0 (.input 0 i j) - v n s (.input 0 i j)| ≤ δ) ∧
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
        |subNetSlice (ι s) w0 (.hidden l 0 i j) - v n s (.hidden l 0 i j)| ≤ δ)}
  let E_mean : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | β < (n : ℝ)⁻¹ * ∑ i : Fin n, (z i).2 ^ 2}
  let E_max : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | ∃ i : Fin n, β < |(z i).2|}
  have hBad_sub : Bad ⊆ (E_w ×ˢ Set.univ) ∪ (Set.univ ×ˢ E_mean) ∪ (Set.univ ×ˢ E_max) := by
    intro p hp
    rcases hp with h | h | h
    · exact Or.inl (Or.inl ⟨h, trivial⟩)
    · exact Or.inl (Or.inr ⟨trivial, h⟩)
    · exact Or.inr ⟨trivial, h⟩
  have hE_w_prob : μW.real E_w ≤ 1 / (n : ℝ) := by
    rcases Nat.eq_zero_or_pos (K_tilde n) with hKt0 | hKt_pos
    · have he : IsEmpty (Fin (K_tilde n)) := by rw [hKt0]; infer_instance
      have hsub : E_w = ∅ := by
        ext w0; simp only [E_w, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        exact ⟨⟨fun s ↦ he.elim s, fun a ↦ he.elim a⟩, fun s ↦ he.elim s⟩
      rw [hsub, measureReal_empty]; positivity
    · let q : ℝ := (r : ℝ) * ((d : ℝ) + 1) * tau + 1
      have hq_ge1 : (1 : ℝ) ≤ q := le_add_of_nonneg_left (by positivity)
      have hnq : 2 ≤ (n : ℝ) ^ q :=
        (show (2 : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn2).trans
          (Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hn1) hq_ge1)
      let M_blk : ℕ := Nat.floor ((n : ℝ) ^ q)
      have hKM_nat : K_tilde n * M_blk ≤ K_n n := by
        have h1 : (K_tilde n : ℝ) * (M_blk : ℝ) ≤ (K_n n : ℝ) :=
          (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
            (Nat.cast_nonneg _)).trans hovp
        exact_mod_cast h1
      let p_min : ℝ := (n : ℝ) ^ (-((r : ℝ) * ((d : ℝ) + 1)) * tau - 1 / 2)
      have hp_slice : ∀ s : Fin (K_tilde n), p_min ≤
          (initWeightLaw (K := 1) c1 c2 tau n).real
            {u : ParallelDNNWeights 1 d r L |
              (∀ (i : Fin r) (j : Fin (d + 1)), |u (.input 0 i j) - v n s (.input 0 i j)| ≤ δ) ∧
              (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
                |u (.hidden l 0 i j) - v n s (.hidden l 0 i j)| ≤ δ)} := fun s ↦
        hp_min_le.trans (prob_initSlice_ball_ge hδ hRin hRhid
          (hv_in n hn1 s) (fun l i j ↦ hv_hid n hn1 l s i j))
      have hprob_w := prob_not_exists_good_injective_slice_initWeightLaw hKM_nat hp_slice
      have hM_ge : (1 / 2 : ℝ) * (n : ℝ) ^ q ≤ (M_blk : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ q)
        change (n : ℝ) ^ q < (M_blk : ℝ) + 1 at hfl
        linarith
      have hMp_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (M_blk : ℝ) * p_min := by
        have hq_sub : q + (-((r : ℝ) * ((d : ℝ) + 1)) * tau - 1 / 2) = 1 / 2 := by
          dsimp [q]; ring
        have hprod : (n : ℝ) ^ q * p_min = (n : ℝ) ^ (1 / 2 : ℝ) := by
          dsimp [p_min]; rw [← Real.rpow_add hn_pos, hq_sub]
        calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = ((1 / 2 : ℝ) * (n : ℝ) ^ q) * p_min := by
              rw [← hprod]; ring
          _ ≤ (M_blk : ℝ) * p_min :=
              mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hn_pos.le _)
      have hKt_le : (K_tilde n : ℝ) ≤ (n : ℝ) ^ kappa := by
        have hnq1 : 1 ≤ (n : ℝ) ^ q := by linarith
        exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hnq1).trans (hovp.trans hcap)
      have hexp_le : Real.exp (-(M_blk : ℝ) * p_min) ≤
          Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact hprob_w.trans ((mul_le_mul hKt_le hexp_le (Real.exp_pos _).le
        (Real.rpow_nonneg hn_pos.le _)).trans hexp_h)
  exact (prod_bad_union_measureReal_le μW μn hBad_sub hE_w_prob hy_ev.1 hy_ev.2).trans_eq
    (by ring)

/-- Step 3 failure probability bound `≤ 3 / n` for interaction initialization
(`|w0_I - v_I| ≤ 1/4 log n`), empirical mean response second moment (`n⁻¹ ∑ Y_i^2 ≤ β_n`), and
response supremum (`|Y_i| ≤ β_n`). -/
theorem step3_interaction_bad_event_prob_le_div_n (d dStar r L : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {c1 c2 c4 c5 tau kappa : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hc4 : 0 < c4) (hc5 : 0 < c5)
    (hc45 : 1 ≤ c4 * c5) (htau : 0 < tau)
    (hexp : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {K_n K_tilde : ℕ → ℕ}
    (hK_cap : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) / (n : ℝ) ^ kappa) atTop (𝓝 0))
    (hK_ovp : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) /
      ((K_tilde n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((dStar : ℝ) + 1) * tau + 1))) atTop atTop)
    {v : ∀ n : ℕ, {S : Finset (Fin d) // S.card = dStar} → Fin (K_tilde n) →
      ParallelDNNWeights 1 dStar r L}
    (hv_in : ∀ n, 1 ≤ n → ∀ I s i j,
      |v n I s (.input 0 i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau)
    (hv_hid : ∀ n, 1 ≤ n → ∀ I l s i j,
      |v n I s (.hidden l 0 i j)| ≤ c1 * Real.log n ^ 2) :
    ∀ᶠ n : ℕ in atTop,
      let μW := interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r) (L := L)
        c1 c2 tau n
      let μn := Measure.pi fun _ : Fin n ↦ P
      let δ := (1 / 4 : ℝ) * Real.log n
      let β := c4 * Real.log n
      let Bad : Set (InteractionDNNWeights (K_n n) d dStar r L ×
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) :=
        {p | ¬ (∀ I : {S : Finset (Fin d) // S.card = dStar},
          ∃ ι : Fin (K_tilde n) ↪ Fin (K_n n), ∀ s : Fin (K_tilde n),
            (∀ (i : Fin r) (j : Fin (dStar + 1)),
              |subNetSlice (ι s) (interactionSlice I p.1) (.input 0 i j) -
                v n I s (.input 0 i j)| ≤ δ) ∧
            (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
              |subNetSlice (ι s) (interactionSlice I p.1) (.hidden l 0 i j) -
                v n I s (.hidden l 0 i j)| ≤ δ)) ∨
          β < (n : ℝ)⁻¹ * ∑ i : Fin n, (p.2 i).2 ^ 2 ∨
          (∃ i : Fin n, β < |(p.2 i).2|)}
      (μW.prod μn).real Bad ≤ 3 / (n : ℝ) := by
  have hcap_le : ∀ᶠ n : ℕ in atTop, (K_n n : ℝ) ≤ (n : ℝ) ^ kappa := by
    filter_upwards [hK_cap.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1]
      with n hn hn1
    have hnpos : 0 < (n : ℝ) ^ kappa := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) kappa
    exact ((div_lt_one hnpos).mp hn).le
  have hovp_ge : ∀ᶠ n : ℕ in atTop,
      (K_tilde n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((dStar : ℝ) + 1) * tau + 1) ≤ (K_n n : ℝ) := by
    filter_upwards [hK_ovp.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1
    rcases Nat.eq_zero_or_pos (K_tilde n) with hKt0 | hKtpos
    · rw [hKt0]; simp
    · have hden : 0 < (K_tilde n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((dStar : ℝ) + 1) * tau + 1) := by
        positivity
      exact (one_le_div hden).mp hn
  have hexp_half : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (kappa + 1) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ 1 / (n : ℝ) :=
    eventually_rpow_mul_exp_neg_rpow_le_inv (kappa + 1) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hchoose_n : ∀ᶠ n : ℕ in atTop, (d.choose dStar : ℝ) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually_ge_atTop
      (d.choose dStar : ℝ)
  have hp_min_ev := prob_initSlice_ball_ge_rpow dStar r L hc1 hc2 htau
  have hy_tail := prob_mean_sq_and_max_abs_le_two_div_n P hc4 hc5 hc45 hexp
  filter_upwards [hcap_le, hovp_ge, hexp_half, hchoose_n, hp_min_ev, hy_tail, eventually_ge_atTop 2]
    with n hcap hovp hexp_h hch_n hp_ev hy_ev hn2
  intro μW μn δ β Bad
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨hδ, hRin, hRhid, hp_min_le⟩ := hp_ev
  let E_w : Set (InteractionDNNWeights (K_n n) d dStar r L) :=
    {w0 | ¬ ∀ I : {S : Finset (Fin d) // S.card = dStar},
      ∃ ι : Fin (K_tilde n) ↪ Fin (K_n n), ∀ s : Fin (K_tilde n),
        (∀ (i : Fin r) (j : Fin (dStar + 1)),
          |subNetSlice (ι s) (interactionSlice I w0) (.input 0 i j) -
            v n I s (.input 0 i j)| ≤ δ) ∧
        (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
          |subNetSlice (ι s) (interactionSlice I w0) (.hidden l 0 i j) -
            v n I s (.hidden l 0 i j)| ≤ δ)}
  let E_mean : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | β < (n : ℝ)⁻¹ * ∑ i : Fin n, (z i).2 ^ 2}
  let E_max : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | ∃ i : Fin n, β < |(z i).2|}
  have hBad_sub : Bad ⊆ (E_w ×ˢ Set.univ) ∪ (Set.univ ×ˢ E_mean) ∪ (Set.univ ×ˢ E_max) := by
    intro p hp
    rcases hp with h | h | h
    · exact Or.inl (Or.inl ⟨h, trivial⟩)
    · exact Or.inl (Or.inr ⟨trivial, h⟩)
    · exact Or.inr ⟨trivial, h⟩
  have hE_w_prob : μW.real E_w ≤ 1 / (n : ℝ) := by
    rcases Nat.eq_zero_or_pos (K_tilde n) with hKt0 | hKt_pos
    · have he : IsEmpty (Fin (K_tilde n)) := by rw [hKt0]; infer_instance
      have hsub : E_w = ∅ := by
        ext w0; simp only [E_w, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        intro _; exact ⟨⟨fun s ↦ he.elim s, fun a ↦ he.elim a⟩, fun s ↦ he.elim s⟩
      rw [hsub, measureReal_empty]; positivity
    · let q : ℝ := (r : ℝ) * ((dStar : ℝ) + 1) * tau + 1
      have hq_ge1 : (1 : ℝ) ≤ q := le_add_of_nonneg_left (by positivity)
      have hnq : 2 ≤ (n : ℝ) ^ q :=
        (show (2 : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn2).trans
          (Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hn1) hq_ge1)
      let M_blk : ℕ := Nat.floor ((n : ℝ) ^ q)
      have hKM_nat : K_tilde n * M_blk ≤ K_n n := by
        have h1 : (K_tilde n : ℝ) * (M_blk : ℝ) ≤ (K_n n : ℝ) :=
          (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
            (Nat.cast_nonneg _)).trans hovp
        exact_mod_cast h1
      let p_min : ℝ := (n : ℝ) ^ (-((r : ℝ) * ((dStar : ℝ) + 1)) * tau - 1 / 2)
      have hp_slice : ∀ I s, p_min ≤
          (initWeightLaw (K := 1) c1 c2 tau n).real
            {u : ParallelDNNWeights 1 dStar r L |
              (∀ (i : Fin r) (j : Fin (dStar + 1)),
                |u (.input 0 i j) - v n I s (.input 0 i j)| ≤ δ) ∧
              (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
                |u (.hidden l 0 i j) - v n I s (.hidden l 0 i j)| ≤ δ)} := fun I s ↦
        hp_min_le.trans (prob_initSlice_ball_ge hδ hRin hRhid
          (hv_in n hn1 I s) (fun l i j ↦ hv_hid n hn1 I l s i j))
      have hprob_w := prob_not_exists_good_injective_slice_interactionInitWeightLaw hKM_nat hp_slice
      have hM_ge : (1 / 2 : ℝ) * (n : ℝ) ^ q ≤ (M_blk : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ q)
        change (n : ℝ) ^ q < (M_blk : ℝ) + 1 at hfl
        linarith
      have hMp_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (M_blk : ℝ) * p_min := by
        have hq_sub : q + (-((r : ℝ) * ((dStar : ℝ) + 1)) * tau - 1 / 2) = 1 / 2 := by
          dsimp [q]; ring
        have hprod : (n : ℝ) ^ q * p_min = (n : ℝ) ^ (1 / 2 : ℝ) := by
          dsimp [p_min]; rw [← Real.rpow_add hn_pos, hq_sub]
        calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = ((1 / 2 : ℝ) * (n : ℝ) ^ q) * p_min := by
              rw [← hprod]; ring
          _ ≤ (M_blk : ℝ) * p_min :=
              mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hn_pos.le _)
      have hKt_le : (K_tilde n : ℝ) ≤ (n : ℝ) ^ kappa := by
        have hnq1 : 1 ≤ (n : ℝ) ^ q := by linarith
        exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hnq1).trans (hovp.trans hcap)
      have hchKt_le : (d.choose dStar : ℝ) * (K_tilde n : ℝ) ≤ (n : ℝ) ^ (kappa + 1) := by
        calc (d.choose dStar : ℝ) * (K_tilde n : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ kappa :=
              mul_le_mul hch_n hKt_le (Nat.cast_nonneg _) hn_pos.le
          _ = (n : ℝ) ^ (kappa + 1) := by
              rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
      have hexp_le : Real.exp (-(M_blk : ℝ) * p_min) ≤
          Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact hprob_w.trans ((mul_le_mul hchKt_le hexp_le (Real.exp_pos _).le
        (Real.rpow_nonneg hn_pos.le _)).trans hexp_h)
  exact (prod_bad_union_measureReal_le μW μn hBad_sub hE_w_prob hy_ev.1 hy_ev.2).trans_eq
    (by ring)

end Step3Bounds

end Papers.arxiv_2210_01443

end
