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

public import PaperLib.Probability.EmpiricalProcess.OffsetSquaredLoss
public import Papers.arxiv_2210_01443.Covering
public import Papers.arxiv_2210_01443.ErrorDecomposition
public import Papers.arxiv_2210_01443.InteractionCovering

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Concentration Tools, Box Clamping, and Offset Excess-Risk Expectation Bounds

Box-clamping reductions for empirical covering numbers, Step 3 exponential-square Chernoff and
independent subnetwork-slice initialization concentration bounds, and generic
offset squared-loss expectation wrappers on `XBox d α_X` under standard Lean axioms for Kohler and
Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `XBox`, `toXBox`, `continuous_toXBox`, `measurable_toXBox`, `coe_toXBox_of_mem`,
  `empLpCoveringNumber_pullback_val_le`, `hasCountablePointwiseDense_pullback_val`
* `prob_mean_sq_gt_le_chernoff`, `prob_exists_abs_gt_le_exp_sq`, `prob_symUniformLaw_ball_ge`,
  `prob_initSlice_ball_ge`, `prob_not_exists_good_injective_slice_initWeightLaw`,
  `prob_not_exists_good_injective_slice_interactionInitWeightLaw`
* `integral_posPart_pop_sub_two_emp_le_of_covering`,
  `integral_posPart_emp_sub_two_pop_le_of_covering`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{pth1eq1}` (lines 1423–1503): `prob_mean_sq_gt_le_chernoff`,
    `prob_exists_abs_gt_le_exp_sq`, `prob_initSlice_ball_ge`,
    `prob_not_exists_good_injective_slice_initWeightLaw`,
    `prob_not_exists_good_injective_slice_interactionInitWeightLaw`.
  - Section 4.2 Steps 4–5 (lines 1551–1684, 1904–1956): `XBox`, `toXBox`,
    `empLpCoveringNumber_pullback_val_le`, `integral_posPart_pop_sub_two_emp_le_of_covering`,
    `integral_posPart_emp_sub_two_pop_le_of_covering`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

/-! ### 1. Box Clamping and Covering Pullback -/

section BoxClamping

/-- Closed coordinate hypercube `[-α_X, α_X]^d` in `EuclideanSpace ℝ (Fin d)`. -/
abbrev XBox (d : ℕ) (α_X : ℝ) : Type :=
  {x : EuclideanSpace ℝ (Fin d) // ∀ j : Fin d, |x j| ≤ α_X}

/-- Clamps an arbitrary `x : EuclideanSpace ℝ (Fin d)` into `XBox d α_X` when `0 ≤ α_X`. -/
def toXBox {d : ℕ} {α_X : ℝ} (hα : 0 ≤ α_X) (x : EuclideanSpace ℝ (Fin d)) : XBox d α_X :=
  ⟨toLp 2 fun j ↦ truncBeta α_X (x j), fun j ↦ abs_truncBeta_le hα (x j)⟩

/-- Continuity of `toXBox hα`. -/
@[fun_prop] theorem continuous_toXBox {d : ℕ} {α_X : ℝ} (hα : 0 ≤ α_X) :
    Continuous (toXBox (d := d) hα) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
  refine continuous_pi fun j ↦ (continuous_truncBeta α_X).comp ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

/-- Borel measurability of `toXBox hα`. -/
@[fun_prop] theorem measurable_toXBox {d : ℕ} {α_X : ℝ} (hα : 0 ≤ α_X) :
    Measurable (toXBox (d := d) hα) :=
  (continuous_toXBox hα).measurable

/-- `toXBox` acts as the identity on vectors inside `[-α_X, α_X]^d`. -/
theorem coe_toXBox_of_mem {d : ℕ} {α_X : ℝ} (hα : 0 ≤ α_X) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ α_X) : (toXBox hα x).1 = x := by
  ext j; exact truncBeta_eq_self (hx j)

/-- Pullback of a function class on `EuclideanSpace ℝ (Fin d)` to `XBox d α_X` never increases
empirical `L_p` covering numbers. -/
theorem empLpCoveringNumber_pullback_val_le {d m : ℕ} {α_X p ε : ℝ}
    (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (w : Fin m → XBox d α_X) :
    empLpCoveringNumber p ε ((fun f (u : XBox d α_X) ↦ f u.1) '' ℱ) w ≤
      empLpCoveringNumber p ε ℱ (fun i ↦ (w i).1) := by
  classical
  refine le_iInf₂ fun C hC ↦ ?_
  have hcov : IsEmpLpCover p ε ((fun f (u : XBox d α_X) ↦ f u.1) '' ℱ) w
      (C.image fun g (u : XBox d α_X) ↦ g u.1) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hlt⟩ := hC f hf
    refine ⟨fun u ↦ g u.1, Finset.mem_image_of_mem _ hg, ?_⟩
    simpa [empLpDist_def] using hlt
  exact hcov.empLpCoveringNumber_le_card.trans (by exact_mod_cast Finset.card_image_le)

/-- Pullback along `Subtype.val : XBox d α_X → EuclideanSpace ℝ (Fin d)` preserves
`HasCountablePointwiseDense`. -/
theorem hasCountablePointwiseDense_pullback_val {d : ℕ} {α_X : ℝ}
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hℱ : HasCountablePointwiseDense ℱ) :
    HasCountablePointwiseDense ((fun f (u : XBox d α_X) ↦ f u.1) '' ℱ) := by
  rw [hasCountablePointwiseDense_def] at hℱ ⊢
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hℱ
  refine ⟨(fun f (u : XBox d α_X) ↦ f u.1) '' ℱ₀, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := hlim f hf
  exact ⟨fun k x ↦ u k x.1, fun k ↦ mem_image_of_mem _ (hu_mem k), fun x ↦ hu_lim x.1⟩

end BoxClamping

/-! ### 2. Step 3 Response Tail and Initial Weight Slice Concentration -/

section Step3Concentration

/-- Exponential-square Chernoff bound for empirical second moments: if `0 < c5` and
`M = ∫ exp (c5 * Y^2) dP < ∞`, then
`P^n {z | β < n⁻¹ ∑ i, (z i).2^2} ≤ (M / exp (c5 * β))^n`. -/
theorem prob_mean_sq_gt_le_chernoff {α : Type*} [MeasurableSpace α] (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] {c5 : ℝ} (hc5 : 0 < c5)
    (hexp : Integrable (fun z : α × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {n : ℕ} (hn : 1 ≤ n) {β : ℝ} :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → α × ℝ | β < (n : ℝ)⁻¹ * ∑ i : Fin n, (z i).2 ^ 2} ≤
      ((∫ z : α × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P) / Real.exp (c5 * β)) ^ n := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let M : ℝ := ∫ z : α × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P
  let W : Fin n → (Fin n → α × ℝ) → ℝ := fun i z ↦ Real.exp (c5 * (z i).2 ^ 2)
  have hprod_int : Integrable (fun z : Fin n → α × ℝ ↦ ∏ i : Fin n, W i z) μn := by
    simpa [W] using Integrable.fintype_prod (μ := fun _ : Fin n ↦ P) (fun _ : Fin n ↦ hexp)
  have hprod_eq : ∫ z : Fin n → α × ℝ, ∏ i : Fin n, W i z ∂μn = M ^ n := by
    simpa [W, μn, M] using
      integral_fintype_prod_eq_pow (ι := Fin n) (μ := P)
        (fun u : α × ℝ ↦ Real.exp (c5 * u.2 ^ 2))
  have hsub : {z : Fin n → α × ℝ | β < (n : ℝ)⁻¹ * ∑ i : Fin n, (z i).2 ^ 2} ⊆
      {z : Fin n → α × ℝ | Real.exp ((n : ℝ) * (c5 * β)) ≤ ∏ i : Fin n, W i z} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_gt : (n : ℝ) * (c5 * β) < ∑ i : Fin n, c5 * (z i).2 ^ 2 := by
      rw [← Finset.mul_sum]
      have h1 : (n : ℝ) * β < ∑ i : Fin n, (z i).2 ^ 2 := (lt_inv_mul_iff₀ hn_pos).mp hz
      nlinarith
    have hprod_exp : ∏ i : Fin n, W i z = Real.exp (∑ i : Fin n, c5 * (z i).2 ^ 2) := by
      simp only [W, Real.exp_sum]
    rw [hprod_exp]
    exact (Real.exp_lt_exp.mpr hsum_gt).le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μn)
    (ae_of_all μn fun z ↦ Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le) hprod_int
    (Real.exp ((n : ℝ) * (c5 * β)))
  have hexp_pos : 0 < Real.exp ((n : ℝ) * (c5 * β)) := Real.exp_pos _
  have hprob_le : μn.real {z : Fin n → α × ℝ | Real.exp ((n : ℝ) * (c5 * β)) ≤
      ∏ i : Fin n, W i z} ≤ M ^ n / Real.exp ((n : ℝ) * (c5 * β)) := by
    rw [le_div_iff₀' hexp_pos, ← hprod_eq]
    exact hmarkov
  refine (measureReal_mono hsub).trans (hprob_le.trans_eq ?_)
  rw [div_pow, ← Real.exp_nat_mul]

/-- Exponential-square union bound for sample response maxima:
`P^n {z | ∃ i, β < |(z i).2|} ≤ n * (∫ exp (c5 * Y^2) dP) / exp (c5 * β^2)`. -/
theorem prob_exists_abs_gt_le_exp_sq {α : Type*} [MeasurableSpace α] (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] {c5 : ℝ} (hc5 : 0 < c5)
    (hexp : Integrable (fun z : α × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P) (n : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) :
    (Measure.pi fun _ : Fin n ↦ P).real {z : Fin n → α × ℝ | ∃ i : Fin n, β < |(z i).2|} ≤
      (n : ℝ) * (∫ z : α × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P) / Real.exp (c5 * β ^ 2) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let M : ℝ := ∫ z : α × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P
  have hunion : {z : Fin n → α × ℝ | ∃ i : Fin n, β < |(z i).2|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), {z : Fin n → α × ℝ | β < |(z i).2|} := by
    ext z; simp
  have hterm (i : Fin n) : μn.real {z : Fin n → α × ℝ | β < |(z i).2|} ≤
      M / Real.exp (c5 * β ^ 2) := by
    have hsub : {z : Fin n → α × ℝ | β < |(z i).2|} ⊆
        {z : Fin n → α × ℝ | Real.exp (c5 * β ^ 2) ≤ Real.exp (c5 * (z i).2 ^ 2)} := by
      intro z hz
      simp only [mem_ofPred_eq] at hz ⊢
      have hsq : β ^ 2 < (z i).2 ^ 2 := by
        rw [← sq_abs (z i).2]
        exact (sq_lt_sq₀ hβ (abs_nonneg _)).mpr hz
      exact (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hsq hc5)).le
    have hW_int : Integrable (fun z : Fin n → α × ℝ ↦ Real.exp (c5 * (z i).2 ^ 2)) μn :=
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable hexp
    have hW_eq : ∫ z : Fin n → α × ℝ, Real.exp (c5 * (z i).2 ^ 2) ∂μn = M := by
      have hmap : μn.map (fun z : Fin n → α × ℝ ↦ z i) = P :=
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
      dsimp [M]
      rw [← hmap, integral_map (φ := fun z : Fin n → α × ℝ ↦ z i)
        (f := fun w : α × ℝ ↦ Real.exp (c5 * w.2 ^ 2))
        (measurable_pi_apply i).aemeasurable
        (((measurable_snd.pow_const 2).const_mul c5).exp).aestronglyMeasurable]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μn)
      (ae_of_all μn fun z ↦ (Real.exp_pos _).le) hW_int (Real.exp (c5 * β ^ 2))
    refine (measureReal_mono hsub).trans ?_
    rw [le_div_iff₀' (Real.exp_pos _), ← hW_eq]
    exact hmarkov
  rw [hunion]
  calc μn.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), {z | β < |(z i).2|}) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin n)), μn.real {z | β < |(z i).2|} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), M / Real.exp (c5 * β ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * M / Real.exp (c5 * β ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- One-dimensional symmetric uniform ball probability lower bound: for `0 < R`, `0 < δ`, and
`|a| ≤ R`, `(symUniformLaw R).real (Icc (a - δ) (a + δ)) ≥ min 1 (δ / (2 * R))`. -/
theorem prob_symUniformLaw_ball_ge {R δ a : ℝ} (hR : 0 < R) (hδ : 0 < δ) (ha : |a| ≤ R) :
    min 1 (δ / (2 * R)) ≤ (symUniformLaw R).real (Icc (a - δ) (a + δ)) := by
  let lo := max (-R) (a - δ)
  let hi := min R (a + δ)
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  have hlo_hi : lo ≤ hi := by
    dsimp [lo, hi]
    exact le_min (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hsub : Icc lo hi ⊆ Icc (a - δ) (a + δ) :=
    Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have hlen : min (2 * R) δ ≤ hi - lo := by
    dsimp [hi, lo]
    rcases le_total R (a + δ) with h1 | h1 <;> rcases le_total (-R) (a - δ) with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_left h1, max_eq_left h2]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h1, max_eq_right h2]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right h1, max_eq_left h2]
      exact (min_le_right _ _).trans (by linarith)
  have hprob_sub := measureReal_mono (μ := symUniformLaw R) hsub
  rw [symUniformLaw_real_Icc hR (le_max_left _ _) hlo_hi (min_le_left _ _)] at hprob_sub
  refine le_trans ?_ hprob_sub
  rw [le_div_iff₀ (by positivity : 0 < 2 * R)]
  calc min 1 (δ / (2 * R)) * (2 * R) = min (2 * R) δ := by
        rw [min_mul_of_nonneg _ _ (by positivity), one_mul, div_mul_cancel₀ _ (by positivity)]
    _ ≤ hi - lo := hlen

/-- Probability lower bound for a single subnetwork slice under `initWeightLaw (K := 1)` to fall
within coordinatewise `ℓ_∞` radius `δ > 0` of a target slice `v`. -/
theorem prob_initSlice_ball_ge {d r L n : ℕ} {c1 c2 tau δ : ℝ} (hδ : 0 < δ)
    (hR_in : 0 < c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) (hR_hid : 0 < c1 * Real.log n ^ 2)
    {v : ParallelDNNWeights 1 d r L}
    (hv_in : ∀ (i : Fin r) (j : Fin (d + 1)),
      |v (.input 0 i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau)
    (hv_hid : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
      |v (.hidden l 0 i j)| ≤ c1 * Real.log n ^ 2) :
    let R_in := c2 * Real.log n ^ 2 * (n : ℝ) ^ tau
    let R_hid := c1 * Real.log n ^ 2
    let p_in := min 1 (δ / (2 * R_in))
    let p_hid := min 1 (δ / (2 * R_hid))
    p_in ^ (r * (d + 1)) * p_hid ^ ((L - 1) * (r * (r + 1))) ≤
      (initWeightLaw (K := 1) c1 c2 tau n).real
        {u : ParallelDNNWeights 1 d r L |
          (∀ (i : Fin r) (j : Fin (d + 1)), |u (.input 0 i j) - v (.input 0 i j)| ≤ δ) ∧
          (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
            |u (.hidden l 0 i j) - v (.hidden l 0 i j)| ≤ δ)} := by
  intro R_in R_hid p_in p_hid
  let S : ParallelDNNIdx 1 d r L → Set ℝ := fun idx ↦
    match idx with
    | .input 0 i j => Icc (v (.input 0 i j) - δ) (v (.input 0 i j) + δ)
    | .hidden l 0 i j => Icc (v (.hidden l 0 i j) - δ) (v (.hidden l 0 i j) + δ)
    | .outer _ => Set.univ
  have hS_meas : ∀ idx, MeasurableSet (S idx) := fun idx ↦ by
    cases idx with
    | input k i j => obtain rfl := Fin.eq_zero k; exact measurableSet_Icc
    | hidden l k i j => obtain rfl := Fin.eq_zero k; exact measurableSet_Icc
    | outer _ => exact MeasurableSet.univ
  let E : Set (ParallelDNNWeights 1 d r L) :=
    {u | (∀ (i : Fin r) (j : Fin (d + 1)), |u (.input 0 i j) - v (.input 0 i j)| ≤ δ) ∧
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
        |u (.hidden l 0 i j) - v (.hidden l 0 i j)| ≤ δ)}
  have hpre : (EuclideanSpace.equiv (ParallelDNNIdx 1 d r L) ℝ).symm ⁻¹' E =
      Set.univ.pi S := by
    ext x
    have hx : ∀ idx : ParallelDNNIdx 1 d r L,
        ((EuclideanSpace.equiv (ParallelDNNIdx 1 d r L) ℝ).symm x) idx = x idx := fun _ ↦ rfl
    simp only [mem_preimage, E, mem_ofPred_eq, mem_univ_pi, S]
    constructor
    · rintro ⟨hin, hhid⟩ idx
      cases idx with
      | input k i j =>
        obtain rfl := Fin.eq_zero k
        have h := hin i j
        rw [hx (.input 0 i j)] at h
        obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp h
        exact ⟨by linarith, by linarith⟩
      | hidden l k i j =>
        obtain rfl := Fin.eq_zero k
        have h := hhid l i j
        rw [hx (.hidden l 0 i j)] at h
        obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp h
        exact ⟨by linarith, by linarith⟩
      | outer _ => trivial
    · intro h
      refine ⟨fun i j ↦ ?_, fun l i j ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := h (.input 0 i j)
        rw [hx (.input 0 i j)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · obtain ⟨h1, h2⟩ := h (.hidden l 0 i j)
        rw [hx (.hidden l 0 i j)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heq_real : (initWeightLaw (K := 1) c1 c2 tau n).real E =
      ∏ idx : ParallelDNNIdx 1 d r L, (initCoordLaw c1 c2 tau n idx).real (S idx) := by
    have hE_meas : MeasurableSet E := by
      have himg : E = (EuclideanSpace.equiv (ParallelDNNIdx 1 d r L) ℝ) ⁻¹' Set.univ.pi S := by
        ext u; rw [← hpre]; rfl
      rw [himg]
      exact (MeasurableSet.univ_pi hS_meas).preimage
        (EuclideanSpace.equiv (ParallelDNNIdx 1 d r L) ℝ).continuous.measurable
    rw [initWeightLaw_def, Measure.real_def,
      Measure.map_apply (EuclideanSpace.equiv (ParallelDNNIdx 1 d r L) ℝ).symm.continuous.measurable
        hE_meas, hpre, Measure.pi_pi]
    simp_rw [ENNReal.toReal_prod, Measure.real_def]
  rw [heq_real, ← (parallelDNNIdxEquiv 1 d r L).symm.prod_comp, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  have h_out : ∏ k : Fin 1, (initCoordLaw (d := d) (r := r) (L := L) c1 c2 tau n
      ((parallelDNNIdxEquiv 1 d r L).symm (.inr (.inr k)))).real
      (S ((parallelDNNIdxEquiv 1 d r L).symm (.inr (.inr k)))) = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    obtain rfl := Fin.eq_zero k
    change (initCoordLaw (d := d) (r := r) (L := L) c1 c2 tau n (.outer 0)).real Set.univ = 1
    exact probReal_univ
  have hp_in_nn : 0 ≤ p_in := le_min zero_le_one (div_nonneg hδ.le (by positivity))
  have hp_hid_nn : 0 ≤ p_hid := le_min zero_le_one (div_nonneg hδ.le (by positivity))
  have h_in : p_in ^ (r * (d + 1)) ≤ ∏ p : Fin 1 × Fin r × Fin (d + 1),
      (initCoordLaw (d := d) (r := r) (L := L) c1 c2 tau n
        ((parallelDNNIdxEquiv 1 d r L).symm (.inl p))).real
        (S ((parallelDNNIdxEquiv 1 d r L).symm (.inl p))) := by
    have hconst : p_in ^ (r * (d + 1)) = ∏ _p : Fin 1 × Fin r × Fin (d + 1), p_in := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_prod]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hp_in_nn) fun ⟨k, i, j⟩ _ ↦ ?_
    obtain rfl := Fin.eq_zero k
    change p_in ≤ (symUniformLaw R_in).real (Icc (v (.input 0 i j) - δ) (v (.input 0 i j) + δ))
    exact prob_symUniformLaw_ball_ge hR_in hδ (hv_in i j)
  have h_hid : p_hid ^ ((L - 1) * (r * (r + 1))) ≤
      ∏ p : Fin (L - 1) × Fin 1 × Fin r × Fin (r + 1),
      (initCoordLaw (d := d) (r := r) (L := L) c1 c2 tau n
        ((parallelDNNIdxEquiv 1 d r L).symm (.inr (.inl p)))).real
        (S ((parallelDNNIdxEquiv 1 d r L).symm (.inr (.inl p)))) := by
    have hconst : p_hid ^ ((L - 1) * (r * (r + 1))) =
        ∏ _p : Fin (L - 1) × Fin 1 × Fin r × Fin (r + 1), p_hid := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_prod]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hp_hid_nn) fun ⟨l, k, i, j⟩ _ ↦ ?_
    obtain rfl := Fin.eq_zero k
    change p_hid ≤ (symUniformLaw R_hid).real
      (Icc (v (.hidden l 0 i j) - δ) (v (.hidden l 0 i j) + δ))
    exact prob_symUniformLaw_ball_ge hR_hid hδ (hv_hid l i j)
  rw [h_out, mul_one]
  exact mul_le_mul h_in h_hid (pow_nonneg hp_hid_nn _)
    (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)

private lemma prob_block_not_exists_good_slice {K d r L K_tilde M n : ℕ}
    {c1 c2 tau δ p_min : ℝ} (hKM : K_tilde * M ≤ K)
    {v : Fin K_tilde → ParallelDNNWeights 1 d r L}
    (hp : ∀ s : Fin K_tilde, p_min ≤
      (initWeightLaw (K := 1) c1 c2 tau n).real
        {u : ParallelDNNWeights 1 d r L |
          (∀ (i : Fin r) (j : Fin (d + 1)), |u (.input 0 i j) - v s (.input 0 i j)| ≤ δ) ∧
          (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
            |u (.hidden l 0 i j) - v s (.hidden l 0 i j)| ≤ δ)}) :
    (initWeightLaw (K := K) c1 c2 tau n).real
        {w0 : ParallelDNNWeights K d r L |
          ¬ ∃ ι : Fin K_tilde ↪ Fin K, ∀ s : Fin K_tilde,
            (∀ (i : Fin r) (j : Fin (d + 1)),
              |subNetSlice (ι s) w0 (.input 0 i j) - v s (.input 0 i j)| ≤ δ) ∧
            (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
              |subNetSlice (ι s) w0 (.hidden l 0 i j) - v s (.hidden l 0 i j)| ≤ δ)} ≤
      (K_tilde : ℝ) * Real.exp (-(M : ℝ) * p_min) := by
  let μK := initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n
  let μ1 := initWeightLaw (K := 1) (d := d) (r := r) (L := L) c1 c2 tau n
  let G (s : Fin K_tilde) : Set (ParallelDNNWeights 1 d r L) :=
    {u | ∀ (i : Fin r) (j : Fin (d + 1)), |u (.input 0 i j) - v s (.input 0 i j)| ≤ δ} ∩
      {u | ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
        |u (.hidden l 0 i j) - v s (.hidden l 0 i j)| ≤ δ}
  have hG_meas (s : Fin K_tilde) : MeasurableSet (G s) := by
    refine MeasurableSet.inter ?_ ?_
    · rw [show {u : ParallelDNNWeights 1 d r L | ∀ (i : Fin r) (j : Fin (d + 1)),
          |u (.input 0 i j) - v s (.input 0 i j)| ≤ δ} =
          ⋂ (i : Fin r) (j : Fin (d + 1)),
            {u : ParallelDNNWeights 1 d r L | |u (.input 0 i j) - v s (.input 0 i j)| ≤ δ} by
          ext u; simp]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ)
          (ParallelDNNIdx.input 0 i j : ParallelDNNIdx 1 d r L)).continuous.sub
          continuous_const)) continuous_const |>.measurableSet
    · rw [show {u : ParallelDNNWeights 1 d r L |
          ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
            |u (.hidden l 0 i j) - v s (.hidden l 0 i j)| ≤ δ} =
          ⋂ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
            {u : ParallelDNNWeights 1 d r L | |u (.hidden l 0 i j) - v s (.hidden l 0 i j)| ≤ δ} by
          ext u; simp]
      exact MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun j ↦
          isClosed_le (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ)
            (ParallelDNNIdx.hidden l 0 i j : ParallelDNNIdx 1 d r L)).continuous.sub
            continuous_const)) continuous_const |>.measurableSet
  let blockIdx (s : Fin K_tilde) (t : Fin M) : Fin K :=
    ⟨s.1 * M + t.1, by
      have hs : s.1 + 1 ≤ K_tilde := Nat.succ_le_of_lt s.2
      have : s.1 * M + t.1 < K_tilde * M := by nlinarith [t.2]
      exact lt_of_lt_of_le this hKM⟩
  have hblock_inj (s : Fin K_tilde) : Function.Injective (blockIdx s) := fun t₁ t₂ h ↦ by
    have hv : s.1 * M + t₁.1 = s.1 * M + t₂.1 := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel hv)
  let Bad (s : Fin K_tilde) : Set (ParallelDNNWeights K d r L) :=
    ⋂ t : Fin M, (subNetSlice (blockIdx s t)) ⁻¹' (G s)ᶜ
  have hsub : {w0 : ParallelDNNWeights K d r L |
      ¬ ∃ ι : Fin K_tilde ↪ Fin K, ∀ s : Fin K_tilde, subNetSlice (ι s) w0 ∈ G s} ⊆
      ⋃ s : Fin K_tilde, Bad s := by
    intro w0 hw0
    by_contra hnone
    simp only [mem_iUnion, not_exists, Bad, mem_iInter, mem_preimage, mem_compl_iff,
      not_forall, not_not] at hnone
    choose t ht using hnone
    let ι : Fin K_tilde ↪ Fin K :=
      { toFun := fun s ↦ blockIdx s (t s)
        inj' := fun s₁ s₂ heq ↦ by
          have hv : s₁.1 * M + (t s₁).1 = s₂.1 * M + (t s₂).1 := congrArg Fin.val heq
          rcases lt_trichotomy s₁.1 s₂.1 with h1 | h1 | h1
          · exfalso; have := Nat.succ_le_of_lt h1; nlinarith [(t s₁).2]
          · exact Fin.ext h1
          · exfalso; have := Nat.succ_le_of_lt h1; nlinarith [(t s₂).2] }
    exact hw0 ⟨ι, ht⟩
  have hindep := iIndepFun_subNetSlice_initWeightLaw (K := K) (d := d) (r := r) (L := L)
    c1 c2 tau n
  have hBad_le (s : Fin K_tilde) : μK.real (Bad s) ≤ Real.exp (-(M : ℝ) * p_min) := by
    have hind_s := hindep.precomp (hblock_inj s)
    have hprod_meas := hind_s.meas_iInter
      (s := fun t ↦ (subNetSlice (blockIdx s t)) ⁻¹' (G s)ᶜ)
      fun t ↦ ⟨(G s)ᶜ, (hG_meas s).compl, rfl⟩
    have hps : p_min ≤ μ1.real (G s) := by simpa [μ1, G, Set.inter_def] using hp s
    have hp_G : μ1.real (G s)ᶜ ≤ 1 - p_min := by
      rw [probReal_compl_eq_one_sub (hG_meas s)]; linarith
    have hterm_le (t : Fin M) :
        μK.real ((subNetSlice (blockIdx s t)) ⁻¹' (G s)ᶜ) ≤ 1 - p_min := by
      rw [Measure.real_def,
        ← Measure.map_apply (subNetSlice (blockIdx s t)).continuous.measurable (hG_meas s).compl,
        map_subNetSlice_initWeightLaw]
      exact hp_G
    have h_nn (t : Fin M) : 0 ≤ μK.real ((subNetSlice (blockIdx s t)) ⁻¹' (G s)ᶜ) :=
      measureReal_nonneg
    have hprod_real : μK.real (Bad s) =
        ∏ t : Fin M, μK.real ((subNetSlice (blockIdx s t)) ⁻¹' (G s)ᶜ) := by
      rw [show Bad s = ⋂ t : Fin M, (subNetSlice (blockIdx s t)) ⁻¹' (G s)ᶜ from rfl,
        Measure.real_def, hprod_meas, ENNReal.toReal_prod]
      rfl
    have h1_sub_nn : 0 ≤ 1 - p_min := by
      have : p_min ≤ 1 := hps.trans measureReal_le_one
      linarith
    have hexp_base : 1 - p_min ≤ Real.exp (-p_min) := by
      linarith [Real.add_one_le_exp (-p_min)]
    rw [hprod_real]
    calc ∏ t : Fin M, μK.real ((subNetSlice (blockIdx s t)) ⁻¹' (G s)ᶜ) ≤
          ∏ _t : Fin M, (1 - p_min) :=
            Finset.prod_le_prod₀ (fun t _ ↦ h_nn t) fun t _ ↦ hterm_le t
      _ = (1 - p_min) ^ M := by simp
      _ ≤ (Real.exp (-p_min)) ^ M := pow_le_pow_left₀ h1_sub_nn hexp_base M
      _ = Real.exp (-(M : ℝ) * p_min) := by rw [← Real.exp_nat_mul]; ring_nf
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc ∑ s : Fin K_tilde, μK.real (Bad s) ≤
        ∑ _s : Fin K_tilde, Real.exp (-(M : ℝ) * p_min) :=
          Finset.sum_le_sum fun s _ ↦ hBad_le s
    _ = (K_tilde : ℝ) * Real.exp (-(M : ℝ) * p_min) := by simp

/-- Step 3 injective good-slice failure probability bound for `initWeightLaw`. -/
theorem prob_not_exists_good_injective_slice_initWeightLaw {K d r L K_tilde M n : ℕ}
    {c1 c2 tau δ p_min : ℝ} (hKM : K_tilde * M ≤ K)
    {v : Fin K_tilde → ParallelDNNWeights 1 d r L}
    (hp : ∀ s : Fin K_tilde, p_min ≤
      (initWeightLaw (K := 1) c1 c2 tau n).real
        {u : ParallelDNNWeights 1 d r L |
          (∀ (i : Fin r) (j : Fin (d + 1)), |u (.input 0 i j) - v s (.input 0 i j)| ≤ δ) ∧
          (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
            |u (.hidden l 0 i j) - v s (.hidden l 0 i j)| ≤ δ)}) :
    (initWeightLaw (K := K) c1 c2 tau n).real
        {w0 : ParallelDNNWeights K d r L |
          ¬ ∃ ι : Fin K_tilde ↪ Fin K, ∀ s : Fin K_tilde,
            (∀ (i : Fin r) (j : Fin (d + 1)),
              |subNetSlice (ι s) w0 (.input 0 i j) - v s (.input 0 i j)| ≤ δ) ∧
            (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
              |subNetSlice (ι s) w0 (.hidden l 0 i j) - v s (.hidden l 0 i j)| ≤ δ)} ≤
      (K_tilde : ℝ) * Real.exp (-(M : ℝ) * p_min) :=
  prob_block_not_exists_good_slice hKM hp

/-- Step 3 injective good-slice failure probability bound for `interactionInitWeightLaw`. -/
theorem prob_not_exists_good_injective_slice_interactionInitWeightLaw
    {K d dStar r L K_tilde M n : ℕ} {c1 c2 tau δ p_min : ℝ} (hKM : K_tilde * M ≤ K)
    {v : {S : Finset (Fin d) // S.card = dStar} → Fin K_tilde → ParallelDNNWeights 1 dStar r L}
    (hp : ∀ I s, p_min ≤
      (initWeightLaw (K := 1) c1 c2 tau n).real
        {u : ParallelDNNWeights 1 dStar r L |
          (∀ (i : Fin r) (j : Fin (dStar + 1)), |u (.input 0 i j) - v I s (.input 0 i j)| ≤ δ) ∧
          (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
            |u (.hidden l 0 i j) - v I s (.hidden l 0 i j)| ≤ δ)}) :
    (interactionInitWeightLaw (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
        c1 c2 tau n).real
        {w0 : InteractionDNNWeights K d dStar r L |
          ¬ ∀ I : {S : Finset (Fin d) // S.card = dStar},
            ∃ ι : Fin K_tilde ↪ Fin K, ∀ s : Fin K_tilde,
              (∀ (i : Fin r) (j : Fin (dStar + 1)),
                |subNetSlice (ι s) (interactionSlice I w0) (.input 0 i j) -
                  v I s (.input 0 i j)| ≤ δ) ∧
              (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
                |subNetSlice (ι s) (interactionSlice I w0) (.hidden l 0 i j) -
                  v I s (.hidden l 0 i j)| ≤ δ)} ≤
      (d.choose dStar : ℝ) * (K_tilde : ℝ) * Real.exp (-(M : ℝ) * p_min) := by
  let μ := interactionInitWeightLaw (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
    c1 c2 tau n
  let E_I (I : {S : Finset (Fin d) // S.card = dStar}) :
      Set (ParallelDNNWeights K dStar r L) :=
    {u | ¬ ∃ ι : Fin K_tilde ↪ Fin K, ∀ s : Fin K_tilde,
      (∀ (i : Fin r) (j : Fin (dStar + 1)),
        |subNetSlice (ι s) u (.input 0 i j) - v I s (.input 0 i j)| ≤ δ) ∧
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
        |subNetSlice (ι s) u (.hidden l 0 i j) - v I s (.hidden l 0 i j)| ≤ δ)}
  have hE_meas (I : {S : Finset (Fin d) // S.card = dStar}) : MeasurableSet (E_I I) := by
    have hrew : E_I I = (⋃ ι : Fin K_tilde ↪ Fin K, ⋂ s : Fin K_tilde,
        (⋂ (i : Fin r) (j : Fin (dStar + 1)),
          {u : ParallelDNNWeights K dStar r L |
            |subNetSlice (ι s) u (.input 0 i j) - v I s (.input 0 i j)| ≤ δ}) ∩
        (⋂ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
          {u : ParallelDNNWeights K dStar r L |
            |subNetSlice (ι s) u (.hidden l 0 i j) - v I s (.hidden l 0 i j)| ≤ δ}))ᶜ := by
      ext u
      simp only [E_I, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_iInter, mem_inter_iff]
    rw [hrew]
    refine (MeasurableSet.iUnion fun ι : Fin K_tilde ↪ Fin K ↦
      MeasurableSet.iInter fun s ↦ MeasurableSet.inter ?_ ?_).compl
    · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ)
          (.input 0 i j)).comp (subNetSlice (ι s))).continuous.sub continuous_const))
          continuous_const |>.measurableSet
    · exact MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun j ↦
          isClosed_le (continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ)
            (.hidden l 0 i j)).comp (subNetSlice (ι s))).continuous.sub continuous_const))
            continuous_const |>.measurableSet
  have hunion : {w0 : InteractionDNNWeights K d dStar r L |
      ¬ ∀ I, ∃ ι : Fin K_tilde ↪ Fin K, ∀ s : Fin K_tilde,
        (∀ (i : Fin r) (j : Fin (dStar + 1)),
          |subNetSlice (ι s) (interactionSlice I w0) (.input 0 i j) -
            v I s (.input 0 i j)| ≤ δ) ∧
        (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
          |subNetSlice (ι s) (interactionSlice I w0) (.hidden l 0 i j) -
            v I s (.hidden l 0 i j)| ≤ δ)} =
      ⋃ I : {S : Finset (Fin d) // S.card = dStar}, (interactionSlice I) ⁻¹' (E_I I) := by
    ext w0
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, E_I]
    exact not_forall
  have hterm (I : {S : Finset (Fin d) // S.card = dStar}) :
      μ.real ((interactionSlice I) ⁻¹' (E_I I)) ≤
        (K_tilde : ℝ) * Real.exp (-(M : ℝ) * p_min) := by
    rw [Measure.real_def,
      ← Measure.map_apply (interactionSlice I).continuous.measurable (hE_meas I),
      map_interactionSlice_interactionInitWeightLaw]
    exact prob_not_exists_good_injective_slice_initWeightLaw hKM (hp I)
  rw [hunion]
  calc μ.real (⋃ I : {S : Finset (Fin d) // S.card = dStar}, (interactionSlice I) ⁻¹' (E_I I)) ≤
        ∑ I : {S : Finset (Fin d) // S.card = dStar},
          μ.real ((interactionSlice I) ⁻¹' (E_I I)) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _I : {S : Finset (Fin d) // S.card = dStar},
          (K_tilde : ℝ) * Real.exp (-(M : ℝ) * p_min) := Finset.sum_le_sum fun I _ ↦ hterm I
    _ = (d.choose dStar : ℝ) * (K_tilde : ℝ) * Real.exp (-(M : ℝ) * p_min) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Step3Concentration

/-! ### 3. Generic Offset Squared-Loss Expectation Wrappers on `XBox` -/

section OffsetRiskExpectation

private lemma truncRegFn_div_orth {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsProbabilityMeasure P] {α_X β : ℝ} (hα : 0 ≤ α_X) (hβ_pos : 0 < β)
    (hsupp : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X) :
    let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
      fun z ↦ (toXBox hα z.1, truncBeta β z.2 / β)
    let P_div : Measure (XBox d α_X × ℝ) := P.map gmap
    let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
    ∀ h : XBox d α_X → ℝ, Measurable h → (∃ C : ℝ, ∀ u, |h u| ≤ C) →
      ∫ w : XBox d α_X × ℝ, (w.2 - m_div w.1) * h w.1 ∂P_div = 0 := by
  intro gmap P_div m_div h hh ⟨C, hC⟩
  have hm_map : Measurable gmap :=
    (measurable_toXBox hα).comp measurable_fst |>.prodMk
      (((measurable_truncBeta β).comp measurable_snd).div_const β)
  have hm_div_meas : Measurable m_div :=
    ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
  have hint_meas : StronglyMeasurable (fun w : XBox d α_X × ℝ ↦ (w.2 - m_div w.1) * h w.1) :=
    ((measurable_snd.sub (hm_div_meas.comp measurable_fst)).mul
      (hh.comp measurable_fst)).stronglyMeasurable
  rw [integral_map hm_map.aemeasurable hint_meas.aestronglyMeasurable]
  let h' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h (toXBox hα x) / β
  have hh'_meas : Measurable h' := (hh.comp (measurable_toXBox hα)).div_const β
  have hh'_bdd : ∃ C' : ℝ, ∀ x, |h' x| ≤ C' := ⟨C / β, fun x ↦ by
    rw [abs_div, abs_of_pos hβ_pos]; exact div_le_div_of_nonneg_right (hC _) hβ_pos.le⟩
  have hae : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (truncBeta β z.2 / β - m_div (toXBox hα z.1)) * h (toXBox hα z.1)) =ᵐ[P]
      fun z ↦ (truncBeta β z.2 - truncRegFn P β z.1) * h' z.1 := by
    filter_upwards [hsupp] with z hz
    have hcoe : (toXBox hα z.1).1 = z.1 := coe_toXBox_of_mem hα hz
    dsimp [m_div, h']; rw [hcoe]; ring
  rw [integral_congr_ae hae]
  exact integral_truncBeta_sub_truncRegFn_mul_eq_zero P hβ_pos.le h' hh'_meas hh'_bdd

private lemma map_pi_toXBox_truncBeta {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsProbabilityMeasure P] {α_X β : ℝ} (hα : 0 ≤ α_X) :
    let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
      fun z ↦ (toXBox hα z.1, truncBeta β z.2 / β)
    (Measure.pi fun _ : Fin n ↦ P).map (fun z i ↦ gmap (z i)) =
      Measure.pi fun _ : Fin n ↦ P.map gmap := by
  intro gmap
  have hm : Measurable gmap :=
    (measurable_toXBox hα).comp measurable_fst |>.prodMk
      (((measurable_truncBeta β).comp measurable_snd).div_const β)
  exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ P) (f := fun _ ↦ gmap)
    (fun _ ↦ hm.aemeasurable)

private lemma finset_sup'_congr {κ α : Type*} [SemilatticeSup α] {s t : Finset κ} (hst : s = t)
    (hs : s.Nonempty) (ht : t.Nonempty) (g : κ → α) : s.sup' hs g = t.sup' ht g := by
  subst hst; rfl

private lemma measurable_finset_sup'_real {κ α : Type*} [MeasurableSpace α]
    (s : Finset κ) (hs : s.Nonempty) (f : κ → α → ℝ) (hf : ∀ k ∈ s, Measurable (f k)) :
    Measurable (fun x ↦ s.sup' hs (fun k ↦ f k x)) := by
  classical
  have main : ∀ m : ℕ, ∀ (t : Finset κ) (ht : t.Nonempty), t.card = m →
      (∀ k ∈ t, Measurable (f k)) → Measurable (fun x ↦ t.sup' ht (fun k ↦ f k x)) := by
    intro m
    induction m with
    | zero =>
      intro t ht hcard _
      have hpos := ht.card_pos
      omega
    | succ m ih =>
      intro t ht hcard hft
      rcases m with _ | m
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
        simpa using hft a (Finset.mem_singleton_self a)
      · obtain ⟨a, hat⟩ := ht
        have hne : (t.erase a).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hat, hcard]; omega)
        have ht_ne : t.Nonempty := ⟨a, hat⟩
        have h_eq : (fun x ↦ t.sup' ht_ne (fun k ↦ f k x)) =
            fun x ↦ f a x ⊔ (t.erase a).sup' hne (fun k ↦ f k x) := by
          ext x
          have hti : t = insert a (t.erase a) := (Finset.insert_erase hat).symm
          exact (finset_sup'_congr hti ht_ne ⟨a, Finset.mem_insert_self a _⟩
            (fun k ↦ f k x)).trans (Finset.sup'_insert hne (f := fun k ↦ f k x) (b := a))
        have h_sub : Measurable (fun x ↦ f a x ⊔ (t.erase a).sup' hne (fun k ↦ f k x)) :=
          (hft a hat).max (ih (t.erase a) hne
            (by rw [Finset.card_erase_of_mem hat, hcard]; simp)
            fun k hk ↦ hft k (Finset.mem_of_mem_erase hk))
        simpa only [← h_eq] using h_sub
  exact main s.card s hs rfl hf

private lemma measurable_offsetPopExcessRisk_of_joint {d n : ℕ} {α_X : ℝ}
    (P_div : Measure (XBox d α_X × ℝ)) [IsProbabilityMeasure P_div] {β : ℝ}
    {m_div : XBox d α_X → ℝ} (hm_div : Measurable m_div)
    {g : (Fin n → XBox d α_X × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_joint : Measurable (fun p : (Fin n → XBox d α_X × ℝ) × XBox d α_X ↦ g p.1 p.2.1)) :
    Measurable (fun z_div ↦ offsetPopExcessRisk P_div m_div (fun u ↦ g z_div u.1 / β)) := by
  let Φ : (Fin n → XBox d α_X × ℝ) × (XBox d α_X × ℝ) → ℝ := fun p ↦
    (g p.1 p.2.1.1 / β - p.2.2) ^ 2 - (m_div p.2.1 - p.2.2) ^ 2
  have hg_comp : Measurable (fun p : (Fin n → XBox d α_X × ℝ) × (XBox d α_X × ℝ) ↦
      g p.1 p.2.1.1) :=
    hg_joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_comp : Measurable (fun p : (Fin n → XBox d α_X × ℝ) × (XBox d α_X × ℝ) ↦
      m_div p.2.1) :=
    hm_div.comp (measurable_fst.comp measurable_snd)
  have hy_comp : Measurable (fun p : (Fin n → XBox d α_X × ℝ) × (XBox d α_X × ℝ) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hΦ_meas : Measurable Φ :=
    (((hg_comp.div_const β).sub hy_comp).pow_const 2).sub ((hm_comp.sub hy_comp).pow_const 2)
  simpa only [offsetPopExcessRisk_def, offsetExcessLoss_apply] using
    hΦ_meas.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_offsetEmpExcessRisk_of_joint {d n : ℕ} {α_X β : ℝ}
    {m_div : XBox d α_X → ℝ} (hm_div : Measurable m_div)
    {g : (Fin n → XBox d α_X × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_joint : Measurable (fun p : (Fin n → XBox d α_X × ℝ) × XBox d α_X ↦ g p.1 p.2.1)) :
    Measurable (fun z_div ↦ offsetEmpExcessRisk z_div m_div (fun u ↦ g z_div u.1 / β)) := by
  simp_rw [offsetEmpExcessRisk_eq_inv_mul_sum, offsetExcessLoss_apply]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hg_i : Measurable (fun z_div : Fin n → XBox d α_X × ℝ ↦ g z_div (z_div i).1.1) :=
    hg_joint.comp (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply i)))
  have hm_i : Measurable (fun z_div : Fin n → XBox d α_X × ℝ ↦ m_div (z_div i).1) :=
    hm_div.comp (measurable_fst.comp (measurable_pi_apply i))
  have hy_i : Measurable (fun z_div : Fin n → XBox d α_X × ℝ ↦ (z_div i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  exact (((hg_i.div_const β).sub hy_i).pow_const 2).sub ((hm_i.sub hy_i).pow_const 2)

private lemma abs_offsetPopExcessRisk_le_eight {α : Type*} [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] (hY : ∀ᵐ w ∂P, |w.2| ≤ 1)
    {m g : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ u, |m u| ≤ 1)
    (hg_meas : Measurable g) (hg_bdd : ∀ u, |g u| ≤ 1) :
    |offsetPopExcessRisk P m g| ≤ 8 := by
  have hint : Integrable (offsetExcessLoss m g) P :=
    integrable_offsetExcessLoss P (B := 1) hY hm_meas hm_bdd hg_meas hg_bdd
  rw [offsetPopExcessRisk_def]
  refine (norm_integral_le_integral_norm (offsetExcessLoss m g)).trans ?_
  refine (integral_mono_ae hint.norm (integrable_const (8 : ℝ)) (hY.mono fun w hw ↦ ?_)).trans_eq ?_
  · have h8 := (abs_offsetExcessLoss_le (hm_bdd w.1) (hg_bdd w.1) hw).2
    simpa [Real.norm_eq_abs] using h8
  · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma abs_offsetEmpExcessRisk_le_eight {α : Type*} {n : ℕ} (z : Fin n → α × ℝ)
    (hz : ∀ i : Fin n, |(z i).2| ≤ 1) {m g : α → ℝ} (hm_bdd : ∀ u, |m u| ≤ 1)
    (hg_bdd : ∀ u, |g u| ≤ 1) :
    |offsetEmpExcessRisk z m g| ≤ 8 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [offsetEmpExcessRisk_of_ne_zero hn]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, offsetExcessLoss m g (z i)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |offsetExcessLoss m g (z i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (8 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            simpa using (abs_offsetExcessLoss_le (hm_bdd (z i).1) (hg_bdd (z i).1) (hz i)).2)
            (inv_nonneg.mpr hn_pos.le)
      _ = 8 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

/-- Generic normalized Step 4 expectation bound for
`max 0 (R_{P_div, m_div}(g) - 2 R̂_{z_div, m_div}(g))` over `z ~ P^n`, using
`OffsetSquaredLoss.integral_le_of_offsetExcessRisk_tail_of_toNat` at `B = 1`. -/
theorem integral_posPart_pop_sub_two_emp_le_of_covering {d n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {α_X β : ℝ} (hα : 0 ≤ α_X) (hβ : 0 < β)
    (hsupp : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hℱ_meas : ∀ g ∈ ℱ, Measurable g)
    (hℱ_bdd : ∀ g ∈ ℱ, ∀ x : XBox d α_X, |g x.1| ≤ β)
    (hℱ_dense : HasCountablePointwiseDense ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ))
    {u₀ M_cov : ℝ} (hu₀ : 0 < u₀) (hM_cov : 0 ≤ M_cov)
    (hcov_fin : ∀ w : Fin (2 * n) → XBox d α_X,
      empLpCoveringNumber 1 (u₀ / 80) ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) w ≠ ⊤)
    (hcov_le : ∀ w : Fin (2 * n) → XBox d α_X,
      ((empLpCoveringNumber 1 (u₀ / 80)
        ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) w).toNat : ℝ) ≤ M_cov)
    {Ω_div : Set (Fin n → XBox d α_X × ℝ)} (hΩ_meas : MeasurableSet Ω_div)
    {g_div : (Fin n → XBox d α_X × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_joint : Measurable (fun p : (Fin n → XBox d α_X × ℝ) × XBox d α_X ↦ g_div p.1 p.2.1))
    (hg_mem : ∀ z_div ∈ Ω_div, g_div z_div ∈ ℱ)
    {W : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hW_int : Integrable W (Measure.pi fun _ : Fin n ↦ P))
    (hW_le : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P),
      W z ≤ let z_div : Fin n → XBox d α_X × ℝ :=
          fun i ↦ (toXBox hα (z i).1, truncBeta β (z i).2 / β)
        Ω_div.indicator (fun u_div ↦
          max 0 (offsetPopExcessRisk (P.map fun z ↦ (toXBox hα z.1, truncBeta β z.2 / β))
              (fun u ↦ truncRegFn P β u.1 / β) (fun u ↦ g_div u_div u.1 / β) -
            2 * offsetEmpExcessRisk u_div (fun u ↦ truncRegFn P β u.1 / β)
              (fun u ↦ g_div u_div u.1 / β))) z_div) :
    ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, W z ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      u₀ + (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136) := by
  let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
    fun z ↦ (toXBox hα z.1, truncBeta β z.2 / β)
  have hm_map : Measurable gmap :=
    (measurable_toXBox hα).comp measurable_fst |>.prodMk
      (((measurable_truncBeta β).comp measurable_snd).div_const β)
  let P_div : Measure (XBox d α_X × ℝ) := P.map gmap
  have hPdiv_prob : IsProbabilityMeasure P_div :=
    (Measure.isProbabilityMeasure_map_iff hm_map.aemeasurable).mpr inferInstance
  let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
  let ℱ_div : Set (XBox d α_X → ℝ) := (fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ
  let μn := Measure.pi fun _ : Fin n ↦ P
  let μn_div := Measure.pi fun _ : Fin n ↦ P_div
  have hmap_pi : μn.map (fun z i ↦ gmap (z i)) = μn_div := map_pi_toXBox_truncBeta P hα
  have hY_div : ∀ᵐ w ∂P_div, |w.2| ≤ 1 := by
    refine (ae_map_iff hm_map.aemeasurable
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet).mpr
      (ae_of_all P fun z ↦ ?_)
    change |truncBeta β z.2 / β| ≤ 1
    rw [abs_div, abs_of_pos hβ]
    exact (div_le_one hβ).mpr (abs_truncBeta_le hβ.le z.2)
  have hm_div_meas : Measurable m_div :=
    ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
  have hm_div_bdd : ∀ u : XBox d α_X, |m_div u| ≤ 1 := fun u ↦ by
    dsimp [m_div]; rw [abs_div, abs_of_pos hβ]
    exact (div_le_one hβ).mpr (abs_truncRegFn_le P hβ.le u.1)
  have horth_div := truncRegFn_div_orth P hα hβ hsupp
  have hℱ_div_meas : ∀ g ∈ ℱ_div, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact ((hℱ_meas f hf).comp measurable_subtype_coe).div_const β
  have hℱ_div_bdd : ∀ g ∈ ℱ_div, ∀ u : XBox d α_X, |g u| ≤ 1 := by
    rintro _ ⟨f, hf, rfl⟩ u
    rw [abs_div, abs_of_pos hβ]; exact (div_le_one hβ).mpr (hℱ_bdd f hf u)
  let raw (z_div : Fin n → XBox d α_X × ℝ) : ℝ :=
    max 0 (offsetPopExcessRisk P_div m_div (fun u ↦ g_div z_div u.1 / β) -
      2 * offsetEmpExcessRisk z_div m_div (fun u ↦ g_div z_div u.1 / β))
  let W_div : (Fin n → XBox d α_X × ℝ) → ℝ := Ω_div.indicator raw
  have hraw_meas : Measurable raw :=
    measurable_const.max ((measurable_offsetPopExcessRisk_of_joint P_div hm_div_meas hg_joint).sub
      (measurable_const.mul (measurable_offsetEmpExcessRisk_of_joint hm_div_meas hg_joint)))
  have hW_div_meas : Measurable W_div := hraw_meas.indicator hΩ_meas
  have hz_div_ae : ∀ᵐ z_div ∂μn_div, ∀ i : Fin n, |(z_div i).2| ≤ 1 := by
    rw [eventually_all]; intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ P_div) i).quasiMeasurePreserving.ae hY_div
  have hW_div_int : Integrable W_div μn_div := by
    refine Integrable.of_bound hW_div_meas.aestronglyMeasurable 24
      (hz_div_ae.mono fun z_div hz ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [W_div]
    by_cases hzΩ : z_div ∈ Ω_div
    · rw [Set.indicator_of_mem hzΩ]
      have hg_mem' := hg_mem z_div hzΩ
      have hpop := abs_offsetPopExcessRisk_le_eight P_div hY_div hm_div_meas hm_div_bdd
        (hℱ_div_meas _ ⟨_, hg_mem', rfl⟩) (hℱ_div_bdd _ ⟨_, hg_mem', rfl⟩)
      have hemp := abs_offsetEmpExcessRisk_le_eight z_div hz hm_div_bdd
        (hℱ_div_bdd _ ⟨_, hg_mem', rfl⟩)
      have hsub : |offsetPopExcessRisk P_div m_div (fun u ↦ g_div z_div u.1 / β) -
          2 * offsetEmpExcessRisk z_div m_div (fun u ↦ g_div z_div u.1 / β)| ≤ 24 :=
        (abs_sub _ _).trans (by
          rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
          linarith)
      dsimp [raw]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) ((le_abs_self _).trans hsub)
    · rw [Set.indicator_of_notMem hzΩ, abs_zero]; norm_num
  have hW_div_nn : 0 ≤ᵐ[μn_div] W_div := ae_of_all μn_div fun z_div ↦ by
    dsimp [W_div]; exact Set.indicator_nonneg (fun _ _ ↦ le_max_left _ _) _
  have hW_div_tail : ∀ᵐ z_div ∂μn_div, ∀ u ≥ u₀, W_div z_div > u →
      ∃ g ∈ ℱ_div, |offsetPopExcessRisk P_div m_div g - offsetEmpExcessRisk z_div m_div g| >
        (u + offsetPopExcessRisk P_div m_div g) / 2 :=
    ae_of_all μn_div fun z_div u hu hgt ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le hu₀ hu
      dsimp [W_div] at hgt
      by_cases hzΩ : z_div ∈ Ω_div
      · rw [Set.indicator_of_mem hzΩ] at hgt
        have hg_in : (fun x : XBox d α_X ↦ g_div z_div x.1 / β) ∈ ℱ_div :=
          ⟨_, hg_mem z_div hzΩ, rfl⟩
        have hdiff_gt : offsetPopExcessRisk P_div m_div (fun x ↦ g_div z_div x.1 / β) -
            2 * offsetEmpExcessRisk z_div m_div (fun x ↦ g_div z_div x.1 / β) > u := by
          dsimp [raw] at hgt
          exact (lt_max_iff.mp hgt).resolve_left (not_lt.mpr hu_pos.le)
        have hpop_nn : 0 ≤ offsetPopExcessRisk P_div m_div (fun x ↦ g_div z_div x.1 / β) :=
          offsetPopExcessRisk_nonneg P_div hY_div hm_div_meas hm_div_bdd horth_div
            (hℱ_div_meas _ hg_in) (hℱ_div_bdd _ hg_in)
        refine ⟨_, hg_in, (show (u + offsetPopExcessRisk P_div m_div
            (fun x ↦ g_div z_div x.1 / β)) / 2 <
          offsetPopExcessRisk P_div m_div (fun x ↦ g_div z_div x.1 / β) -
            offsetEmpExcessRisk z_div m_div (fun x ↦ g_div z_div x.1 / β) by
          linarith).trans_le (le_abs_self _)⟩
      · rw [Set.indicator_of_notMem hzΩ] at hgt; linarith
  have hcov_fin' : ∀ w : Fin (2 * n) → XBox d α_X,
      empLpCoveringNumber 1 (u₀ / (80 * 1)) ℱ_div w ≠ ⊤ := by simpa using hcov_fin
  have hcov_le' : ∀ w : Fin (2 * n) → XBox d α_X,
      ((empLpCoveringNumber 1 (u₀ / (80 * 1)) ℱ_div w).toNat : ℝ) ≤ M_cov := by
    simpa using hcov_le
  have hint_div : ∫ z_div, W_div z_div ∂μn_div ≤
      u₀ + (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136) := by
    refine (integral_le_of_offsetExcessRisk_tail_of_toNat P_div (B := 1) zero_lt_one hY_div
      hm_div_meas hm_div_bdd horth_div hℱ_div_meas hℱ_div_bdd hℱ_dense hn hu₀ hM_cov hcov_fin'
      hcov_le' hW_div_int hW_div_nn hW_div_tail).trans_eq ?_
    simp only [one_pow, mul_one]
  have hm_pi : Measurable (fun (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin n) ↦
      gmap (z i)) :=
    measurable_pi_iff.mpr fun i ↦ hm_map.comp (measurable_pi_apply i)
  have hW_comp_int : Integrable (fun z ↦ W_div (fun i ↦ gmap (z i))) μn :=
    (integrable_map_measure hW_div_meas.aestronglyMeasurable hm_pi.aemeasurable).mp
      (hmap_pi ▸ hW_div_int)
  calc ∫ z, W z ∂μn
      ≤ ∫ z, W_div (fun i ↦ gmap (z i)) ∂μn := integral_mono_ae hW_int hW_comp_int hW_le
    _ = ∫ z_div, W_div z_div ∂(μn.map fun z i ↦ gmap (z i)) :=
        (integral_map hm_pi.aemeasurable hW_div_meas.aestronglyMeasurable).symm
    _ = ∫ z_div, W_div z_div ∂μn_div := by rw [hmap_pi]
    _ ≤ u₀ + (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136) := hint_div

/-- Generic normalized Step 5 expectation bound for the `Fin t_n` supremum
`sup'_{s < t_n} max 0 (R̂_{z_div, m_div}(g_s) - 2 R_{P_div, m_div}(g_s))` over `z ~ P^n`, using
`OffsetSquaredLoss.integral_le_of_offsetExcessRisk_tail_of_toNat` at `B = 1` once without a union
factor in `t_n`. -/
theorem integral_posPart_emp_sub_two_pop_le_of_covering {d n t_n : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t_n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {α_X β : ℝ} (hα : 0 ≤ α_X) (hβ : 0 < β)
    (hsupp : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hℱ_meas : ∀ g ∈ ℱ, Measurable g)
    (hℱ_bdd : ∀ g ∈ ℱ, ∀ x : XBox d α_X, |g x.1| ≤ β)
    (hℱ_dense : HasCountablePointwiseDense ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ))
    {u₀ M_cov : ℝ} (hu₀ : 0 < u₀) (hM_cov : 0 ≤ M_cov)
    (hcov_fin : ∀ w : Fin (2 * n) → XBox d α_X,
      empLpCoveringNumber 1 (u₀ / 80) ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) w ≠ ⊤)
    (hcov_le : ∀ w : Fin (2 * n) → XBox d α_X,
      ((empLpCoveringNumber 1 (u₀ / 80)
        ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) w).toNat : ℝ) ≤ M_cov)
    {Ω_div : Set (Fin n → XBox d α_X × ℝ)} (hΩ_meas : MeasurableSet Ω_div)
    {g_div : Fin t_n → (Fin n → XBox d α_X × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_joint : ∀ s : Fin t_n,
      Measurable (fun p : (Fin n → XBox d α_X × ℝ) × XBox d α_X ↦ g_div s p.1 p.2.1))
    (hg_mem : ∀ z_div ∈ Ω_div, ∀ s : Fin t_n, g_div s z_div ∈ ℱ)
    {W : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hW_int : Integrable W (Measure.pi fun _ : Fin n ↦ P))
    (hW_le : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P),
      W z ≤ let z_div : Fin n → XBox d α_X × ℝ :=
          fun i ↦ (toXBox hα (z i).1, truncBeta β (z i).2 / β)
        Ω_div.indicator (fun u_div ↦
          (Finset.univ : Finset (Fin t_n)).sup' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ fun s ↦
            max 0 (offsetEmpExcessRisk u_div (fun u ↦ truncRegFn P β u.1 / β)
                (fun u ↦ g_div s u_div u.1 / β) -
              2 * offsetPopExcessRisk (P.map fun z ↦ (toXBox hα z.1, truncBeta β z.2 / β))
                (fun u ↦ truncRegFn P β u.1 / β) (fun u ↦ g_div s u_div u.1 / β))) z_div) :
    ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, W z ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      u₀ + (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136) := by
  let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
    fun z ↦ (toXBox hα z.1, truncBeta β z.2 / β)
  have hm_map : Measurable gmap :=
    (measurable_toXBox hα).comp measurable_fst |>.prodMk
      (((measurable_truncBeta β).comp measurable_snd).div_const β)
  let P_div : Measure (XBox d α_X × ℝ) := P.map gmap
  have hPdiv_prob : IsProbabilityMeasure P_div :=
    (Measure.isProbabilityMeasure_map_iff hm_map.aemeasurable).mpr inferInstance
  let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
  let ℱ_div : Set (XBox d α_X → ℝ) := (fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ
  let μn := Measure.pi fun _ : Fin n ↦ P
  let μn_div := Measure.pi fun _ : Fin n ↦ P_div
  have hmap_pi : μn.map (fun z i ↦ gmap (z i)) = μn_div := map_pi_toXBox_truncBeta P hα
  have hY_div : ∀ᵐ w ∂P_div, |w.2| ≤ 1 := by
    refine (ae_map_iff hm_map.aemeasurable
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet).mpr
      (ae_of_all P fun z ↦ ?_)
    change |truncBeta β z.2 / β| ≤ 1
    rw [abs_div, abs_of_pos hβ]
    exact (div_le_one hβ).mpr (abs_truncBeta_le hβ.le z.2)
  have hm_div_meas : Measurable m_div :=
    ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
  have hm_div_bdd : ∀ u : XBox d α_X, |m_div u| ≤ 1 := fun u ↦ by
    dsimp [m_div]; rw [abs_div, abs_of_pos hβ]
    exact (div_le_one hβ).mpr (abs_truncRegFn_le P hβ.le u.1)
  have horth_div := truncRegFn_div_orth P hα hβ hsupp
  have hℱ_div_meas : ∀ g ∈ ℱ_div, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact ((hℱ_meas f hf).comp measurable_subtype_coe).div_const β
  have hℱ_div_bdd : ∀ g ∈ ℱ_div, ∀ u : XBox d α_X, |g u| ≤ 1 := by
    rintro _ ⟨f, hf, rfl⟩ u
    rw [abs_div, abs_of_pos hβ]; exact (div_le_one hβ).mpr (hℱ_bdd f hf u)
  let hne : (Finset.univ : Finset (Fin t_n)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  let term (s : Fin t_n) (z_div : Fin n → XBox d α_X × ℝ) : ℝ :=
    max 0 (offsetEmpExcessRisk z_div m_div (fun u ↦ g_div s z_div u.1 / β) -
      2 * offsetPopExcessRisk P_div m_div (fun u ↦ g_div s z_div u.1 / β))
  let W_div : (Fin n → XBox d α_X × ℝ) → ℝ :=
    Ω_div.indicator (fun z_div ↦ Finset.univ.sup' hne (fun s ↦ term s z_div))
  have hterm_meas (s : Fin t_n) : Measurable (term s) :=
    measurable_const.max ((measurable_offsetEmpExcessRisk_of_joint hm_div_meas (hg_joint s)).sub
      (measurable_const.mul (measurable_offsetPopExcessRisk_of_joint P_div hm_div_meas
        (hg_joint s))))
  have hW_div_meas : Measurable W_div :=
    (measurable_finset_sup'_real Finset.univ hne term fun s _ ↦ hterm_meas s).indicator hΩ_meas
  have hz_div_ae : ∀ᵐ z_div ∂μn_div, ∀ i : Fin n, |(z_div i).2| ≤ 1 := by
    rw [eventually_all]; intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ P_div) i).quasiMeasurePreserving.ae hY_div
  have hW_div_int : Integrable W_div μn_div := by
    refine Integrable.of_bound hW_div_meas.aestronglyMeasurable 24
      (hz_div_ae.mono fun z_div hz ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [W_div]
    by_cases hzΩ : z_div ∈ Ω_div
    · rw [Set.indicator_of_mem hzΩ]
      have hle (s : Fin t_n) : 0 ≤ term s z_div ∧ term s z_div ≤ 24 := by
        have hg_mem' := hg_mem z_div hzΩ s
        have hpop := abs_offsetPopExcessRisk_le_eight P_div hY_div hm_div_meas hm_div_bdd
          (hℱ_div_meas _ ⟨_, hg_mem', rfl⟩) (hℱ_div_bdd _ ⟨_, hg_mem', rfl⟩)
        have hemp := abs_offsetEmpExcessRisk_le_eight z_div hz hm_div_bdd
          (hℱ_div_bdd _ ⟨_, hg_mem', rfl⟩)
        have hsub : |offsetEmpExcessRisk z_div m_div (fun u ↦ g_div s z_div u.1 / β) -
            2 * offsetPopExcessRisk P_div m_div (fun u ↦ g_div s z_div u.1 / β)| ≤ 24 :=
          (abs_sub _ _).trans (by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            linarith)
        exact ⟨le_max_left _ _, max_le (by norm_num) ((le_abs_self _).trans hsub)⟩
      have hnn : 0 ≤ Finset.univ.sup' hne (fun s ↦ term s z_div) :=
        (hle ⟨0, ht⟩).1.trans (Finset.le_sup' (fun s ↦ term s z_div) (Finset.mem_univ ⟨0, ht⟩))
      rw [abs_of_nonneg hnn]
      exact Finset.sup'_le hne _ fun s _ ↦ (hle s).2
    · rw [Set.indicator_of_notMem hzΩ, abs_zero]; norm_num
  have hW_div_nn : 0 ≤ᵐ[μn_div] W_div := ae_of_all μn_div fun z_div ↦ by
    dsimp [W_div]
    exact Set.indicator_nonneg (fun u_div _ ↦ (le_max_left (0 : ℝ) _).trans
      (Finset.le_sup' (fun s ↦ term s u_div) (Finset.mem_univ ⟨0, ht⟩))) _
  have hW_div_tail : ∀ᵐ z_div ∂μn_div, ∀ u ≥ u₀, W_div z_div > u →
      ∃ g ∈ ℱ_div, |offsetPopExcessRisk P_div m_div g - offsetEmpExcessRisk z_div m_div g| >
        (u + offsetPopExcessRisk P_div m_div g) / 2 :=
    ae_of_all μn_div fun z_div u hu hgt ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le hu₀ hu
      dsimp [W_div] at hgt
      by_cases hzΩ : z_div ∈ Ω_div
      · rw [Set.indicator_of_mem hzΩ] at hgt
        obtain ⟨s, _, hs_gt⟩ := (Finset.lt_sup'_iff hne).mp hgt
        have hg_in : (fun x : XBox d α_X ↦ g_div s z_div x.1 / β) ∈ ℱ_div :=
          ⟨_, hg_mem z_div hzΩ s, rfl⟩
        have hdiff_gt : offsetEmpExcessRisk z_div m_div (fun x ↦ g_div s z_div x.1 / β) -
            2 * offsetPopExcessRisk P_div m_div (fun x ↦ g_div s z_div x.1 / β) > u := by
          dsimp [term] at hs_gt
          exact (lt_max_iff.mp hs_gt).resolve_left (not_lt.mpr hu_pos.le)
        have hpop_nn : 0 ≤ offsetPopExcessRisk P_div m_div (fun x ↦ g_div s z_div x.1 / β) :=
          offsetPopExcessRisk_nonneg P_div hY_div hm_div_meas hm_div_bdd horth_div
            (hℱ_div_meas _ hg_in) (hℱ_div_bdd _ hg_in)
        refine ⟨_, hg_in, (show (u + offsetPopExcessRisk P_div m_div
            (fun x ↦ g_div s z_div x.1 / β)) / 2 <
          offsetEmpExcessRisk z_div m_div (fun x ↦ g_div s z_div x.1 / β) -
            offsetPopExcessRisk P_div m_div (fun x ↦ g_div s z_div x.1 / β) by
          linarith).trans_le (by rw [abs_sub_comm]; exact le_abs_self _)⟩
      · rw [Set.indicator_of_notMem hzΩ] at hgt; linarith
  have hcov_fin' : ∀ w : Fin (2 * n) → XBox d α_X,
      empLpCoveringNumber 1 (u₀ / (80 * 1)) ℱ_div w ≠ ⊤ := by simpa using hcov_fin
  have hcov_le' : ∀ w : Fin (2 * n) → XBox d α_X,
      ((empLpCoveringNumber 1 (u₀ / (80 * 1)) ℱ_div w).toNat : ℝ) ≤ M_cov := by
    simpa using hcov_le
  have hint_div : ∫ z_div, W_div z_div ∂μn_div ≤
      u₀ + (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136) := by
    refine (integral_le_of_offsetExcessRisk_tail_of_toNat P_div (B := 1) zero_lt_one hY_div
      hm_div_meas hm_div_bdd horth_div hℱ_div_meas hℱ_div_bdd hℱ_dense hn hu₀ hM_cov hcov_fin'
      hcov_le' hW_div_int hW_div_nn hW_div_tail).trans_eq ?_
    simp only [one_pow, mul_one]
  have hm_pi : Measurable (fun (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin n) ↦
      gmap (z i)) :=
    measurable_pi_iff.mpr fun i ↦ hm_map.comp (measurable_pi_apply i)
  have hW_comp_int : Integrable (fun z ↦ W_div (fun i ↦ gmap (z i))) μn :=
    (integrable_map_measure hW_div_meas.aestronglyMeasurable hm_pi.aemeasurable).mp
      (hmap_pi ▸ hW_div_int)
  calc ∫ z, W z ∂μn
      ≤ ∫ z, W_div (fun i ↦ gmap (z i)) ∂μn := integral_mono_ae hW_int hW_comp_int hW_le
    _ = ∫ z_div, W_div z_div ∂(μn.map fun z i ↦ gmap (z i)) :=
        (integral_map hm_pi.aemeasurable hW_div_meas.aestronglyMeasurable).symm
    _ = ∫ z_div, W_div z_div ∂μn_div := by rw [hmap_pi]
    _ ≤ u₀ + (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136) := hint_div

end OffsetRiskExpectation

end Papers.arxiv_2210_01443

end
