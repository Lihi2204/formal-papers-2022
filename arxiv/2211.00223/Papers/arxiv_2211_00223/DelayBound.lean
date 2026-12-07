module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection with Leave-one-out Density Estimation", arXiv:2211.00223 (v2),
   https://arxiv.org/abs/2211.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00223.FalseAlarm
public import Papers.arxiv_2211_00223.LaiLowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Detection Delay Upper Bound for the Leave-One-Out CuSum Test — Lemma III.2

Formalization of Section III-B (`main.tex:527–669`) of Yuchen Liang and Venugopal V.
Veeravalli, *"Quickest Change Detection with Leave-one-out Density Estimation"*
(`arXiv:2211.00223v2`), proving every intermediate probabilistic step from first principles:
1. **Shift invariance** (`measure_looWindowSum_shift_eq`) and **block-geometric WADD upper bound**
   (`wadd_le_of_block_failure_prob`) via `condExp_indep_eq` and `indep_obsFiltration_future`.
2. **Two-term decomposition, Chebyshev bound, and Case 1 / Case 2 rate identities**
   (`measureReal_looWindowSum_lt_le_add`, `integral_log_ratio_windowLOO_eq_klLoss`,
   `mean_and_variance_loo_discrepancy_le`, `chebyshev_loo_discrepancy_le`,
   `delayCase1_identity`, `delayCase2_identity`, `delay_true_llr_threshold_le`).
3. **Unconditional Lemma III.2** (`lemma_delay`, `lemma_delay_looThreshold`) under
   Eq. (18) (`main.tex:338`), Eq. (1) (`main.tex:139`), Eq. (2) (`main.tex:151`), and
   Eq. (13) (`main.tex:305`).

## Main declarations

- `Papers.arxiv_2211_00223.delayBlockSize`, `window_candidate_mem_looWindowRange`
- `Papers.arxiv_2211_00223.measure_looWindowSum_shift_eq`, `wadd_le_of_block_failure_prob`
- `Papers.arxiv_2211_00223.looSampleDiscrepancy`, `measureReal_looWindowSum_lt_le_add`
- `Papers.arxiv_2211_00223.mean_and_variance_loo_discrepancy_le`, `chebyshev_loo_discrepancy_le`
- `Papers.arxiv_2211_00223.delayEpsCase1`, `delayDeltaCase1`, `delayCase1_identity`
- `Papers.arxiv_2211_00223.delayEpsCase2`, `delayDeltaCase2`, `delayCase2_identity`
- `Papers.arxiv_2211_00223.delay_true_llr_threshold_le`,
  `measureReal_looWindowSum_lt_le_two_mul_sq`
- `Papers.arxiv_2211_00223.lemma_delay`, `lemma_delay_looThreshold`

## Source correspondence

- Eq. (22) (`main.tex:538–546`):
  `delayBlockSize`, `delayBlockSize_le_div`, `delayBlockSize_le_window`,
  `lt_delayBlockSize_add_one`.
- Eqs. (23)–(24) (`main.tex:552–587`): `window_candidate_mem_looWindowRange`,
  `measure_looWindowSum_shift_eq`, `wadd_le_of_block_failure_prob`.
- Eqs. (25)–(27) (`main.tex:591–618`):
  `measureReal_looWindowSum_lt_le_add`, `looSampleDiscrepancy`,
  `mean_and_variance_loo_discrepancy_le`, `chebyshev_loo_discrepancy_le`.
- Eqs. (28)–(31) (`main.tex:621–668`):
  `delayEpsCase1`, `delayDeltaCase1`, `delayCase1_identity`, `delayEpsCase2`, `delayDeltaCase2`,
  `delayCase2_identity`, `delay_true_llr_threshold_le`, `measureReal_looWindowSum_lt_le_two_mul_sq`.
- Lemma III.2 (`main.tex:527–535`): `lemma_delay`, `lemma_delay_looThreshold`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_00223

variable {Ω α : Type*}

/-! ### Block Length and Candidate Change-Point Inclusion -/

section BlockLength

/-- The block size `n_b = ⌊b / (I * (1 - δ_b))⌋₊` from the proof of Lemma III.2
(Eq. (22), `main.tex:539–541` of `arXiv:2211.00223v2`). -/
def delayBlockSize (b I δ : ℝ) : ℕ :=
  ⌊b / (I * (1 - δ))⌋₊

/-- Unfolding lemma for `delayBlockSize`. -/
lemma delayBlockSize_def (b I δ : ℝ) :
    delayBlockSize b I δ = ⌊b / (I * (1 - δ))⌋₊ := by rfl

/-- For `0 ≤ b`, `0 < I`, and `δ < 1`, `(delayBlockSize b I δ : ℝ) ≤ b / (I * (1 - δ))`. -/
theorem delayBlockSize_le_div {b I δ : ℝ} (hb : 0 ≤ b) (hI : 0 < I) (hδ : δ < 1) :
    (delayBlockSize b I δ : ℝ) ≤ b / (I * (1 - δ)) := by
  rw [delayBlockSize_def]
  exact Nat.floor_le (div_nonneg hb (mul_pos hI (sub_pos.mpr hδ)).le)

/-- Strict upper bound from the floor definition of `delayBlockSize` (Eq. (22),
`main.tex:541` of `arXiv:2211.00223v2`): for `0 < I` and `δ < 1`,
`b < (1 - δ) * ((delayBlockSize b I δ + 1 : ℕ) : ℝ) * I`. -/
theorem lt_delayBlockSize_add_one {b I δ : ℝ} (hI : 0 < I) (hδ : δ < 1) :
    b < (1 - δ) * ((delayBlockSize b I δ + 1 : ℕ) : ℝ) * I := by
  rw [delayBlockSize_def]
  have hden : 0 < I * (1 - δ) := mul_pos hI (sub_pos.mpr hδ)
  have hlt : b / (I * (1 - δ)) < (⌊b / (I * (1 - δ))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul := (div_lt_iff₀ hden).mp hlt
  push_cast
  linarith

/-- **Window inclusion for `delayBlockSize`** (lines 544–546 of `arXiv:2211.00223v2`):
if `1 < f`, `0 < I`, `0 ≤ b`, `δ ≤ 1 - f⁻¹`, and `f * b / I ≤ m`, then
`delayBlockSize b I δ ≤ m`. -/
theorem delayBlockSize_le_window {b f I δ : ℝ} {m : ℕ}
    (hf : 1 < f) (hI : 0 < I) (hb : 0 ≤ b) (hδ_le : δ ≤ 1 - f⁻¹)
    (hfb : f * b / I ≤ (m : ℝ)) :
    delayBlockSize b I δ ≤ m := by
  have hf_pos : 0 < f := zero_lt_one.trans hf
  have hfinv_pos : 0 < f⁻¹ := inv_pos.mpr hf_pos
  have h1_sub_ge : f⁻¹ ≤ 1 - δ := by linarith
  have h1_sub_pos : 0 < 1 - δ := hfinv_pos.trans_le h1_sub_ge
  have hdiv_le : b / (I * (1 - δ)) ≤ f * b / I := by
    have hdenom : I * f⁻¹ ≤ I * (1 - δ) := mul_le_mul_of_nonneg_left h1_sub_ge hI.le
    have hstep : b / (I * (1 - δ)) ≤ b / (I * f⁻¹) :=
      div_le_div_of_nonneg_left hb (mul_pos hI hfinv_pos) hdenom
    have heq : b / (I * f⁻¹) = f * b / I := by field_simp [hI.ne', hf_pos.ne']
    exact hstep.trans_eq heq
  have hle_m : (delayBlockSize b I δ : ℝ) ≤ (m : ℝ) :=
    (delayBlockSize_le_div hb hI (sub_pos.mp h1_sub_pos)).trans (hdiv_le.trans hfb)
  exact Nat.cast_le.mp hle_m

/-- **Candidate change-point inclusion and stopping bound** (lines 564–570 of
`arXiv:2211.00223v2`): for `1 ≤ ν`, `1 ≤ k`, `2 ≤ n_b`, and `n_b ≤ m`, the block start
`t = ν + (k - 1) * n_b` belongs to `looWindowRange m (ν + k * n_b - 1)`; consequently, if
`b ≤ looWindowSum p₀ pHat X (ν + k * n_b - 1) (ν + (k - 1) * n_b) ω`, then
`looCusumStoppingTime p₀ pHat X m b ω ≤ ν + k * n_b - 1` and
`postChangeDelay ν (looCusumStoppingTime p₀ pHat X m b) ω ≤ k * n_b`. -/
theorem window_candidate_mem_looWindowRange {p₀ : α → ℝ} {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ}
    {X : ℕ → Ω → α} {ν k n_b m : ℕ} {b : ℝ} {ω : Ω}
    (hν : 1 ≤ ν) (hk : 1 ≤ k) (hnb : 2 ≤ n_b) (hnb_le : n_b ≤ m)
    (hsum : b ≤ looWindowSum p₀ pHat X (ν + k * n_b - 1) (ν + (k - 1) * n_b) ω) :
    ν + (k - 1) * n_b ∈ looWindowRange m (ν + k * n_b - 1) ∧
      looCusumStoppingTime p₀ pHat X m b ω ≤ ((ν + k * n_b - 1 : ℕ) : WithTop ℕ) ∧
      postChangeDelay ν (looCusumStoppingTime p₀ pHat X m b) ω ≤ ((k * n_b : ℕ) : ℝ) := by
  have hknb : k * n_b = (k - 1) * n_b + n_b := by
    calc k * n_b = (k - 1 + 1) * n_b := by rw [Nat.sub_add_cancel hk]
      _ = (k - 1) * n_b + n_b := by ring
  have hmem : ν + (k - 1) * n_b ∈ looWindowRange m (ν + k * n_b - 1) := by
    rw [mem_looWindowRange_iff]
    omega
  have hstop : looCusumStoppingTime p₀ pHat X m b ω ≤ ((ν + k * n_b - 1 : ℕ) : WithTop ℕ) :=
    looCusumStoppingTime_le_iff.mpr ⟨ν + k * n_b - 1, le_rfl, ν + (k - 1) * n_b, hmem, hsum⟩
  refine ⟨hmem, hstop, ?_⟩
  rw [postChangeDelay_eq_nat_sub]
  have hne_top : looCusumStoppingTime p₀ pHat X m b ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hstop
  rcases WithTop.ne_top_iff_exists.mp hne_top with ⟨t, ht⟩
  have huntop : (looCusumStoppingTime p₀ pHat X m b ω).untopA ≤ ν + k * n_b - 1 := by
    rw [← ht] at hstop ⊢
    exact WithTop.coe_le_coe.mp hstop
  exact Nat.cast_le.mpr (by omega)

end BlockLength

/-! ### Shift Invariance and Block-Geometric WADD Upper Bound -/

section BlockGeometricWADD

private lemma map_shift_block_eq_pi {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (t n_b : ℕ) :
    P.map (fun ω (r : Fin n_b) ↦ X (t + r.1) ω) =
      Measure.pi fun r : Fin n_b ↦ P.map (X (t + r.1)) := by
  let g : (ℕ → α) → (Fin n_b → α) := fun f r ↦ f (t + r.1)
  have hg : Measurable g := Measurable.of_eval fun r ↦ measurable_pi_apply (t + r.1)
  have hcomp : (fun ω (r : Fin n_b) ↦ X (t + r.1) ω) = g ∘ (fun ω i ↦ X i ω) := rfl
  have hmap_inf : P.map (fun ω i ↦ X i ω) = Measure.infinitePi fun i ↦ P.map (X i) :=
    hind.map_fun_eq_infinitePi_map hX
  have _ : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    ⟨by simp [Measure.map_apply (hX i) MeasurableSet.univ]⟩
  rw [hcomp, ← Measure.map_map hg (Measurable.of_eval hX), hmap_inf]
  have hinj : Function.Injective (fun r : Fin n_b ↦ t + r.1) := by
    intro r₁ r₂ h
    exact Fin.ext (Nat.add_left_cancel h)
  let S : Finset ℕ := Finset.univ.image (fun r : Fin n_b ↦ t + r.1)
  let e : Fin n_b ≃ S := Equiv.ofBijective
    (fun r ↦ ⟨t + r.1, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
    ⟨fun r₁ r₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      exact ⟨r, rfl⟩⟩
  have hfactor : g = (fun (u : S → α) (r : Fin n_b) ↦ u (e r)) ∘ S.restrict := by
    ext f r; rfl
  have he_meas : Measurable (fun (u : S → α) (r : Fin n_b) ↦ u (e r)) :=
    Measurable.of_eval fun r ↦ measurable_pi_apply (e r)
  rw [hfactor, ← Measure.map_map he_meas (Finset.measurable_restrict S),
    Measure.infinitePi_map_restrict]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply he_meas (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun (u : S → α) (r : Fin n_b) ↦ u (e r)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : S ↦ s (e.symm i)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      simpa using h (e.symm i)
    · intro h r
      simpa using h (e r)
  rw [hpre, Measure.pi_pi]
  refine (Fintype.prod_equiv e (fun r ↦ (P.map (X (t + r.1))) (s r))
    (fun i ↦ (P.map (X i.1)) (s (e.symm i))) fun r ↦ ?_).symm
  rw [Equiv.symm_apply_apply]
  rfl

/-- **Shift invariance of window LOO sums** (lines 595–596 of `arXiv:2211.00223v2`):
for any `IsWindowLOOEstimator X pHat` on independent post-change observations with common density
`p₁` w.r.t. `μ`, for all `1 ≤ ν ≤ t` and `1 ≤ n_b`,
`(P ν) {ω | looWindowSum p₀ pHat X (t + n_b - 1) t ω < b} =
  (P 1) {ω | looWindowSum p₀ pHat X n_b 1 ω < b}`. -/
theorem measure_looWindowSum_shift_eq {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {μ : Measure α}
    {p₀ p₁ : α → ℝ} (hp₀_meas : Measurable p₀)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    {ν t n_b : ℕ} (hν : 1 ≤ ν) (hνt : ν ≤ t) (hnb : 1 ≤ n_b) (b : ℝ) :
    (P ν) {ω | looWindowSum p₀ pHat X (t + n_b - 1) t ω < b} =
      (P 1) {ω | looWindowSum p₀ pHat X n_b 1 ω < b} := by
  rw [isWindowLOOEstimator_def] at hwin
  rcases hwin with ⟨Φ, hΦ_meas, _, hΦ_eq⟩
  let L : ℕ := n_b - 1
  have hL_add : L + 1 = n_b := Nat.sub_add_cancel hnb
  let G : (Fin (L + 1) → α) → ℝ := fun u ↦
    ∑ r : Fin (L + 1), Real.log (Φ L r u (u r) / p₀ (u r))
  have hG_meas : Measurable G := by
    refine Finset.measurable_sum _ fun r _ ↦ Real.measurable_log.comp ?_
    exact ((hΦ_meas L r).comp (measurable_id.prodMk (measurable_pi_apply r))).div
      (hp₀_meas.comp (measurable_pi_apply r))
  have hsum_eq (k : ℕ) (ω : Ω) :
      looWindowSum p₀ pHat X (k + L) k ω = G (fun r : Fin (L + 1) ↦ X (k + r.1) ω) := by
    rw [looWindowSum_def]
    dsimp only [G]
    refine (Finset.sum_bij (fun (r : Fin (L + 1)) _ ↦ k + r.1)
      (fun r _ ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (Nat.add_left_cancel h))
      (fun i hi ↦ ⟨⟨i - k, by have := Finset.mem_Icc.mp hi; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_Icc.mp hi; dsimp only; omega⟩)
      fun r _ ↦ ?_).symm
    rw [looLLR_def, hΦ_eq k L r ω (X (k + r.1) ω)]
  have htn : t + n_b - 1 = t + L := by omega
  have h1n : n_b = 1 + L := by omega
  have hset_t :
      {ω | looWindowSum p₀ pHat X (t + n_b - 1) t ω < b} =
        (fun ω (r : Fin (L + 1)) ↦ X (t + r.1) ω) ⁻¹' (G ⁻¹' Set.Iio b) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, htn, hsum_eq t ω]
  have hset_1 :
      {ω | looWindowSum p₀ pHat X n_b 1 ω < b} =
        (fun ω (r : Fin (L + 1)) ↦ X (1 + r.1) ω) ⁻¹' (G ⁻¹' Set.Iio b) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, h1n, hsum_eq 1 ω]
  have hB : MeasurableSet (G ⁻¹' Set.Iio b) := hG_meas measurableSet_Iio
  have hYt : Measurable (fun ω (r : Fin (L + 1)) ↦ X (t + r.1) ω) :=
    Measurable.of_eval fun r ↦ hX (t + r.1)
  have hY1 : Measurable (fun ω (r : Fin (L + 1)) ↦ X (1 + r.1) ω) :=
    Measurable.of_eval fun r ↦ hX (1 + r.1)
  rw [hset_t, hset_1, ← Measure.map_apply hYt hB, ← Measure.map_apply hY1 hB,
    map_shift_block_eq_pi hX (hind_P ν hν) t (L + 1),
    map_shift_block_eq_pi hX (hind_P 1 le_rfl) 1 (L + 1)]
  congr 2
  ext r : 1
  rw [hpost_law ν hν (t + r.1) (by omega), hpost_law 1 le_rfl (1 + r.1) (by omega)]

private lemma measurable_looWindowSum_future [MeasurableSpace α]
    {p₀ : α → ℝ} (hp₀_meas : Measurable p₀)
    {X : ℕ → Ω → α} {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    {ν k n : ℕ} (hνk : ν ≤ k) (hkn : k ≤ n) :
    Measurable[⨆ i ∈ {i : ℕ | ν ≤ i}, MeasurableSpace.comap (X i) inferInstance]
      (looWindowSum p₀ pHat X n k) := by
  have hwin_meas := measurable_looWindowSum_window hp₀_meas hwin hkn
  refine hwin_meas.mono ?_ le_rfl
  refine iSup₂_le fun i hi ↦ ?_
  have hiν : ν ≤ i := hνk.trans (Finset.mem_Icc.mp hi).1
  exact le_iSup₂ (f := fun i (_ : i ∈ {i : ℕ | ν ≤ i}) ↦
    MeasurableSpace.comap (X i) inferInstance) i hiν

/-- **Block-geometric WADD upper bound from first principles** (lines 556–587 of
`arXiv:2211.00223v2`): if `2 ≤ n_b ≤ m` and the canonical post-change single-block failure
probability satisfies `(P 1).real {ω | looWindowSum p₀ pHat X n_b 1 ω < b} ≤ q < 1`, then
`waddENNReal P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X m b) ≤
  ENNReal.ofReal ((n_b : ℝ) / (1 - q))` and
`wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X m b) ≤ (n_b : ℝ) / (1 - q)`. -/
theorem wadd_le_of_block_failure_prob {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {μ : Measure α}
    {p₀ p₁ : α → ℝ} (hp₀_meas : Measurable p₀)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    {n_b m : ℕ} (hnb : 2 ≤ n_b) (hnb_le : n_b ≤ m) {b q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hfail : (P 1).real {ω | looWindowSum p₀ pHat X n_b 1 ω < b} ≤ q) :
    waddENNReal P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X m b) ≤
        ENNReal.ofReal ((n_b : ℝ) / (1 - q)) ∧
      wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X m b) ≤
        (n_b : ℝ) / (1 - q) := by
  let τ := looCusumStoppingTime p₀ pHat X m b
  have hτ_stop : IsStoppingTime (obsFiltration X hX) τ :=
    isStoppingTime_looCusumStoppingTime hp₀_meas hX hwin m b
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime hτ_stop
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hC_nn : 0 ≤ (n_b : ℝ) / (1 - q) := div_nonneg (Nat.cast_nonneg _) h1mq_pos.le
  have hfail_enn :
      (P 1) {ω | looWindowSum p₀ pHat X n_b 1 ω < b} ≤ ENNReal.ofReal q := by
    have h1 := ENNReal.ofReal_le_ofReal hfail
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (P 1) _)] at h1
  have hper_nu (ν : ℕ) (hν : 1 ≤ ν) :
      (∀ᵐ ω ∂(P ν), τ ω ≠ ⊤) ∧
      Integrable (postChangeDelay ν τ) (P ν) ∧
      condPostChangeDelay P (obsFiltration X hX) ν τ ≤ᵐ[P ν]
        fun _ ↦ (n_b : ℝ) / (1 - q) := by
    let m_fut : MeasurableSpace Ω :=
      ⨆ i ∈ {i : ℕ | ν ≤ i}, MeasurableSpace.comap (X i) inferInstance
    have hm_fut_le : m_fut ≤ m0 :=
      iSup₂_le fun i _ ↦ (hX i).comap_le
    let F : ℕ → Set Ω := fun j ↦
      {ω | looWindowSum p₀ pHat X (ν + (j + 1) * n_b - 1) (ν + j * n_b) ω < b}
    have hF_win_meas (j : ℕ) :
        MeasurableSet[⨆ i ∈ Finset.Icc (ν + j * n_b) (ν + (j + 1) * n_b - 1),
          MeasurableSpace.comap (X i) inferInstance] (F j) := by
      have hle : ν + j * n_b ≤ ν + (j + 1) * n_b - 1 := by
        have : (j + 1) * n_b = j * n_b + n_b := by ring
        omega
      exact measurable_looWindowSum_window hp₀_meas hwin hle measurableSet_Iio
    have hF_fut_meas (j : ℕ) : MeasurableSet[m_fut] (F j) := by
      have hle : ν + j * n_b ≤ ν + (j + 1) * n_b - 1 := by
        have : (j + 1) * n_b = j * n_b + n_b := by ring
        omega
      exact measurable_looWindowSum_future hp₀_meas hwin (Nat.le_add_right ν _) hle
        measurableSet_Iio
    have hF_meas (j : ℕ) : MeasurableSet[m0] (F j) := hm_fut_le _ (hF_fut_meas j)
    have hF_prob (j : ℕ) : (P ν) (F j) ≤ ENNReal.ofReal q := by
      have heq_end : ν + (j + 1) * n_b - 1 = (ν + j * n_b) + n_b - 1 := by ring_nf
      have hshift :
          (P ν) (F j) = (P 1) {ω | looWindowSum p₀ pHat X n_b 1 ω < b} := by
        dsimp only [F]
        rw [heq_end]
        exact measure_looWindowSum_shift_eq hp₀_meas hX hind_P hpost_law hwin hν
          (Nat.le_add_right ν _) (by omega) b
      rw [hshift]
      exact hfail_enn
    let E : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.range k, F j
    have hE_fut_meas (k : ℕ) : MeasurableSet[m_fut] (E k) :=
      MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ hF_fut_meas j
    have hE_meas (k : ℕ) : MeasurableSet[m0] (E k) := hm_fut_le _ (hE_fut_meas k)
    have hE_prob (k : ℕ) : (P ν) (E k) ≤ (ENNReal.ofReal q) ^ k := by
      induction k with
      | zero =>
        simp [E]
      | succ k ih =>
        have hE_succ : E (k + 1) = E k ∩ F k := by
          ext ω
          simp only [E, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
          constructor
          · intro h
            exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩
          · intro ⟨h1, h2⟩ j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact h1 j hlt
            · exact h2
        have hE_prev_meas :
            MeasurableSet[⨆ i ∈ {i : ℕ | i < ν + k * n_b},
              MeasurableSpace.comap (X i) inferInstance] (E k) := by
          refine MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ?_
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hle_j :
              (⨆ i ∈ Finset.Icc (ν + j * n_b) (ν + (j + 1) * n_b - 1),
                MeasurableSpace.comap (X i) inferInstance) ≤
              (⨆ i ∈ {i : ℕ | i < ν + k * n_b},
                MeasurableSpace.comap (X i) inferInstance) := by
            refine iSup₂_le fun i hi ↦ ?_
            have hi_lt : i < ν + k * n_b := by
              have h1 := (Finset.mem_Icc.mp hi).2
              have h2 : (j + 1) * n_b ≤ k * n_b := Nat.mul_le_mul_right n_b hj_lt
              have h3 : 1 ≤ (j + 1) * n_b := by nlinarith
              omega
            exact le_iSup₂ (f := fun i (_ : i ∈ {i : ℕ | i < ν + k * n_b}) ↦
              MeasurableSpace.comap (X i) inferInstance) i hi_lt
          exact hle_j _ (hF_win_meas j)
        have hind_k :
            Indep (⨆ i ∈ {i : ℕ | i < ν + k * n_b},
                MeasurableSpace.comap (X i) inferInstance)
              (⨆ i ∈ Finset.Icc (ν + k * n_b) (ν + (k + 1) * n_b - 1),
                MeasurableSpace.comap (X i) inferInstance) (P ν) := by
          have hdisj : Disjoint {i : ℕ | i < ν + k * n_b}
              (↑(Finset.Icc (ν + k * n_b) (ν + (k + 1) * n_b - 1)) : Set ℕ) := by
            rw [Set.disjoint_left]
            intro i hi1 hi2
            rw [Set.mem_ofPred_eq] at hi1
            rw [Finset.mem_coe, Finset.mem_Icc] at hi2
            omega
          have hind' : iIndep (fun i ↦ MeasurableSpace.comap (X i) inferInstance) (P ν) :=
            hind_P ν hν
          simpa only [Finset.mem_coe] using
            indep_iSup_of_disjoint (fun i ↦ (hX i).comap_le) hind' hdisj
        have hinter : (P ν) (E k ∩ F k) = (P ν) (E k) * (P ν) (F k) :=
          (Indep_iff _ _ _).mp hind_k (E k) (F k) hE_prev_meas (hF_win_meas k)
        rw [hE_succ, hinter, pow_succ]
        exact mul_le_mul' ih (hF_prob k)
    let Y_enn : Ω → ℝ≥0∞ := fun ω ↦
      (n_b : ℝ≥0∞) * ∑' k : ℕ, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
    have htsum_fut :
        Measurable[m_fut] (fun ω ↦ ∑' k : ℕ, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) :=
      Measurable.tsum fun k ↦ measurable_const.indicator (hE_fut_meas k)
    have htsum_meas :
        Measurable[m0] (fun ω ↦ ∑' k : ℕ, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) :=
      htsum_fut.mono hm_fut_le le_rfl
    have hY_enn_fut : Measurable[m_fut] Y_enn := htsum_fut.const_mul _
    have hY_enn_meas : Measurable[m0] Y_enn := hY_enn_fut.mono hm_fut_le le_rfl
    have hY_enn_lint :
        ∫⁻ ω, Y_enn ω ∂(P ν) ≤ ENNReal.ofReal ((n_b : ℝ) / (1 - q)) := by
      have htsum_q :
          ∑' k : ℕ, (ENNReal.ofReal q) ^ k = ENNReal.ofReal ((1 - q)⁻¹) := by
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq_nn,
          ← ENNReal.ofReal_inv_of_pos h1mq_pos]
      calc ∫⁻ ω, Y_enn ω ∂(P ν)
          = (n_b : ℝ≥0∞) * ∫⁻ ω, (∑' k : ℕ, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂(P ν) :=
            lintegral_const_mul _ htsum_meas
        _ = (n_b : ℝ≥0∞) * ∑' k : ℕ, ∫⁻ ω, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(P ν) := by
            rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hE_meas k)).aemeasurable]
        _ = (n_b : ℝ≥0∞) * ∑' k : ℕ, (P ν) (E k) := by
            congr 1; exact tsum_congr fun k ↦ lintegral_indicator_one (hE_meas k)
        _ ≤ (n_b : ℝ≥0∞) * ∑' k : ℕ, (ENNReal.ofReal q) ^ k :=
            mul_le_mul_right (tsum_le_tsum hE_prob) _
        _ = (n_b : ℝ≥0∞) * ENNReal.ofReal ((1 - q)⁻¹) := by rw [htsum_q]
        _ = ENNReal.ofReal ((n_b : ℝ) / (1 - q)) := by
            rw [← ENNReal.ofReal_natCast n_b, ← ENNReal.ofReal_mul (Nat.cast_nonneg n_b),
              div_eq_mul_inv]
    have hY_enn_lt_top : ∫⁻ ω, Y_enn ω ∂(P ν) < ⊤ :=
      lt_of_le_of_lt hY_enn_lint ENNReal.ofReal_lt_top
    have hY_enn_ae_fin : ∀ᵐ ω ∂(P ν), Y_enn ω ≠ ⊤ :=
      ae_lt_top hY_enn_meas hY_enn_lt_top.ne |>.mono fun _ h ↦ h.ne
    have hall_F_zero : (P ν) (⋂ k : ℕ, E k) = 0 := by
      have hlim : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal q) ^ k) atTop (𝓝 0) := by
        refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hq_lt
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' hlim fun k ↦ ?_
      exact (measure_mono (Set.iInter_subset E k)).trans (hE_prob k)
    have hnot_all_ae : ∀ᵐ ω ∂(P ν), ∃ k : ℕ, ω ∉ F k := by
      have hae : ∀ᵐ ω ∂(P ν), ω ∉ ⋂ k : ℕ, E k := by
        rw [ae_iff]
        convert hall_F_zero using 2
        ext ω
        simp
      refine hae.mono fun ω hω ↦ ?_
      by_contra hall
      push Not at hall
      refine hω (Set.mem_iInter.mpr fun k ↦ Set.mem_iInter₂.mpr fun j _ ↦ hall j)
    let Y : Ω → ℝ := fun ω ↦ (Y_enn ω).toReal
    have hY_fut : StronglyMeasurable[m_fut] Y :=
      (ENNReal.measurable_toReal.comp hY_enn_fut).stronglyMeasurable
    have hY_meas : Measurable[m0] Y := ENNReal.measurable_toReal.comp hY_enn_meas
    have hY_int : Integrable Y (P ν) := by
      refine ⟨hY_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hY_enn_lt_top
      exact ENNReal.ofReal_toReal_le
    have hY_integral_le : ∫ ω, Y ω ∂(P ν) ≤ (n_b : ℝ) / (1 - q) := by
      have h1 : ENNReal.ofReal (∫ ω, Y ω ∂(P ν)) ≤ ∫⁻ ω, Y_enn ω ∂(P ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal hY_int
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
        exact lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans hY_enn_lint)
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal hC_nn] at h2
    have hdom_fin : ∀ᵐ ω ∂(P ν), τ ω ≠ ⊤ ∧ postChangeDelay ν τ ω ≤ Y ω := by
      classical
      filter_upwards [hnot_all_ae, hY_enn_ae_fin] with ω hex hY_fin
      let k₀ : ℕ := Nat.find hex
      have hk₀_not : ω ∉ F k₀ := Nat.find_spec hex
      have hk₀_sum : b ≤ looWindowSum p₀ pHat X (ν + (k₀ + 1) * n_b - 1) (ν + k₀ * n_b) ω :=
        not_lt.mp hk₀_not
      have hcand := window_candidate_mem_looWindowRange (p₀ := p₀) (pHat := pHat) (X := X)
        (k := k₀ + 1) hν (Nat.succ_pos k₀) hnb hnb_le
        (by simpa only [Nat.add_sub_cancel] using hk₀_sum)
      have hτ_fin : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hcand.2.1
      have hdelay_le : postChangeDelay ν τ ω ≤ (((k₀ + 1) * n_b : ℕ) : ℝ) := hcand.2.2
      have hmem_E : ∀ j ∈ Finset.range (k₀ + 1), ω ∈ E j := by
        intro j hj
        have hj_le : j ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine Set.mem_iInter₂.mpr fun r hr ↦ ?_
        have hr_lt : r < k₀ := lt_of_lt_of_le (Finset.mem_range.mp hr) hj_le
        exact by_contra fun hnot ↦ (Nat.find_min hex hr_lt) hnot
      have hsum_ge :
          ((k₀ + 1 : ℕ) : ℝ≥0∞) ≤ ∑' j : ℕ, (E j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
        calc ((k₀ + 1 : ℕ) : ℝ≥0∞)
            = ∑ j ∈ Finset.range (k₀ + 1), (E j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
              rw [Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem (hmem_E j hj) _,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          _ ≤ ∑' j : ℕ, (E j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
              CompleteLattice.summable.sum_le_tsum (Finset.range (k₀ + 1)) (fun _ _ ↦ bot_le)
      have hY_enn_ge : (((k₀ + 1) * n_b : ℕ) : ℝ≥0∞) ≤ Y_enn ω := by
        dsimp only [Y_enn]
        rw [Nat.cast_mul, mul_comm]
        exact mul_le_mul_right hsum_ge _
      have hY_ge : (((k₀ + 1) * n_b : ℕ) : ℝ) ≤ Y ω := by
        have h := ENNReal.toReal_mono hY_fin hY_enn_ge
        rwa [ENNReal.toReal_natCast] at h
      exact ⟨hτ_fin, hdelay_le.trans hY_ge⟩
    have hdelay_meas : Measurable[m0] (postChangeDelay ν τ) := by
      have hfun : postChangeDelay ν τ = fun ω ↦ (((τ ω).untopA + 1 - ν : ℕ) : ℝ) := by
        ext ω; exact postChangeDelay_eq_nat_sub ν τ ω
      rw [hfun]
      exact (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA + 1 - ν : ℕ) : ℝ))).comp
        hτ_meas
    have hdelay_int : Integrable (postChangeDelay ν τ) (P ν) := by
      refine Integrable.mono' hY_int hdelay_meas.aestronglyMeasurable ?_
      filter_upwards [hdom_fin] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (postChangeDelay_nonneg ν τ ω)]
      exact hω.2
    have hcond_le :
        condPostChangeDelay P (obsFiltration X hX) ν τ ≤ᵐ[P ν] fun _ ↦ (n_b : ℝ) / (1 - q) := by
      rw [condPostChangeDelay_def]
      have hmono :
          (P ν)[postChangeDelay ν τ | obsFiltration X hX (ν - 1)] ≤ᵐ[P ν]
            (P ν)[Y | obsFiltration X hX (ν - 1)] :=
        condExp_mono hdelay_int hY_int (hdom_fin.mono fun _ h ↦ h.2)
      have hind_fut : Indep m_fut (obsFiltration X hX (ν - 1)) (P ν) :=
        indep_obsFiltration_future hX (hind_P ν hν) ν
      have hcond_eq :
          (P ν)[Y | obsFiltration X hX (ν - 1)] =ᵐ[P ν] fun _ ↦ ∫ ω, Y ω ∂(P ν) :=
        condExp_indep_eq hm_fut_le ((obsFiltration X hX).le (ν - 1)) hY_fut hind_fut
      filter_upwards [hmono, hcond_eq] with ω h1 h2
      exact (h1.trans_eq h2).trans hY_integral_le
    exact ⟨hdom_fin.mono fun _ h ↦ h.1, hdelay_int, hcond_le⟩
  exact wadd_le_of_forall_ae_le hC_nn (fun ν hν ↦ (hper_nu ν hν).1)
    (fun ν hν ↦ (hper_nu ν hν).2.1) (fun ν hν ↦ (hper_nu ν hν).2.2)

end BlockGeometricWADD

/-! ### Two-Term Decomposition, Chebyshev Bound, and Case 1 / Case 2 Rate Schedules -/

section DiscrepancyAndRates

/-- Algebraic cancellation identity for the log-likelihood ratio discrepancy (line 600 of
`arXiv:2211.00223v2`): whenever `p₀(X_i(ω)) ≠ 0`, `p₁(X_i(ω)) ≠ 0`, and
`p̂^{n,k}_{-i}(ω, X_i(ω)) ≠ 0` on `[k, n]`,
`∑_{i=k}^n (Z_i - Ẑ^{n,k}_i) = ∑_{i=k}^n log(p₁(X_i) / p̂^{n,k}_{-i}(X_i))`. -/
theorem trueWindowSum_sub_looWindowSum {p₀ p₁ : α → ℝ} {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ}
    {X : ℕ → Ω → α} {n k : ℕ} {ω : Ω}
    (hp₀ : ∀ i ∈ Finset.Icc k n, p₀ (X i ω) ≠ 0)
    (hp₁ : ∀ i ∈ Finset.Icc k n, p₁ (X i ω) ≠ 0)
    (hpHat : ∀ i ∈ Finset.Icc k n, pHat n k i ω (X i ω) ≠ 0) :
    trueWindowSum p₀ p₁ X n k ω - looWindowSum p₀ pHat X n k ω =
      ∑ i ∈ Finset.Icc k n, Real.log (p₁ (X i ω) / pHat n k i ω (X i ω)) := by
  rw [trueWindowSum_def, looWindowSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [trueLLR_def, looLLR_def,
    ← Real.log_div (div_ne_zero (hp₁ i hi) (hp₀ i hi)) (div_ne_zero (hpHat i hi) (hp₀ i hi)),
    div_div_div_cancel_right₀ (hp₀ i hi)]

/-- **Two-term probability decomposition (Eq. (25), `main.tex:591–596` of
`arXiv:2211.00223v2`)**: for any `t`, block length `n_b ≥ 1`, threshold `b`, and slack `ε`,
`ℙ_ν(∑_{i=t}^{t+n_b-1} Ẑ^{t+n_b-1,t}_i < b) ≤
  ℙ_ν(∑_{i=t}^{t+n_b-1} Z_i ≤ b + ε) +
  ℙ_ν((1 / n_b) ∑_{i=t}^{t+n_b-1} (Z_i - Ẑ^{t+n_b-1,t}_i) ≥ ε / n_b)`. -/
theorem measureReal_looWindowSum_lt_le_add [MeasurableSpace Ω] {P_ν : Measure Ω}
    [IsFiniteMeasure P_ν] (p₀ p₁ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ)
    (X : ℕ → Ω → α) (t : ℕ) {n_b : ℕ} (hnb : 1 ≤ n_b) (b ε : ℝ) :
    P_ν.real {ω | looWindowSum p₀ pHat X (t + n_b - 1) t ω < b} ≤
      P_ν.real {ω | trueWindowSum p₀ p₁ X (t + n_b - 1) t ω ≤ b + ε} +
        P_ν.real {ω | ε / (n_b : ℝ) ≤
          (trueWindowSum p₀ p₁ X (t + n_b - 1) t ω -
            looWindowSum p₀ pHat X (t + n_b - 1) t ω) / (n_b : ℝ)} := by
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := Nat.cast_pos.mpr hnb
  have hsub :
      {ω | looWindowSum p₀ pHat X (t + n_b - 1) t ω < b} ⊆
        {ω | trueWindowSum p₀ p₁ X (t + n_b - 1) t ω ≤ b + ε} ∪
          {ω | ε / (n_b : ℝ) ≤
            (trueWindowSum p₀ p₁ X (t + n_b - 1) t ω -
              looWindowSum p₀ pHat X (t + n_b - 1) t ω) / (n_b : ℝ)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    rcases le_or_gt (trueWindowSum p₀ p₁ X (t + n_b - 1) t ω -
        looWindowSum p₀ pHat X (t + n_b - 1) t ω) ε with hle | hgt
    · left; linarith
    · right; exact div_le_div_of_nonneg_right hgt.le hnb_pos.le
  exact (measureReal_mono hsub (measure_ne_top P_ν _)).trans (measureReal_union_le _ _)

/-- The sample-average leave-one-out log-density ratio discrepancy
`D_{t, n_b}(ω) = (1 / n_b) ∑_{i=t}^{t+n_b-1} log(p₁(X_i(ω)) / p̂^{t+n_b-1, t}_{-i}(ω, X_i(ω)))`
over a block of length `n_b` starting at `t` (`main.tex:600–604` of `arXiv:2211.00223v2`). -/
def looSampleDiscrepancy (p₁ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ)
    (X : ℕ → Ω → α) (t n_b : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc t (t + n_b - 1),
    Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω))) / (n_b : ℝ)

/-- Unfolding lemma for `looSampleDiscrepancy`. -/
lemma looSampleDiscrepancy_def (p₁ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ)
    (X : ℕ → Ω → α) (t n_b : ℕ) (ω : Ω) :
    looSampleDiscrepancy p₁ pHat X t n_b ω =
      (∑ i ∈ Finset.Icc t (t + n_b - 1),
        Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω))) / (n_b : ℝ) := by rfl

/-- When `p₀`, `p₁`, and `pHat` are nonzero on `[t, t + n_b - 1]`, the normalized difference
`(trueWindowSum - looWindowSum) / n_b` equals `looSampleDiscrepancy p₁ pHat X t n_b`. -/
theorem trueWindowSum_sub_looWindowSum_div_eq_looSampleDiscrepancy
    {p₀ p₁ : α → ℝ} {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} {X : ℕ → Ω → α} {t n_b : ℕ} {ω : Ω}
    (hp₀ : ∀ i ∈ Finset.Icc t (t + n_b - 1), p₀ (X i ω) ≠ 0)
    (hp₁ : ∀ i ∈ Finset.Icc t (t + n_b - 1), p₁ (X i ω) ≠ 0)
    (hpHat : ∀ i ∈ Finset.Icc t (t + n_b - 1), pHat (t + n_b - 1) t i ω (X i ω) ≠ 0) :
    (trueWindowSum p₀ p₁ X (t + n_b - 1) t ω -
        looWindowSum p₀ pHat X (t + n_b - 1) t ω) / (n_b : ℝ) =
      looSampleDiscrepancy p₁ pHat X t n_b ω := by
  rw [looSampleDiscrepancy_def, trueWindowSum_sub_looWindowSum hp₀ hp₁ hpHat]

/-- For a window LOO estimator `pHat` on an independent post-change sample with density `p₁`,
`∫ ω, log(p₁(X_i) / pHat n k i ω (X_i)) ∂P_ν = klLoss P_ν μ p₁ (pHat n k i)` for `k ≤ i ≤ n`. -/
theorem integral_log_ratio_windowLOO_eq_klLoss {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P_ν : Measure Ω} [IsProbabilityMeasure P_ν] {μ : Measure α}
    {p₁ : α → ℝ} (hp₁_meas : Measurable p₁) (hp₁_nn : ∀ x, 0 ≤ p₁ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P_ν)
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    {k n i : ℕ} (hi : i ∈ Finset.Icc k n)
    (hXi_law : P_ν.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    (hint : Integrable (fun ω ↦ Real.log (p₁ (X i ω) / pHat n k i ω (X i ω))) P_ν) :
    ∫ ω, Real.log (p₁ (X i ω) / pHat n k i ω (X i ω)) ∂P_ν =
      klLoss P_ν μ p₁ (pHat n k i) := by
  rw [isWindowLOOEstimator_def] at hwin
  rcases hwin with ⟨Φ, hΦ_meas, hΦ_loo, hΦ_eq⟩
  have hki : k ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  let L : ℕ := n - k
  have hkn : k + L = n := Nat.add_sub_of_le (hki.trans hin)
  let r : Fin (L + 1) := ⟨i - k, by omega⟩
  have hkr : k + r.1 = i := Nat.add_sub_of_le hki
  have hΩ_ne : Nonempty Ω := by
    by_contra hempty
    have hE : IsEmpty Ω := not_nonempty_iff.mp hempty
    have hP0 : P_ν Set.univ = 0 := by rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty]
    exact one_ne_zero ((measure_univ (μ := P_ν)).symm.trans hP0)
  let x₀ : α := X i (Classical.arbitrary Ω)
  let Y : Ω → (Fin (L + 1) → α) := fun ω j ↦ if j = r then x₀ else X (k + j.1) ω
  have hY_meas : Measurable Y := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j = r
    · simp only [Y, hj, ↓reduceIte]; exact measurable_const
    · simp only [Y, hj, ↓reduceIte]; exact hX (k + j.1)
  have hY_comap : MeasurableSpace.comap Y inferInstance ≤
      ⨆ j ∈ (Finset.univ.erase r : Finset (Fin (L + 1))),
        MeasurableSpace.comap (X (k + j.1)) inferInstance := by
    let m_loo : MeasurableSpace Ω :=
      ⨆ j ∈ (Finset.univ.erase r : Finset (Fin (L + 1))),
        MeasurableSpace.comap (X (k + j.1)) inferInstance
    have hY_loo : Measurable[m_loo] Y := by
      refine @Measurable.of_eval _ _ _ m_loo _ Y fun j ↦ ?_
      by_cases hj : j = r
      · simp only [Y, hj, ↓reduceIte]; exact measurable_const
      · simp only [Y, hj, ↓reduceIte]
        exact Measurable.mono (comap_measurable (X (k + j.1)))
          (le_iSup₂ (f := fun (j : Fin (L + 1)) (_ : j ∈ Finset.univ.erase r) ↦
            MeasurableSpace.comap (X (k + j.1)) inferInstance) j
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) le_rfl
    exact hY_loo.comap_le
  have hind_YX : IndepFun Y (X i) P_ν := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left ?_ hY_comap
    have hle_S :
        (⨆ j ∈ (Finset.univ.erase r : Finset (Fin (L + 1))),
          MeasurableSpace.comap (X (k + j.1)) inferInstance) ≤
        ⨆ m ∈ ((Finset.univ.erase r).image (fun j : Fin (L + 1) ↦ k + j.1) : Finset ℕ),
          MeasurableSpace.comap (X m) inferInstance := by
      refine iSup₂_le fun j hj ↦ ?_
      exact le_iSup₂ (f := fun m (_ : m ∈ (Finset.univ.erase r).image
        (fun j : Fin (L + 1) ↦ k + j.1)) ↦ MeasurableSpace.comap (X m) inferInstance)
        (k + j.1) (Finset.mem_image_of_mem _ hj)
    refine indep_of_indep_of_le_left ?_ hle_S
    have hdisj : Disjoint
        (↑((Finset.univ.erase r).image (fun j : Fin (L + 1) ↦ k + j.1)) : Set ℕ)
        ({i} : Set ℕ) := by
      rw [Set.disjoint_right]
      rintro _ rfl hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      rcases hmem with ⟨j, hj, hjeq⟩
      have hne : j ≠ r := (Finset.mem_erase.mp hj).1
      exact hne (Fin.ext (Nat.add_left_cancel (hjeq.trans hkr.symm)))
    have hind' : iIndep (fun m ↦ MeasurableSpace.comap (X m) inferInstance) P_ν := hind
    have hsup := indep_iSup_of_disjoint (fun m ↦ (hX m).comap_le) hind' hdisj
    simpa only [Finset.mem_coe, iSup_singleton] using hsup
  have hpHat_eq : pHat n k i = fun ω x ↦ Φ L r (Y ω) x := by
    ext ω x
    rw [← hkn, ← hkr, hΦ_eq k L r ω x]
    have hloo := hΦ_loo L r (fun j ↦ X (k + j.1) ω) (Y ω) fun j hj ↦ by
      simp [Y, hj]
    exact congrFun hloo x
  rw [hpHat_eq] at hint ⊢
  exact integral_log_ratio_eq_klLoss hY_meas (hX i) hind_YX hp₁_meas hp₁_nn hXi_law
    (hΦ_meas L r) hint

/-- **Mean and variance bounds for the sample-average LOO discrepancy** (`main.tex:601–604` of
`arXiv:2211.00223v2`): under `SatisfiesKLLossRate` (Eq. (1), `main.tex:139`) and
`SatisfiesTotalVarianceRate` (Eq. (2), `main.tex:151`) on window `[t, t + n_b - 1]` with
`1 ≤ n_b`,
1. `∫ ω, looSampleDiscrepancy p₁ pHat X t n_b ω ∂P_ν ≤ C₁ / (n_b - 1) ^ β₁`, and
2. `Var[looSampleDiscrepancy p₁ pHat X t n_b; P_ν] ≤ C₂ / n_b ^ (2 - β₂)`. -/
theorem mean_and_variance_loo_discrepancy_le [MeasurableSpace Ω] [MeasurableSpace α]
    {P_ν : Measure Ω} {μ : Measure α}
    {p₁ : α → ℝ} {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} {X : ℕ → Ω → α}
    {C₁ β₁ C₂ β₂ : ℝ} {t n_b : ℕ} (hnb : 1 ≤ n_b)
    (hint : ∀ i ∈ Finset.Icc t (t + n_b - 1),
      Integrable (fun ω ↦ Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω))) P_ν)
    (hkl_eq : ∀ i ∈ Finset.Icc t (t + n_b - 1),
      ∫ ω, Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω)) ∂P_ν =
        klLoss P_ν μ p₁ (pHat (t + n_b - 1) t i))
    (hm1 : SatisfiesKLLossRate P_ν μ p₁ pHat C₁ β₁ (t + n_b - 1) t)
    (hm2 : SatisfiesTotalVarianceRate P_ν X p₁ pHat C₂ β₂ (t + n_b - 1) t) :
    ∫ ω, looSampleDiscrepancy p₁ pHat X t n_b ω ∂P_ν ≤ C₁ / ((n_b - 1 : ℕ) : ℝ) ^ β₁ ∧
      variance (looSampleDiscrepancy p₁ pHat X t n_b) P_ν ≤ C₂ / (n_b : ℝ) ^ (2 - β₂) := by
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := Nat.cast_pos.mpr hnb
  have hsub1 : t + n_b - 1 - t = n_b - 1 := by omega
  have hsub2 : t + n_b - 1 - t + 1 = n_b := by omega
  have hcard : (Finset.Icc t (t + n_b - 1)).card = n_b := by rw [Nat.card_Icc]; omega
  refine ⟨?_, ?_⟩
  · have hfun : looSampleDiscrepancy p₁ pHat X t n_b =
        fun ω ↦ (∑ i ∈ Finset.Icc t (t + n_b - 1),
          Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω))) / (n_b : ℝ) := by
      ext ω; exact looSampleDiscrepancy_def _ _ _ _ _ _
    rw [hfun, integral_div, integral_finsetSum _ hint]
    rw [satisfiesKLLossRate_def] at hm1
    have hsum_le :
        ∑ i ∈ Finset.Icc t (t + n_b - 1),
            ∫ ω, Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω)) ∂P_ν ≤
          (n_b : ℝ) * (C₁ / ((n_b - 1 : ℕ) : ℝ) ^ β₁) := by
      calc ∑ i ∈ Finset.Icc t (t + n_b - 1),
              ∫ ω, Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω)) ∂P_ν
          ≤ ∑ _ ∈ Finset.Icc t (t + n_b - 1), (C₁ / ((n_b - 1 : ℕ) : ℝ) ^ β₁) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [hkl_eq i hi]
            simpa only [hsub1] using hm1 i hi
        _ = (n_b : ℝ) * (C₁ / ((n_b - 1 : ℕ) : ℝ) ^ β₁) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    exact (div_le_iff₀ hnb_pos).mpr (by linarith)
  · have hfun :
        looSampleDiscrepancy p₁ pHat X t n_b =
          fun ω ↦ (∑ i ∈ Finset.Icc t (t + n_b - 1),
            Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω))) * (n_b : ℝ)⁻¹ := by
      ext ω; rw [looSampleDiscrepancy_def, div_eq_mul_inv]
    rw [hfun, variance_mul_const, ← totalLogRatioVariance_def]
    have hm2' :
        totalLogRatioVariance P_ν X p₁ (pHat (t + n_b - 1) t) (t + n_b - 1) t ≤
          C₂ * (n_b : ℝ) ^ β₂ := by
      simpa only [satisfiesTotalVarianceRate_def, hsub2] using hm2
    have hpow : (n_b : ℝ) ^ β₂ * ((n_b : ℝ)⁻¹) ^ 2 = ((n_b : ℝ) ^ (2 - β₂))⁻¹ := by
      rw [inv_pow, ← Real.rpow_two, ← div_eq_mul_inv, ← Real.rpow_sub hnb_pos,
        ← Real.rpow_neg hnb_pos.le, neg_sub]
    calc totalLogRatioVariance P_ν X p₁ (pHat (t + n_b - 1) t) (t + n_b - 1) t * ((n_b : ℝ)⁻¹) ^ 2
        ≤ (C₂ * (n_b : ℝ) ^ β₂) * ((n_b : ℝ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right hm2' (sq_nonneg _)
      _ = C₂ * ((n_b : ℝ) ^ β₂ * ((n_b : ℝ)⁻¹) ^ 2) := by ring
      _ = C₂ / (n_b : ℝ) ^ (2 - β₂) := by rw [hpow, div_eq_mul_inv]

/-- **Chebyshev bound for the LOO-LLR discrepancy term (Eqs. (26)–(27),
`main.tex:605–618` of `arXiv:2211.00223v2`)**:
if the sample-average discrepancy `D_b : Ω → ℝ` has mean `μ_D = ∫ ω, D_b ω ∂P₁` and variance
`Var[D_b; P₁] ≤ C₂ / n_b ^ (2 - β₂)`, then:
1. For every `ε > n_b * μ_D`,
   `P₁.real {ω | ε / n_b ≤ D_b ω} ≤ (C₂ / n_b ^ (2 - β₂)) * (ε / n_b - μ_D)⁻¹ ^ 2`, and
2. Whenever `ε ≥ √C₂ * n_b ^ (β₂ / 2) / δ + n_b * μ_D`,
   `P₁.real {ω | ε / n_b ≤ D_b ω} ≤ δ ^ 2`. -/
theorem chebyshev_loo_discrepancy_le [MeasurableSpace Ω] {P₁ : Measure Ω}
    [IsProbabilityMeasure P₁] {D_b : Ω → ℝ} (hD : MemLp D_b 2 P₁)
    {n_b : ℕ} (hnb : 1 ≤ n_b) {C₂ β₂ : ℝ} (hC₂ : 0 < C₂)
    (hvar : variance D_b P₁ ≤ C₂ / (n_b : ℝ) ^ (2 - β₂))
    {ε : ℝ} (hε : (n_b : ℝ) * (∫ ω, D_b ω ∂P₁) < ε) :
    P₁.real {ω | ε / (n_b : ℝ) ≤ D_b ω} ≤
      (C₂ / (n_b : ℝ) ^ (2 - β₂)) * (ε / (n_b : ℝ) - ∫ ω, D_b ω ∂P₁)⁻¹ ^ 2 ∧
      ∀ δ > 0,
        Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / δ + (n_b : ℝ) * (∫ ω, D_b ω ∂P₁) ≤ ε →
        P₁.real {ω | ε / (n_b : ℝ) ≤ D_b ω} ≤ δ ^ 2 := by
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := Nat.cast_pos.mpr hnb
  let μ_D := ∫ ω, D_b ω ∂P₁
  have hc_pos : 0 < ε / (n_b : ℝ) - μ_D := by
    rw [sub_pos, lt_div_iff₀ hnb_pos, mul_comm]; exact hε
  have hsub :
      {ω | ε / (n_b : ℝ) ≤ D_b ω} ⊆ {ω | ε / (n_b : ℝ) - μ_D ≤ |D_b ω - μ_D|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact (sub_le_sub_right hω μ_D).trans (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hD hc_pos
  have hreal :
      P₁.real {ω | ε / (n_b : ℝ) - μ_D ≤ |D_b ω - μ_D|} ≤
        variance D_b P₁ / (ε / (n_b : ℝ) - μ_D) ^ 2 := by
    rw [Measure.real_def]
    have hdiv_nn : 0 ≤ variance D_b P₁ / (ε / (n_b : ℝ) - μ_D) ^ 2 :=
      div_nonneg (variance_nonneg D_b P₁) (sq_nonneg _)
    simpa only [ENNReal.toReal_ofReal hdiv_nn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hbound1 :
      P₁.real {ω | ε / (n_b : ℝ) ≤ D_b ω} ≤
        (C₂ / (n_b : ℝ) ^ (2 - β₂)) * (ε / (n_b : ℝ) - μ_D)⁻¹ ^ 2 := by
    calc P₁.real {ω | ε / (n_b : ℝ) ≤ D_b ω}
        ≤ P₁.real {ω | ε / (n_b : ℝ) - μ_D ≤ |D_b ω - μ_D|} :=
          measureReal_mono hsub (measure_ne_top P₁ _)
      _ ≤ variance D_b P₁ / (ε / (n_b : ℝ) - μ_D) ^ 2 := hreal
      _ ≤ (C₂ / (n_b : ℝ) ^ (2 - β₂)) / (ε / (n_b : ℝ) - μ_D) ^ 2 :=
          div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = (C₂ / (n_b : ℝ) ^ (2 - β₂)) * (ε / (n_b : ℝ) - μ_D)⁻¹ ^ 2 := by
          rw [div_eq_mul_inv, inv_pow]
  refine ⟨hbound1, fun δ hδ hε_ge ↦ hbound1.trans ?_⟩
  have hdiff_ge :
      Real.sqrt C₂ / (δ * (n_b : ℝ) ^ ((2 - β₂) / 2)) ≤ ε / (n_b : ℝ) - μ_D := by
    have h1 : (Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / δ) / (n_b : ℝ) ≤ ε / (n_b : ℝ) - μ_D := by
      rw [le_sub_iff_add_le, div_add' _ _ _ hnb_pos.ne', div_le_div_iff_of_pos_right hnb_pos]
      linarith
    have h2 : (Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / δ) / (n_b : ℝ) =
        Real.sqrt C₂ / (δ * (n_b : ℝ) ^ ((2 - β₂) / 2)) := by
      have hrpow : (n_b : ℝ) ^ (β₂ / 2) * (n_b : ℝ) ^ ((2 - β₂) / 2) = (n_b : ℝ) := by
        rw [← Real.rpow_add hnb_pos]; ring_nf; exact Real.rpow_one (n_b : ℝ)
      have hnb2 : (n_b : ℝ) ^ ((2 - β₂) / 2) ≠ 0 := (Real.rpow_pos_of_pos hnb_pos _).ne'
      rw [div_div, div_eq_div_iff (mul_ne_zero hδ.ne' hnb_pos.ne') (mul_ne_zero hδ.ne' hnb2)]
      calc Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) * (δ * (n_b : ℝ) ^ ((2 - β₂) / 2))
          = Real.sqrt C₂ * δ * ((n_b : ℝ) ^ (β₂ / 2) * (n_b : ℝ) ^ ((2 - β₂) / 2)) := by ring
        _ = Real.sqrt C₂ * (δ * (n_b : ℝ)) := by rw [hrpow]; ring
    rwa [← h2]
  have hlhs_pos : 0 < Real.sqrt C₂ / (δ * (n_b : ℝ) ^ ((2 - β₂) / 2)) := by
    have := Real.rpow_pos_of_pos hnb_pos ((2 - β₂) / 2)
    positivity
  have hinv_le :
      (ε / (n_b : ℝ) - μ_D)⁻¹ ≤ (Real.sqrt C₂ / (δ * (n_b : ℝ) ^ ((2 - β₂) / 2)))⁻¹ :=
    inv_anti₀ hlhs_pos hdiff_ge
  have hsq_le :
      (ε / (n_b : ℝ) - μ_D)⁻¹ ^ 2 ≤
        ((Real.sqrt C₂ / (δ * (n_b : ℝ) ^ ((2 - β₂) / 2)))⁻¹) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hc_pos.le) hinv_le 2
  have hC₂_div_nn : 0 ≤ C₂ / (n_b : ℝ) ^ (2 - β₂) :=
    div_nonneg hC₂.le (Real.rpow_pos_of_pos hnb_pos _).le
  calc (C₂ / (n_b : ℝ) ^ (2 - β₂)) * (ε / (n_b : ℝ) - μ_D)⁻¹ ^ 2
      ≤ (C₂ / (n_b : ℝ) ^ (2 - β₂)) *
          ((Real.sqrt C₂ / (δ * (n_b : ℝ) ^ ((2 - β₂) / 2)))⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hC₂_div_nn
    _ = δ ^ 2 := by
        have hrpow_sq : ((n_b : ℝ) ^ ((2 - β₂) / 2)) ^ 2 = (n_b : ℝ) ^ (2 - β₂) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnb_pos.le]; ring_nf
        have hrpow_ne : (n_b : ℝ) ^ (2 - β₂) ≠ 0 := (Real.rpow_pos_of_pos hnb_pos _).ne'
        rw [inv_div, div_pow, mul_pow, hrpow_sq, Real.sq_sqrt hC₂.le]
        field_simp [hC₂.ne', hrpow_ne]

/-- The Case 1 (`4 * β₁ + β₂ > 2`) slack choice `ε_b = 2 * √C₂ * n_b ^ (β₂ / 2) / δ_b`
(Eq. (28), `main.tex:624` of `arXiv:2211.00223v2`). -/
def delayEpsCase1 (C₂ β₂ : ℝ) (n_b : ℕ) (δ : ℝ) : ℝ :=
  2 * Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / δ

/-- Unfolding lemma for `delayEpsCase1`. -/
lemma delayEpsCase1_def (C₂ β₂ : ℝ) (n_b : ℕ) (δ : ℝ) :
    delayEpsCase1 C₂ β₂ n_b δ = 2 * Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / δ := by rfl

/-- The Case 1 (`4 * β₁ + β₂ > 2`) rate choice
`δ_b = (4 * f^2 * C₂) ^ (1 / 4) / (n_b ^ ((2 - β₂) / 4) * √I)`
(Eq. (29), `main.tex:636` of `arXiv:2211.00223v2`). -/
def delayDeltaCase1 (f C₂ β₂ I : ℝ) (n_b : ℕ) : ℝ :=
  (4 * f ^ 2 * C₂) ^ ((1 : ℝ) / 4) / ((n_b : ℝ) ^ ((2 - β₂) / 4) * Real.sqrt I)

/-- Unfolding lemma for `delayDeltaCase1`. -/
lemma delayDeltaCase1_def (f C₂ β₂ I : ℝ) (n_b : ℕ) :
    delayDeltaCase1 f C₂ β₂ I n_b =
      (4 * f ^ 2 * C₂) ^ ((1 : ℝ) / 4) / ((n_b : ℝ) ^ ((2 - β₂) / 4) * Real.sqrt I) := by rfl

/-- **Case 1 matching identity** (`main.tex:640` of `arXiv:2211.00223v2`):
with `δ_b = delayDeltaCase1 f C₂ β₂ I n_b` and `ε_b = delayEpsCase1 C₂ β₂ n_b δ_b`,
`2 * f * √C₂ / (δ_b * n_b ^ ((2 - β₂) / 2) * I) = δ_b` and `f * ε_b / (n_b * I) = δ_b`. -/
theorem delayCase1_identity {f C₂ β₂ I : ℝ} {n_b : ℕ}
    (hf : 0 < f) (hC₂ : 0 < C₂) (hI : 0 < I) (hnb : 1 ≤ n_b) :
    2 * f * Real.sqrt C₂ /
        (delayDeltaCase1 f C₂ β₂ I n_b * (n_b : ℝ) ^ ((2 - β₂) / 2) * I) =
      delayDeltaCase1 f C₂ β₂ I n_b ∧
      f * delayEpsCase1 C₂ β₂ n_b (delayDeltaCase1 f C₂ β₂ I n_b) / ((n_b : ℝ) * I) =
        delayDeltaCase1 f C₂ β₂ I n_b := by
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := Nat.cast_pos.mpr hnb
  have h4fC_pos : 0 < 4 * f ^ 2 * C₂ := by positivity
  have hnum_sq : ((4 * f ^ 2 * C₂) ^ ((1 : ℝ) / 4)) ^ 2 = 2 * f * Real.sqrt C₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4fC_pos.le,
      show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have h4f : 4 * f ^ 2 * C₂ = (2 * f) ^ 2 * C₂ := by ring
    rw [h4f, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hden_sq :
      ((n_b : ℝ) ^ ((2 - β₂) / 4) * Real.sqrt I) ^ 2 = (n_b : ℝ) ^ ((2 - β₂) / 2) * I := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnb_pos.le,
      show ((2 - β₂) / 4) * ((2 : ℕ) : ℝ) = (2 - β₂) / 2 by ring, Real.sq_sqrt hI.le]
  have hδ_pos : 0 < delayDeltaCase1 f C₂ β₂ I n_b := by
    rw [delayDeltaCase1_def]
    have := Real.rpow_pos_of_pos h4fC_pos ((1 : ℝ) / 4)
    have := Real.rpow_pos_of_pos hnb_pos ((2 - β₂) / 4)
    have := Real.sqrt_pos.mpr hI
    positivity
  have hδ_sq :
      (delayDeltaCase1 f C₂ β₂ I n_b) ^ 2 =
        2 * f * Real.sqrt C₂ / ((n_b : ℝ) ^ ((2 - β₂) / 2) * I) := by
    rw [delayDeltaCase1_def, div_pow, hnum_sq, hden_sq]
  have hrpow_ne : (n_b : ℝ) ^ ((2 - β₂) / 2) ≠ 0 := (Real.rpow_pos_of_pos hnb_pos _).ne'
  have hid1 :
      2 * f * Real.sqrt C₂ /
          (delayDeltaCase1 f C₂ β₂ I n_b * (n_b : ℝ) ^ ((2 - β₂) / 2) * I) =
        delayDeltaCase1 f C₂ β₂ I n_b := by
    rw [div_eq_iff (by positivity)]
    have h1 := (div_eq_iff (mul_ne_zero hrpow_ne hI.ne')).mp hδ_sq.symm
    linarith
  refine ⟨hid1, ?_⟩
  rw [delayEpsCase1_def]
  have hrpow_split : (n_b : ℝ) ^ (β₂ / 2) * (n_b : ℝ) ^ ((2 - β₂) / 2) = (n_b : ℝ) := by
    rw [← Real.rpow_add hnb_pos]; ring_nf; exact Real.rpow_one (n_b : ℝ)
  have hrewrite :
      f * (2 * Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / delayDeltaCase1 f C₂ β₂ I n_b) /
          ((n_b : ℝ) * I) =
        2 * f * Real.sqrt C₂ /
          (delayDeltaCase1 f C₂ β₂ I n_b * (n_b : ℝ) ^ ((2 - β₂) / 2) * I) := by
    rw [← mul_div_assoc, div_div,
      div_eq_div_iff (mul_ne_zero hδ_pos.ne' (mul_ne_zero hnb_pos.ne' hI.ne'))
        (mul_ne_zero (mul_ne_zero hδ_pos.ne' hrpow_ne) hI.ne')]
    calc f * (2 * Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2)) *
            (delayDeltaCase1 f C₂ β₂ I n_b * (n_b : ℝ) ^ ((2 - β₂) / 2) * I)
        = 2 * f * Real.sqrt C₂ * delayDeltaCase1 f C₂ β₂ I n_b * I *
            ((n_b : ℝ) ^ (β₂ / 2) * (n_b : ℝ) ^ ((2 - β₂) / 2)) := by ring
      _ = 2 * f * Real.sqrt C₂ * (delayDeltaCase1 f C₂ β₂ I n_b * ((n_b : ℝ) * I)) := by
          rw [hrpow_split]; ring
  rw [hrewrite, hid1]

/-- The Case 2 (`4 * β₁ + β₂ ≤ 2`) slack choice `ε_b = 2 * C₁ * n_b ^ (1 - β₁)`
(Eq. (31), `main.tex:652` of `arXiv:2211.00223v2`). -/
def delayEpsCase2 (C₁ β₁ : ℝ) (n_b : ℕ) : ℝ :=
  2 * C₁ * (n_b : ℝ) ^ (1 - β₁)

/-- Unfolding lemma for `delayEpsCase2`. -/
lemma delayEpsCase2_def (C₁ β₁ : ℝ) (n_b : ℕ) :
    delayEpsCase2 C₁ β₁ n_b = 2 * C₁ * (n_b : ℝ) ^ (1 - β₁) := by rfl

/-- The Case 2 (`4 * β₁ + β₂ ≤ 2`) rate choice `δ_b = (2 * f * C₁ / I) * n_b ^ (-β₁)`
(Eq. (31), `main.tex:653` of `arXiv:2211.00223v2`). -/
def delayDeltaCase2 (f C₁ β₁ I : ℝ) (n_b : ℕ) : ℝ :=
  (2 * f * C₁ / I) * (n_b : ℝ) ^ (-β₁)

/-- Unfolding lemma for `delayDeltaCase2`. -/
lemma delayDeltaCase2_def (f C₁ β₁ I : ℝ) (n_b : ℕ) :
    delayDeltaCase2 f C₁ β₁ I n_b = (2 * f * C₁ / I) * (n_b : ℝ) ^ (-β₁) := by rfl

/-- **Case 2 matching identity** (Eq. (31), `main.tex:653` of
`arXiv:2211.00223v2`): `f * delayEpsCase2 C₁ β₁ n_b / (n_b * I) = delayDeltaCase2 f C₁ β₁ I n_b`. -/
theorem delayCase2_identity {f C₁ β₁ I : ℝ} {n_b : ℕ} (hI : I ≠ 0) (hnb : 1 ≤ n_b) :
    f * delayEpsCase2 C₁ β₁ n_b / ((n_b : ℝ) * I) = delayDeltaCase2 f C₁ β₁ I n_b := by
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := Nat.cast_pos.mpr hnb
  rw [delayEpsCase2_def, delayDeltaCase2_def]
  have hrpow : (n_b : ℝ) ^ (1 - β₁) = (n_b : ℝ) * (n_b : ℝ) ^ (-β₁) := by
    rw [show 1 - β₁ = 1 + (-β₁) by ring, Real.rpow_add hnb_pos, Real.rpow_one]
  rw [hrpow]
  field_simp [hnb_pos.ne', hI]

/-- **True-LLR threshold shift bound (Eq. (30), `main.tex:628–645` and `655` of
`arXiv:2211.00223v2`)**: in both Case 1 and Case 2, whenever `0 ≤ δ_b`, `f⁻¹ ≤ 1 - δ_b`,
`b ≤ (1 - δ_b) * n_b * I`, and `f * ε_b / (n_b * I) ≤ δ_b` (with `0 < f`, `0 < I`, `1 ≤ n_b`),
we have `b + ε_b ≤ (1 - δ_b ^ 2) * n_b * I`, and therefore
`ℙ₁(∑_{i=1}^{n_b} Z_i ≤ b + ε_b) ≤ ℙ₁(∑_{i=1}^{n_b} Z_i ≤ (1 - δ_b ^ 2) * n_b * I)`. -/
theorem delay_true_llr_threshold_le [MeasurableSpace Ω] {P₁ : Measure Ω}
    [IsFiniteMeasure P₁] (S : Ω → ℝ) {f I b ε δ : ℝ} {n_b : ℕ}
    (hf : 0 < f) (hI : 0 < I) (hnb : 1 ≤ n_b) (hδ_nn : 0 ≤ δ)
    (hδ_f : f⁻¹ ≤ 1 - δ) (hb : b ≤ (1 - δ) * (n_b : ℝ) * I)
    (hε_δ : f * ε / ((n_b : ℝ) * I) ≤ δ) :
    b + ε ≤ (1 - δ ^ 2) * (n_b : ℝ) * I ∧
      P₁.real {ω | S ω ≤ b + ε} ≤ P₁.real {ω | S ω ≤ (1 - δ ^ 2) * (n_b : ℝ) * I} := by
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := Nat.cast_pos.mpr hnb
  have hnbI_pos : 0 < (n_b : ℝ) * I := mul_pos hnb_pos hI
  have hfε : f * ε ≤ δ * ((n_b : ℝ) * I) := (div_le_iff₀ hnbI_pos).mp hε_δ
  have hε_le : ε ≤ (1 - δ) * (δ * ((n_b : ℝ) * I)) := by
    calc ε = f⁻¹ * (f * ε) := by rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]
      _ ≤ f⁻¹ * (δ * ((n_b : ℝ) * I)) :=
          mul_le_mul_of_nonneg_left hfε (inv_pos.mpr hf).le
      _ ≤ (1 - δ) * (δ * ((n_b : ℝ) * I)) :=
          mul_le_mul_of_nonneg_right hδ_f (mul_nonneg hδ_nn hnbI_pos.le)
  have hle : b + ε ≤ (1 - δ ^ 2) * (n_b : ℝ) * I := by linarith
  exact ⟨hle, measureReal_mono (fun ω hω ↦ hω.trans hle) (measure_ne_top P₁ _)⟩

/-- **Single-block LOO failure bound (`main.tex:591–668` of
`arXiv:2211.00223v2`)**: combines `measureReal_looWindowSum_lt_le_add`,
`mean_and_variance_loo_discrepancy_le`, `chebyshev_loo_discrepancy_le`, and
`delay_true_llr_threshold_le`. -/
theorem measureReal_looWindowSum_lt_le_two_mul_sq [MeasurableSpace Ω] [MeasurableSpace α]
    {P_ν : Measure Ω} [IsProbabilityMeasure P_ν] {μ : Measure α}
    (p₀ p₁ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    {C₁ β₁ C₂ β₂ f I b ε δ : ℝ} {t n_b : ℕ}
    (hnb : 1 ≤ n_b) (hC₂ : 0 < C₂) (hf : 0 < f) (hI : 0 < I) (hδ : 0 < δ)
    (hδ_f : f⁻¹ ≤ 1 - δ) (hb : b ≤ (1 - δ) * (n_b : ℝ) * I)
    (hε_δ : f * ε / ((n_b : ℝ) * I) ≤ δ)
    (hp₀ : ∀ᵐ ω ∂P_ν, ∀ i ∈ Finset.Icc t (t + n_b - 1), p₀ (X i ω) ≠ 0)
    (hp₁ : ∀ᵐ ω ∂P_ν, ∀ i ∈ Finset.Icc t (t + n_b - 1), p₁ (X i ω) ≠ 0)
    (hpHat : ∀ᵐ ω ∂P_ν, ∀ i ∈ Finset.Icc t (t + n_b - 1),
      pHat (t + n_b - 1) t i ω (X i ω) ≠ 0)
    (hint : ∀ i ∈ Finset.Icc t (t + n_b - 1),
      Integrable (fun ω ↦ Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω))) P_ν)
    (hkl_eq : ∀ i ∈ Finset.Icc t (t + n_b - 1),
      ∫ ω, Real.log (p₁ (X i ω) / pHat (t + n_b - 1) t i ω (X i ω)) ∂P_ν =
        klLoss P_ν μ p₁ (pHat (t + n_b - 1) t i))
    (hD_mem : MemLp (looSampleDiscrepancy p₁ pHat X t n_b) 2 P_ν)
    (hm1 : SatisfiesKLLossRate P_ν μ p₁ pHat C₁ β₁ (t + n_b - 1) t)
    (hm2 : SatisfiesTotalVarianceRate P_ν X p₁ pHat C₂ β₂ (t + n_b - 1) t)
    (hε_dom : Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / δ +
      (n_b : ℝ) * (C₁ / ((n_b - 1 : ℕ) : ℝ) ^ β₁) ≤ ε)
    (hlai : P_ν.real {ω | trueWindowSum p₀ p₁ X (t + n_b - 1) t ω ≤
        (1 - δ ^ 2) * (n_b : ℝ) * I} ≤ δ ^ 2) :
    P_ν.real {ω | looWindowSum p₀ pHat X (t + n_b - 1) t ω < b} ≤ 2 * δ ^ 2 := by
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := Nat.cast_pos.mpr hnb
  have hmv := mean_and_variance_loo_discrepancy_le hnb hint hkl_eq hm1 hm2
  have hfirst_pos : 0 < Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / δ := by
    have := Real.sqrt_pos.mpr hC₂
    have := Real.rpow_pos_of_pos hnb_pos (β₂ / 2)
    positivity
  have hmean_mul_le :
      (n_b : ℝ) * (∫ ω, looSampleDiscrepancy p₁ pHat X t n_b ω ∂P_ν) ≤
        (n_b : ℝ) * (C₁ / ((n_b - 1 : ℕ) : ℝ) ^ β₁) :=
    mul_le_mul_of_nonneg_left hmv.1 hnb_pos.le
  have hε_ge :
      Real.sqrt C₂ * (n_b : ℝ) ^ (β₂ / 2) / δ +
          (n_b : ℝ) * (∫ ω, looSampleDiscrepancy p₁ pHat X t n_b ω ∂P_ν) ≤ ε := by
    linarith
  have hε_gt : (n_b : ℝ) * (∫ ω, looSampleDiscrepancy p₁ pHat X t n_b ω ∂P_ν) < ε := by linarith
  have hterm2 :
      P_ν.real {ω | ε / (n_b : ℝ) ≤ looSampleDiscrepancy p₁ pHat X t n_b ω} ≤ δ ^ 2 :=
    (chebyshev_loo_discrepancy_le hD_mem hnb hC₂ hmv.2 hε_gt).2 δ hδ hε_ge
  have hterm1 :
      P_ν.real {ω | trueWindowSum p₀ p₁ X (t + n_b - 1) t ω ≤ b + ε} ≤ δ ^ 2 :=
    ((delay_true_llr_threshold_le (trueWindowSum p₀ p₁ X (t + n_b - 1) t)
      hf hI hnb hδ.le hδ_f hb hε_δ).2).trans hlai
  have hset_ae :
      ({ω | ε / (n_b : ℝ) ≤
        (trueWindowSum p₀ p₁ X (t + n_b - 1) t ω -
          looWindowSum p₀ pHat X (t + n_b - 1) t ω) / (n_b : ℝ)} : Set Ω) =ᵐ[P_ν]
        {ω | ε / (n_b : ℝ) ≤ looSampleDiscrepancy p₁ pHat X t n_b ω} := by
    filter_upwards [hp₀, hp₁, hpHat] with ω h0 h1 hh
    rw [trueWindowSum_sub_looWindowSum_div_eq_looSampleDiscrepancy h0 h1 hh]
  calc P_ν.real {ω | looWindowSum p₀ pHat X (t + n_b - 1) t ω < b}
      ≤ P_ν.real {ω | trueWindowSum p₀ p₁ X (t + n_b - 1) t ω ≤ b + ε} +
          P_ν.real {ω | ε / (n_b : ℝ) ≤
            (trueWindowSum p₀ p₁ X (t + n_b - 1) t ω -
              looWindowSum p₀ pHat X (t + n_b - 1) t ω) / (n_b : ℝ)} :=
        measureReal_looWindowSum_lt_le_add p₀ p₁ pHat X t hnb b ε
    _ = P_ν.real {ω | trueWindowSum p₀ p₁ X (t + n_b - 1) t ω ≤ b + ε} +
          P_ν.real {ω | ε / (n_b : ℝ) ≤ looSampleDiscrepancy p₁ pHat X t n_b ω} := by
        rw [measureReal_congr hset_ae]
    _ ≤ δ ^ 2 + δ ^ 2 := add_le_add hterm1 hterm2
    _ = 2 * δ ^ 2 := by ring

end DiscrepancyAndRates

/-! ### Unconditional Lemma III.2 -/

section LemmaDelay

private lemma lemma_delay_eps {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {μ : Measure α}
    {p₀ p₁ : α → ℝ} (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hsupp : ∀ x, 0 < p₁ x → 0 < p₀ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₁ x → 0 < pHat n k i ω x)
    {C₁ β₁ C₂ β₂ : ℝ} (hβ₁ : 0 < β₁) (hC₂ : 0 < C₂) (hβ₂ : β₂ < 2)
    (hlog_memLp : ∀ᶠ n_b in atTop, ∀ i ∈ Finset.Icc 1 n_b,
      MemLp (fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω))) 2 (P 1))
    (hm1 : ∀ᶠ n_b in atTop, SatisfiesKLLossRate (P 1) μ p₁ pHat C₁ β₁ n_b 1)
    (hm2 : ∀ᶠ n_b in atTop, SatisfiesTotalVarianceRate (P 1) X p₁ pHat C₂ β₂ n_b 1)
    {m : ℝ → ℕ} {f : ℝ} (hm : IsValidWindowSchedule m f (densityKL μ p₁ p₀))
    {b : ℝ → ℝ} (hb_lim : Tendsto (fun α : ℝ ↦ b α / |Real.log α|) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hlai_lower : SatisfiesLaiLower P (trueLLR p₀ p₁ X) (densityKL μ p₁ p₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      waddENNReal P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) ≤
        ENNReal.ofReal ((1 + ε) * (|Real.log α| / densityKL μ p₁ p₀)) := by
  let I := densityKL μ p₁ p₀
  have hm' := hm
  rw [isValidWindowSchedule_def] at hm'
  rcases hm' with ⟨hf, hI, ⟨c, hc_gt, hc_ev⟩, _⟩
  have hf_pos : 0 < f := zero_lt_one.trans hf
  have h1_sub_finv_pos : 0 < 1 - f⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hf)
  have hfc_pos : 0 < c * I / f - 1 := by
    rw [sub_pos, one_lt_div hf_pos]
    have h1 := (mul_lt_mul_iff_of_pos_right hI).mpr hc_gt
    rw [mul_assoc, inv_mul_cancel₀ hI.ne', mul_one] at h1
    exact h1
  let δ : ℝ := min (1 / 4) (min ((1 - f⁻¹) / 2) (ε / (4 * (1 + ε))))
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt hδ_le_quarter (by norm_num)
  have hδ_lt_one : δ < 1 := lt_trans hδ_lt_half (by norm_num)
  have hδ_le_f : δ ≤ 1 - f⁻¹ := by
    have h1 : δ ≤ (1 - f⁻¹) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_le_eps : δ ≤ ε / (4 * (1 + ε)) := (min_le_right _ _).trans (min_le_right _ _)
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  let n_of : ℝ → ℕ := fun α ↦ delayBlockSize (b α) I δ
  have hlog_atTop : Tendsto (fun α : ℝ ↦ |Real.log α|) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hb_atTop : Tendsto b (𝓝[>] (0 : ℝ)) atTop := by
    have hmul : Tendsto (fun α : ℝ ↦ (b α / |Real.log α|) * |Real.log α|) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hb_lim hlog_atTop
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hIoo
    have habs_ne : |Real.log α| ≠ 0 :=
      (abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne).ne'
    exact div_mul_cancel₀ _ habs_ne
  have hn_atTop' : Tendsto n_of (𝓝[>] (0 : ℝ)) atTop := by
    rw [tendsto_atTop]
    intro N
    have hdiv_atTop : Tendsto (fun α : ℝ ↦ b α / (I * (1 - δ))) (𝓝[>] (0 : ℝ)) atTop :=
      hb_atTop.atTop_div_const (mul_pos hI h1mδ_pos)
    filter_upwards [hdiv_atTop.eventually (eventually_ge_atTop (N : ℝ))] with α hα
    exact Nat.le_floor hα
  -- Eventual lower-tail probability from SatisfiesLaiLower at fixed constant δ / 3 ∈ (0, 1)
  have hδ3_Ioo : δ / 3 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlai_ev : ∀ᶠ k : ℕ in atTop,
      (P 1).real {ω | ∑ i ∈ Finset.Icc 1 (1 + k), trueLLR p₀ p₁ X i ω ≤
        (1 - δ / 3) * (k : ℝ) * I} ≤ δ / 2 := by
    rw [satisfiesLaiLower_def] at hlai_lower
    have hlim := hlai_lower (δ / 3) hδ3_Ioo
    filter_upwards [hlim.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < δ / 2))] with k hk
    have hbdd : BddAbove (Set.range fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2} ↦
        (P p.1.1).real {ω | ∑ i ∈ Finset.Icc p.1.2 (p.1.2 + k), trueLLR p₀ p₁ X i ω ≤
          (1 - δ / 3) * (k : ℝ) * I}) :=
      ⟨1, by rintro _ ⟨_, rfl⟩; exact measureReal_le_one⟩
    exact (le_ciSup_of_le hbdd ⟨(1, 1), le_rfl, le_rfl⟩ le_rfl).trans hk
  -- Eventual KL-loss mean ≤ (δ / 6) * I and Chebyshev variance term ≤ δ / 2
  have hkl_small : ∀ᶠ n : ℕ in atTop, C₁ / ((n - 1 : ℕ) : ℝ) ^ β₁ ≤ (δ / 6) * I := by
    have hsub_atTop : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      filter_upwards [eventually_ge_atTop (⌈M⌉₊ + 1)] with n hn
      have h1 : (⌈M⌉₊ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈M⌉₊ ≤ n - 1)
      exact (Nat.le_ceil M).trans h1
    have hlim : Tendsto (fun n : ℕ ↦ C₁ / ((n - 1 : ℕ) : ℝ) ^ β₁) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hβ₁).comp hsub_atTop)
    exact hlim.eventually (Iic_mem_nhds (by positivity : 0 < (δ / 6) * I))
  have hvar_small : ∀ᶠ n : ℕ in atTop,
      (C₂ / (n : ℝ) ^ (2 - β₂)) * ((δ / 6) * I)⁻¹ ^ 2 ≤ δ / 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ (C₂ / (n : ℝ) ^ (2 - β₂)) * ((δ / 6) * I)⁻¹ ^ 2)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ C₂ / (n : ℝ) ^ (2 - β₂)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (sub_pos.mpr hβ₂)).comp tendsto_natCast_atTop_atTop)
      simpa using h1.mul_const (((δ / 6) * I)⁻¹ ^ 2)
    exact hlim.eventually (Iic_mem_nhds (by positivity : 0 < δ / 2))
  let hn_large_N : ℕ := max 2 (⌈6 / δ⌉₊ + 2)
  have hnb_ev_N : ∀ᶠ α in 𝓝[>] (0 : ℝ), hn_large_N ≤ n_of α :=
    hn_atTop'.eventually (eventually_ge_atTop hn_large_N)
  have hlai_ev_α : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      (P 1).real {ω | ∑ i ∈ Finset.Icc 1 (1 + (n_of α - 1)), trueLLR p₀ p₁ X i ω ≤
        (1 - δ / 3) * ((n_of α - 1 : ℕ) : ℝ) * I} ≤ δ / 2 := by
    have hsub : Tendsto (fun α ↦ n_of α - 1) (𝓝[>] (0 : ℝ)) atTop := by
      rw [tendsto_atTop]
      intro N
      filter_upwards [hn_atTop'.eventually (eventually_ge_atTop (N + 1))] with α hα
      omega
    exact hsub.eventually hlai_ev
  have hkl_ev_α := hn_atTop'.eventually hkl_small
  have hvar_ev_α := hn_atTop'.eventually hvar_small
  have hlog_ev_α := hn_atTop'.eventually hlog_memLp
  have hm1_ev_α := hn_atTop'.eventually hm1
  have hm2_ev_α := hn_atTop'.eventually hm2
  have hb_near1 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      b α / |Real.log α| ≤ min (c * I / f) (1 + δ) := by
    have hgt1 : 1 < min (c * I / f) (1 + δ) := lt_min (by linarith) (by linarith)
    exact hb_lim.eventually (Iic_mem_nhds hgt1)
  have hb_pos_ev : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 ≤ b α :=
    hb_atTop.eventually (eventually_ge_atTop 0)
  filter_upwards [hc_ev, hnb_ev_N, hlai_ev_α, hkl_ev_α, hvar_ev_α,
    hlog_ev_α, hm1_ev_α, hm2_ev_α, hb_near1, hb_pos_ev,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with
      α hα_c hα_N hα_lai hα_kl hα_var hα_log hα_m1 hα_m2 hα_b1 hα_bnn hα_Ioo
  have hα_pos : 0 < α := hα_Ioo.1
  have hα_lt1 : α < 1 := hα_Ioo.2.trans (by norm_num)
  have habs_pos : 0 < |Real.log α| := abs_pos.mpr (Real.log_neg hα_pos hα_lt1).ne
  have hnb_ge2 : 2 ≤ n_of α := (le_max_left 2 _).trans hα_N
  have hnb_ge1 : 1 ≤ n_of α := by omega
  have hnb_pos : (0 : ℝ) < (n_of α : ℝ) := Nat.cast_pos.mpr hnb_ge1
  have hnb_ge_6δ : 6 / δ ≤ (n_of α : ℝ) := by
    have h1 : ⌈6 / δ⌉₊ ≤ n_of α := by
      have := (le_max_right 2 (⌈6 / δ⌉₊ + 2)).trans hα_N
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  -- Window inclusion: n_of α ≤ m α
  have hfb_le_m : f * b α / I ≤ (m α : ℝ) := by
    have hbc : b α / |Real.log α| ≤ c * I / f := hα_b1.trans (min_le_left _ _)
    have h1 : b α ≤ (c * I / f) * |Real.log α| := (div_le_iff₀ habs_pos).mp hbc
    have h2 : c * |Real.log α| ≤ (m α : ℝ) := (le_div_iff₀ habs_pos).mp hα_c
    have h3 : f * b α / I ≤ c * |Real.log α| := by
      rw [div_le_iff₀ hI]
      have := mul_le_mul_of_nonneg_left h1 hf_pos.le
      have hid : f * ((c * I / f) * |Real.log α|) = c * |Real.log α| * I := by
        field_simp [hf_pos.ne']
      linarith
    exact h3.trans h2
  have hnb_le_m : n_of α ≤ m α :=
    delayBlockSize_le_window hf hI hα_bnn hδ_le_f hfb_le_m
  -- Single-block failure probability bound on P 1 with slack ε_s = (δ / 3) * n_b * I
  let ε_s : ℝ := (δ / 3) * (n_of α : ℝ) * I
  have h1_add_eq : 1 + n_of α - 1 = n_of α := by omega
  have h1_sub_eq : 1 + (n_of α - 1) = n_of α := by omega
  -- Term 1: trueWindowSum ≤ b + ε_s ⊆ trueWindowSum ≤ (1 - δ / 3) * (n_b - 1) * I
  have hterm1 :
      (P 1).real {ω | trueWindowSum p₀ p₁ X (1 + n_of α - 1) 1 ω ≤ b α + ε_s} ≤ δ / 2 := by
    have hb_lt : b α < (1 - δ) * ((n_of α + 1 : ℕ) : ℝ) * I :=
      lt_delayBlockSize_add_one hI hδ_lt_one
    have hthr_le : b α + ε_s ≤ (1 - δ / 3) * ((n_of α - 1 : ℕ) : ℝ) * I := by
      have hnb1 : ((n_of α - 1 : ℕ) : ℝ) = (n_of α : ℝ) - 1 := by
        rw [Nat.cast_sub hnb_ge1, Nat.cast_one]
      have hnbp1 : ((n_of α + 1 : ℕ) : ℝ) = (n_of α : ℝ) + 1 := by push_cast; rfl
      have hδn : 6 ≤ δ * (n_of α : ℝ) := by
        have := (div_le_iff₀ hδ_pos).mp hnb_ge_6δ
        linarith
      rw [hnb1]
      rw [hnbp1] at hb_lt
      dsimp only [ε_s]
      have hdiff :
          (1 - δ / 3) * ((n_of α : ℝ) - 1) * I -
            ((1 - δ) * ((n_of α : ℝ) + 1) * I + (δ / 3) * (n_of α : ℝ) * I) =
          ((δ / 3) * (n_of α : ℝ) - (2 - 4 * δ / 3)) * I := by ring
      have hpos : 0 ≤ ((δ / 3) * (n_of α : ℝ) - (2 - 4 * δ / 3)) * I :=
        mul_nonneg (by linarith) hI.le
      linarith
    have hsub :
        {ω | trueWindowSum p₀ p₁ X (1 + n_of α - 1) 1 ω ≤ b α + ε_s} ⊆
          {ω | ∑ i ∈ Finset.Icc 1 (1 + (n_of α - 1)), trueLLR p₀ p₁ X i ω ≤
            (1 - δ / 3) * ((n_of α - 1 : ℕ) : ℝ) * I} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, trueWindowSum_def, h1_add_eq] at hω
      rw [Set.mem_ofPred_eq, h1_sub_eq]
      exact hω.trans hthr_le
    exact (measureReal_mono hsub (measure_ne_top (P 1) _)).trans hα_lai
  -- Term 2: Chebyshev bound on looSampleDiscrepancy
  have hint_all : ∀ i ∈ Finset.Icc 1 (1 + n_of α - 1),
      Integrable (fun ω ↦ Real.log (p₁ (X i ω) / pHat (1 + n_of α - 1) 1 i ω (X i ω))) (P 1) := by
    rw [h1_add_eq]
    intro i hi
    exact (hα_log i hi).integrable one_le_two
  have hkl_all : ∀ i ∈ Finset.Icc 1 (1 + n_of α - 1),
      ∫ ω, Real.log (p₁ (X i ω) / pHat (1 + n_of α - 1) 1 i ω (X i ω)) ∂(P 1) =
        klLoss (P 1) μ p₁ (pHat (1 + n_of α - 1) 1 i) := by
    intro i hi
    refine integral_log_ratio_windowLOO_eq_klLoss hp₁_meas hp₁_nn hX
      (hind_P 1 le_rfl) hwin hi (hpost_law 1 le_rfl i (Finset.mem_Icc.mp hi).1) (hint_all i hi)
  have hmv := mean_and_variance_loo_discrepancy_le hnb_ge1 hint_all hkl_all
    (by simpa only [h1_add_eq] using hα_m1)
    (by simpa only [h1_add_eq] using hα_m2)
  have hD_memLp : MemLp (looSampleDiscrepancy p₁ pHat X 1 (n_of α)) 2 (P 1) := by
    have hfun : looSampleDiscrepancy p₁ pHat X 1 (n_of α) =
        fun ω ↦ (n_of α : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n_of α),
          Real.log (p₁ (X i ω) / pHat (n_of α) 1 i ω (X i ω)) := by
      ext ω; rw [looSampleDiscrepancy_def, h1_add_eq, div_eq_inv_mul]
    rw [hfun]
    have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 (n_of α),
        Real.log (p₁ (X i ω) / pHat (n_of α) 1 i ω (X i ω))) 2 (P 1) := by
      have hgen : ∀ s : Finset ℕ, (∀ i ∈ s,
          MemLp (fun ω ↦ Real.log (p₁ (X i ω) / pHat (n_of α) 1 i ω (X i ω))) 2 (P 1)) →
          MemLp (fun ω ↦ ∑ i ∈ s,
            Real.log (p₁ (X i ω) / pHat (n_of α) 1 i ω (X i ω))) 2 (P 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _; simp
        | insert a s ha ih =>
          intro hs
          have ha_mem := hs a (Finset.mem_insert_self a s)
          have hs_mem := ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
          have hadd := ha_mem.add hs_mem
          have heq : (fun ω ↦ ∑ i ∈ insert a s,
              Real.log (p₁ (X i ω) / pHat (n_of α) 1 i ω (X i ω))) =
            (fun ω ↦ Real.log (p₁ (X a ω) / pHat (n_of α) 1 a ω (X a ω))) +
              (fun ω ↦ ∑ i ∈ s, Real.log (p₁ (X i ω) / pHat (n_of α) 1 i ω (X i ω))) := by
            ext ω; exact Finset.sum_insert ha
          rwa [heq]
      exact hgen (Finset.Icc 1 (n_of α)) (fun i hi ↦ hα_log i hi)
    exact hsum.const_mul (n_of α : ℝ)⁻¹
  have hε_div_eq : ε_s / (n_of α : ℝ) = (δ / 3) * I := by
    dsimp only [ε_s]; field_simp [hnb_pos.ne']
  have hmean_le : ∫ ω, looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω ∂(P 1) ≤ (δ / 6) * I :=
    hmv.1.trans hα_kl
  have hdiff_ge : (δ / 6) * I ≤
      ε_s / (n_of α : ℝ) - ∫ ω, looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω ∂(P 1) := by
    rw [hε_div_eq]; linarith
  have hε_gt : (n_of α : ℝ) * (∫ ω, looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω ∂(P 1)) < ε_s := by
    have h1 : (∫ ω, looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω ∂(P 1)) < ε_s / (n_of α : ℝ) := by
      rw [hε_div_eq]; linarith [mul_pos hδ_pos hI]
    rwa [lt_div_iff₀ hnb_pos, mul_comm] at h1
  have hcheb1 := (chebyshev_loo_discrepancy_le hD_memLp hnb_ge1 hC₂ hmv.2 hε_gt).1
  have hterm2 :
      (P 1).real {ω | ε_s / (n_of α : ℝ) ≤
        (trueWindowSum p₀ p₁ X (1 + n_of α - 1) 1 ω -
          looWindowSum p₀ pHat X (1 + n_of α - 1) 1 ω) / (n_of α : ℝ)} ≤ δ / 2 := by
    have hae_p1 : ∀ᵐ x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x)), 0 < p₁ x := by
      rw [ae_iff]
      have hmeas : MeasurableSet {x | ¬0 < p₁ x} :=
        (measurableSet_lt measurable_const hp₁_meas).compl
      rw [withDensity_apply _ hmeas]
      refine (lintegral_eq_zero_iff hp₁_meas.ennreal_ofReal).mpr ?_
      filter_upwards [ae_restrict_mem hmeas] with x hx
      have hx0 : p₁ x = 0 := le_antisymm (not_lt.mp hx) (hp₁_nn x)
      simp [hx0]
    have hae_pos : ∀ᵐ ω ∂(P 1), ∀ i ∈ Finset.Icc 1 (1 + n_of α - 1), 0 < p₁ (X i ω) := by
      refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦ ?_
      have hmap : ∀ᵐ x ∂((P 1).map (X i)), 0 < p₁ x := by
        rw [hpost_law 1 le_rfl i (Finset.mem_Icc.mp hi).1]
        exact hae_p1
      exact ae_of_ae_map (hX i).aemeasurable hmap
    have hset_ae :
        ({ω | ε_s / (n_of α : ℝ) ≤
          (trueWindowSum p₀ p₁ X (1 + n_of α - 1) 1 ω -
            looWindowSum p₀ pHat X (1 + n_of α - 1) 1 ω) / (n_of α : ℝ)} : Set Ω) =ᵐ[P 1]
          {ω | ε_s / (n_of α : ℝ) ≤ looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω} := by
      filter_upwards [hae_pos] with ω hω
      rw [trueWindowSum_sub_looWindowSum_div_eq_looSampleDiscrepancy
        (fun i hi ↦ (hsupp _ (hω i hi)).ne') (fun i hi ↦ (hω i hi).ne')
        (fun i hi ↦ (hpHat_pos _ _ _ _ _ le_rfl (Finset.mem_Icc.mp hi).1
          (Finset.mem_Icc.mp hi).2 (hω i hi)).ne')]
    rw [measureReal_congr hset_ae]
    have hinv_le :
        (ε_s / (n_of α : ℝ) - ∫ ω, looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω ∂(P 1))⁻¹ ≤
          ((δ / 6) * I)⁻¹ :=
      inv_anti₀ (by positivity) hdiff_ge
    have hsq_le :
        (ε_s / (n_of α : ℝ) - ∫ ω, looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω ∂(P 1))⁻¹ ^ 2 ≤
          ((δ / 6) * I)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [mul_pos hδ_pos hI])) hinv_le 2
    have hC2_nn : 0 ≤ C₂ / (n_of α : ℝ) ^ (2 - β₂) :=
      div_nonneg hC₂.le (Real.rpow_pos_of_pos hnb_pos _).le
    calc (P 1).real {ω | ε_s / (n_of α : ℝ) ≤ looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω}
        ≤ (C₂ / (n_of α : ℝ) ^ (2 - β₂)) *
            (ε_s / (n_of α : ℝ) - ∫ ω, looSampleDiscrepancy p₁ pHat X 1 (n_of α) ω ∂(P 1))⁻¹ ^ 2 :=
          hcheb1
      _ ≤ (C₂ / (n_of α : ℝ) ^ (2 - β₂)) * ((δ / 6) * I)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hC2_nn
      _ ≤ δ / 2 := hα_var
  have hfail_le : (P 1).real {ω | looWindowSum p₀ pHat X (n_of α) 1 ω < b α} ≤ δ := by
    have hsplit := measureReal_looWindowSum_lt_le_add (P_ν := P 1) p₀ p₁ pHat X 1 hnb_ge1 (b α) ε_s
    rw [h1_add_eq] at hsplit hterm1 hterm2
    linarith
  have hwadd := (wadd_le_of_block_failure_prob hp₀_meas hX hind_P hpost_law hwin
    hnb_ge2 hnb_le_m hδ_pos.le hδ_lt_one hfail_le).1
  refine hwadd.trans (ENNReal.ofReal_le_ofReal ?_)
  have hb_le_1d : b α ≤ (1 + δ) * |Real.log α| :=
    (div_le_iff₀ habs_pos).mp (hα_b1.trans (min_le_right _ _))
  have hrat_le : (1 + δ) / ((1 - δ) * (1 - δ)) ≤ 1 + ε := by
    rw [div_le_iff₀ (mul_pos h1mδ_pos h1mδ_pos)]
    have h4δ : 4 * δ * (1 + ε) ≤ ε := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * (1 + ε))).mp hδ_le_eps
      linarith
    nlinarith
  calc (n_of α : ℝ) / (1 - δ)
      ≤ (b α / (I * (1 - δ))) / (1 - δ) :=
        div_le_div_of_nonneg_right (delayBlockSize_le_div hα_bnn hI hδ_lt_one) h1mδ_pos.le
    _ = b α / (I * ((1 - δ) * (1 - δ))) := by rw [div_div, mul_assoc]
    _ ≤ ((1 + δ) * |Real.log α|) / (I * ((1 - δ) * (1 - δ))) :=
        div_le_div_of_nonneg_right hb_le_1d (mul_pos hI (mul_pos h1mδ_pos h1mδ_pos)).le
    _ = ((1 + δ) / ((1 - δ) * (1 - δ))) * (|Real.log α| / I) := by
        field_simp [hI.ne', h1mδ_pos.ne']
    _ ≤ (1 + ε) * (|Real.log α| / I) :=
        mul_le_mul_of_nonneg_right hrat_le (div_nonneg habs_pos.le hI.le)

/-- **Lemma III.2 (`main.tex:527–535` of `arXiv:2211.00223v2`) — Unconditional
Asymptotic Detection Delay Upper Bound**:
for pre- and post-change densities `p₀, p₁` with respect to `μ` satisfying support containment
(`0 < p₁ x → 0 < p₀ x`) and positive KL divergence `I = densityKL μ p₁ p₀`, an independent
observation sequence `X` with post-change density `p₁`, a window leave-one-out estimator `pHat`
positive on `densitySupport p₁` satisfying `IsWindowLOOEstimator X pHat`,
Eq. (1) (`main.tex:139`, `SatisfiesKLLossRate` with `β₁ > 0`) and
Eq. (2) (`main.tex:151`, `SatisfiesTotalVarianceRate` with `C₂ > 0, β₂ < 2`) eventually as
`n_b → ∞` (`main.tex:138`),
a valid window schedule `m` (`IsValidWindowSchedule m f I`), a threshold rule
`b_α / |log α| → 1`, and Lai's lower-tail condition Eq. (13) (`main.tex:305`, `SatisfiesLaiLower`),
there exists `r : ℝ → ℝ` with `r(α) → 0` as `α → 0^+` such that eventually
`waddENNReal P (obsFiltration X hX) (τ̂(b_α)) ≤ ENNReal.ofReal ((|log α| / I) * (1 + r α))` and
`wadd P (obsFiltration X hX) (τ̂(b_α)) ≤ (|log α| / I) * (1 + r α)`. -/
theorem lemma_delay {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {μ : Measure α}
    {p₀ p₁ : α → ℝ} (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hsupp : ∀ x, 0 < p₁ x → 0 < p₀ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₁ x → 0 < pHat n k i ω x)
    {C₁ β₁ C₂ β₂ : ℝ} (hβ₁ : 0 < β₁) (hC₂ : 0 < C₂) (hβ₂ : β₂ < 2)
    (hlog_memLp : ∀ᶠ n_b in atTop, ∀ i ∈ Finset.Icc 1 n_b,
      MemLp (fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω))) 2 (P 1))
    (hm1 : ∀ᶠ n_b in atTop, SatisfiesKLLossRate (P 1) μ p₁ pHat C₁ β₁ n_b 1)
    (hm2 : ∀ᶠ n_b in atTop, SatisfiesTotalVarianceRate (P 1) X p₁ pHat C₂ β₂ n_b 1)
    {m : ℝ → ℕ} {f : ℝ} (hm : IsValidWindowSchedule m f (densityKL μ p₁ p₀))
    {b : ℝ → ℝ} (hb_lim : Tendsto (fun α : ℝ ↦ b α / |Real.log α|) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hlai_lower : SatisfiesLaiLower P (trueLLR p₀ p₁ X) (densityKL μ p₁ p₀)) :
    ∃ r : ℝ → ℝ,
      Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∀ᶠ α in 𝓝[>] (0 : ℝ),
          waddENNReal P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) ≤
            ENNReal.ofReal ((|Real.log α| / densityKL μ p₁ p₀) * (1 + r α)) ∧
          wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) ≤
            (|Real.log α| / densityKL μ p₁ p₀) * (1 + r α) := by
  let I := densityKL μ p₁ p₀
  have hI : 0 < I := (isValidWindowSchedule_def _ _ _ ▸ hm).2.1
  let r : ℝ → ℝ := fun α ↦
    max 0 (wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) /
      (|Real.log α| / I) - 1)
  have hev_eps (ε : ℝ) (hε : 0 < ε) :=
    lemma_delay_eps hp₀_meas hp₁_meas hp₁_nn hsupp hX hind_P hpost_law hwin hpHat_pos
      hβ₁ hC₂ hβ₂ hlog_memLp hm1 hm2 hm hb_lim hlai_lower hε
  have hr_lim : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hev_eps (ε / 2) (half_pos hε),
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα hIoo
    have habs_pos : 0 < |Real.log α| :=
      abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne
    have hopt_pos : 0 < |Real.log α| / I := div_pos habs_pos hI
    have hr_nn : 0 ≤ r α := le_max_left _ _
    have hw_le : wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) ≤
        (1 + ε / 2) * (|Real.log α| / I) := by
      rw [wadd_def]
      have hnn : 0 ≤ (1 + ε / 2) * (|Real.log α| / I) := by positivity
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hα
      rwa [ENNReal.toReal_ofReal hnn] at h1
    have hquot_le :
        wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) /
          (|Real.log α| / I) - 1 ≤ ε / 2 := by
      have := (div_le_iff₀ hopt_pos).mpr hw_le
      linarith
    have hr_le : r α ≤ ε / 2 := max_le (half_pos hε).le hquot_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]
    linarith
  refine ⟨r, hr_lim, ?_⟩
  filter_upwards [hev_eps 1 zero_lt_one,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα1 hIoo
  have habs_pos : 0 < |Real.log α| :=
    abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne
  have hopt_pos : 0 < |Real.log α| / I := div_pos habs_pos hI
  have hne_top :
      waddENNReal P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hα1
  have hw_le :
      wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) ≤
        (|Real.log α| / I) * (1 + r α) := by
    have h1 :
        wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) /
          (|Real.log α| / I) - 1 ≤ r α := le_max_right _ _
    have h2 :
        wadd P (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X (m α) (b α)) /
          (|Real.log α| / I) ≤ 1 + r α := by linarith
    have := (div_le_iff₀ hopt_pos).mp h2
    linarith
  refine ⟨?_, hw_le⟩
  rw [← ENNReal.ofReal_toReal hne_top]
  have hw_le' := hw_le
  rw [wadd_def] at hw_le'
  exact ENNReal.ofReal_le_ofReal hw_le'

/-- Specialization of `lemma_delay` to the paper's threshold rule
`b_α = looThreshold α (m α) = |log α| + log(8 * m_α)`, using
`tendsto_looThreshold_div_abs_log`. -/
theorem lemma_delay_looThreshold {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {μ : Measure α}
    {p₀ p₁ : α → ℝ} (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hsupp : ∀ x, 0 < p₁ x → 0 < p₀ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₁ x → 0 < pHat n k i ω x)
    {C₁ β₁ C₂ β₂ : ℝ} (hβ₁ : 0 < β₁) (hC₂ : 0 < C₂) (hβ₂ : β₂ < 2)
    (hlog_memLp : ∀ᶠ n_b in atTop, ∀ i ∈ Finset.Icc 1 n_b,
      MemLp (fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω))) 2 (P 1))
    (hm1 : ∀ᶠ n_b in atTop, SatisfiesKLLossRate (P 1) μ p₁ pHat C₁ β₁ n_b 1)
    (hm2 : ∀ᶠ n_b in atTop, SatisfiesTotalVarianceRate (P 1) X p₁ pHat C₂ β₂ n_b 1)
    {m : ℝ → ℕ} {f : ℝ} (hm : IsValidWindowSchedule m f (densityKL μ p₁ p₀))
    (hlai_lower : SatisfiesLaiLower P (trueLLR p₀ p₁ X) (densityKL μ p₁ p₀)) :
    ∃ r : ℝ → ℝ,
      Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∀ᶠ α in 𝓝[>] (0 : ℝ),
          waddENNReal P (obsFiltration X hX)
            (looCusumStoppingTime p₀ pHat X (m α) (looThreshold α (m α))) ≤
            ENNReal.ofReal ((|Real.log α| / densityKL μ p₁ p₀) * (1 + r α)) ∧
          wadd P (obsFiltration X hX)
            (looCusumStoppingTime p₀ pHat X (m α) (looThreshold α (m α))) ≤
            (|Real.log α| / densityKL μ p₁ p₀) * (1 + r α) :=
  lemma_delay hp₀_meas hp₁_meas hp₁_nn hsupp hX hind_P hpost_law hwin hpHat_pos
    hβ₁ hC₂ hβ₂ hlog_memLp hm1 hm2 hm (tendsto_looThreshold_div_abs_log hm) hlai_lower

end LemmaDelay

end Papers.arxiv_2211_00223
