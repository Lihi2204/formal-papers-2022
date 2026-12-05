module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. L. S. Prakasa Rao, "Remarks on some conditional generalized Borel-Cantelli lemmas",
arXiv:2211.15964 (2022-11-29), https://arxiv.org/abs/2211.15964.
Original paper copyright (c) 2022 B. L. S. Prakasa Rao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.BorelCantelli.Subsigma

import PaperLib.Probability.BorelCantelli.KochenStone

/-!
# Quantitative Conditional Borel–Cantelli Lemmas (Section 3)

Formalization of Section 3 of B. L. S. Prakasa Rao, "Remarks on some conditional generalized
Borel-Cantelli lemmas" (`arXiv:2211.15964`, 2022-11-29):

- Kochen–Stone / Yan limsup correlation inequality and Erdős–Rényi full-measure theorem for
  sequences indexed from `1`.
- Quantitative conditional first Borel–Cantelli lemma with random convergence rates `φ ℓ`
  (requiring only `mΩ`-measurability of `φ ℓ`, proved via `MeasureTheory.condEssInf`).
- Quantitative conditional second Borel–Cantelli exponential lower bounds (both the stronger tail
  form starting at index `n` and the stated prefix form starting at `1`) with random divergence
  rates `ψ N`, together with the deduction of the second conditional Borel–Cantelli lemma.
- Non-degenerate intended-domain witnesses on `Bool × (ℕ → Bool)` with `ℱ = comap Prod.fst`
  strictly between `⊥` and the product $\sigma$-algebra.

## Main declarations

- `Papers.arxiv_2211_15964.theorem_3_1`
- `Papers.arxiv_2211_15964.theorem_3_2`
- `Papers.arxiv_2211_15964.theorem_3_3`
- `Papers.arxiv_2211_15964.theorem_3_4_tail`
- `Papers.arxiv_2211_15964.theorem_3_4`
- `Papers.arxiv_2211_15964.second_cond_borel_cantelli_of_theorem_3_4`
- `Papers.arxiv_2211_15964.witness_theorem_3_3`
- `Papers.arxiv_2211_15964.witness_theorem_3_4`

## Source correspondence

- `main.tex` (`arXiv:2211.15964`, Section 3, lines 365–444):
  - Theorem 3.1 (lines 369–372): `theorem_3_1`.
  - Theorem 3.2 (lines 376–380): `theorem_3_2`.
  - Theorem 3.3 (lines 395–399): `theorem_3_3`.
  - Theorem 3.4 & proof tail bound (lines 407–411, 415, 438): `theorem_3_4_tail`, `theorem_3_4`.
  - Remarks (lines 435–443): `second_cond_borel_cantelli_of_theorem_3_4`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2211_15964

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, Finset.mem_range.mp hk⟩
  · intro _ _ _ _ h
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩

private lemma limsup_succ_eq {Ω : Type*} (A : ℕ → Set Ω) :
    limsup (fun k ↦ A (k + 1)) atTop = limsup A atTop := by
  ext ω
  simp only [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨k, _, hmem⟩ := h N
    exact ⟨k + 1, by omega, hmem⟩
  · intro h N
    obtain ⟨k, hk, hmem⟩ := h (N + 1)
    exact ⟨k - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- Kochen–Stone / Yan limsup correlation inequality for a sequence of measurable events indexed
from `1` with divergent sum of probabilities `(∑' n : ℕ, P (A (n + 1))) = ∞`. -/
theorem theorem_3_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (hdiv : (∑' n : ℕ, P (A (n + 1))) = ∞) :
    limsup (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, P.real (A k)) ^ 2 /
      ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, P.real (A i ∩ A k)) atTop ≤
      P.real (limsup A atTop) := by
  let E : ℕ → Set Ω := fun k ↦ A (k + 1)
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦ hA (k + 1) (Nat.le_add_left 1 k)
  have h_ks := limsup_prefixCorrelationRatio_le_measureReal_limsup_of_tsum_eq_top hE hdiv
  have h_eq : (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, P.real (A k)) ^ 2 /
      ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, P.real (A i ∩ A k)) =
      prefixCorrelationRatio P E := by
    ext n
    rw [prefixCorrelationRatio_def]
    simp_rw [sum_Icc_one_eq_sum_range]
    rfl
  rwa [h_eq, ← limsup_succ_eq A]

/-- Erdős–Rényi full-measure theorem: if `(∑' n : ℕ, P (A (n + 1))) = ∞` and the ratio of the
pair-correlation sum to the squared first-moment sum has limsup `1`, then
`P (limsup A atTop) = 1`. -/
theorem theorem_3_2 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (hdiv : (∑' n : ℕ, P (A (n + 1))) = ∞)
    (hlim : limsup (fun n : ℕ ↦
      (∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, P.real (A i ∩ A k)) /
        (∑ k ∈ Finset.Icc 1 n, P.real (A k)) ^ 2) atTop = 1) :
    P (limsup A atTop) = 1 := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, P.real (A k)
  let V : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, P.real (A i ∩ A k)
  let R : ℕ → ℝ := fun n ↦ V n / S n ^ 2
  have hnot : ¬ Summable (fun n ↦ P.real (A (n + 1))) :=
    (tsum_measure_eq_top_iff_not_summable_measureReal (fun n ↦ A (n + 1))).mp hdiv
  have hS_top : Tendsto S atTop atTop := by
    have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hnot
    simpa only [S, sum_Icc_one_eq_sum_range] using ht
  have hS_sq_le_V : ∀ n, S n ^ 2 ≤ V n := fun n ↦ by
    have hce := sq_sum_measureReal_le_measureReal_biUnion_mul P (Finset.Icc 1 n) A
      fun k hk ↦ hA k (Finset.mem_Icc.mp hk).1
    have hV_nn : 0 ≤ V n := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      measureReal_nonneg
    exact hce.trans (mul_le_of_le_one_left hV_nn measureReal_le_one)
  have hR_ge_one : ∀ᶠ n in atTop, 1 ≤ R n := by
    filter_upwards [hS_top.eventually_gt_atTop 0] with n hSn_pos
    exact (one_le_div (sq_pos_of_pos hSn_pos)).mpr (hS_sq_le_V n)
  let T : Set ℝ := {a : ℝ | ∀ᶠ n in atTop, R n ≤ a}
  have hT_bdd : BddBelow T := ⟨1, fun a ha ↦ by
    obtain ⟨n, hn1, hna⟩ := (hR_ge_one.and ha).exists
    exact hn1.trans hna⟩
  have hT_ne : T.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h0 : limsup R atTop = 0 := by
      change sInf T = 0
      rw [h_empty, Real.sInf_empty]
    have h1 : limsup R atTop = 1 := hlim
    linarith
  have hR_tendsto : Tendsto R atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · exact hR_ge_one.mono fun _ h1 ↦ hb.trans_le h1
    · have hinf : sInf T < b := by
        change limsup R atTop < b
        linarith [hlim]
      obtain ⟨a, haT, hab⟩ := (csInf_lt_iff hT_bdd hT_ne).mp hinf
      exact haT.mono fun _ hRa ↦ hRa.trans_lt hab
  have hQ_tendsto : Tendsto (fun n ↦ S n ^ 2 / V n) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n ↦ (R n)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hR_tendsto.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [hS_top.eventually_gt_atTop 0] with n hSn_pos
    have hV_pos : 0 < V n := (sq_pos_of_pos hSn_pos).trans_le (hS_sq_le_V n)
    simp only [R, inv_div]
  have hQ_lim : limsup (fun n ↦ S n ^ 2 / V n) atTop = 1 := hQ_tendsto.limsup_eq
  have h_le : 1 ≤ P.real (limsup A atTop) := hQ_lim ▸ theorem_3_1 hA hdiv
  have h_eq1 : P.real (limsup A atTop) = 1 := le_antisymm measureReal_le_one h_le
  rw [← ofReal_measureReal (h := measure_ne_top P _), h_eq1, ENNReal.ofReal_one]

private lemma condSetProb_inter_eq_indicator_ae {Ω : Type*} {ℱ : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {S E : Set Ω}
    (hS : MeasurableSet[ℱ] S) (hE : MeasurableSet E) :
    condSetProb ℱ P (S ∩ E) =ᵐ[P] S.indicator (condSetProb ℱ P E) := by
  rw [condSetProb_def, ← Set.indicator_indicator]
  exact condExp_indicator ((integrable_const (1 : ℝ)).indicator hE) hS

private lemma measurableSet_exists_Icc {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) {f : Ω → ℕ} (hf : Measurable f) (k : ℕ) :
    MeasurableSet {ω' | ∃ i ∈ Finset.Icc k (f ω'), ω' ∈ A i} := by
  rw [show {ω' | ∃ i ∈ Finset.Icc k (f ω'), ω' ∈ A i} =
      ⋃ i : ℕ, (if k ≤ i then f ⁻¹' Set.Ici i ∩ A i else ∅) by
    ext ω'
    simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_iUnion]
    constructor
    · rintro ⟨i, ⟨hki, hif⟩, ha⟩
      exact ⟨i, by simp [hki, hif, ha]⟩
    · rintro ⟨i, hi⟩
      by_cases hki : k ≤ i
      · simp only [hki, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici] at hi
        exact ⟨i, ⟨hki, hi.1⟩, hi.2⟩
      · simp [hki] at hi]
  refine MeasurableSet.iUnion fun i ↦ ?_
  split_ifs
  · exact (hf measurableSet_Ici).inter (hA i)
  · exact MeasurableSet.empty

/-- Quantitative conditional first Borel–Cantelli lemma with a random convergence rate `φ` that
need only be `mΩ`-measurable (not necessarily `ℱ`-measurable). -/
theorem theorem_3_3 {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) {φ : ℕ → Ω → ℕ} (hφ : ∀ ℓ, Measurable (φ ℓ))
    (hsum : ∀ ℓ : ℕ, ∀ᵐ ω ∂P, ∀ m > φ ℓ ω,
      ∑ i ∈ Finset.Icc (φ ℓ ω) m, condSetProb ℱ P (A i) ω ≤ (2 : ℝ)⁻¹ ^ ℓ)
    (ℓ m : ℕ) :
    ∀ᵐ ω ∂P, φ ℓ ω < m →
      condSetProb ℱ P {ω' | ∃ i ∈ Finset.Icc (φ ℓ ω') m, ω' ∈ A i} ω ≤ (2 : ℝ)⁻¹ ^ ℓ := by
  let φhat : Ω → ℕ := condEssInf ℱ P (φ ℓ)
  have hφhat_m : Measurable[ℱ] φhat := measurable_condEssInf ℱ P (φ ℓ)
  have hφhat_le : ∀ᵐ ω ∂P, φhat ω ≤ φ ℓ ω := condEssInf_le_ae (μ := P) hℱ (hφ ℓ)
  let Q : ℕ → Ω → Prop := fun k ω ↦
    ∀ m' > k, ∑ i ∈ Finset.Icc k m', condSetProb ℱ P (A i) ω ≤ (2 : ℝ)⁻¹ ^ ℓ
  have hQm : ∀ k : ℕ, MeasurableSet[ℱ] {ω | Q k ω} := fun k ↦ by
    rw [show {ω | Q k ω} = ⋂ m' : ℕ, ⋂ (_ : k < m'),
        {ω | ∑ i ∈ Finset.Icc k m', condSetProb ℱ P (A i) ω ≤ (2 : ℝ)⁻¹ ^ ℓ} by
      ext ω; simp [Q]]
    refine MeasurableSet.iInter fun m' ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hsm : StronglyMeasurable[ℱ] (∑ i ∈ Finset.Icc k m', condSetProb ℱ P (A i)) :=
      Finset.stronglyMeasurable_sum _ fun i _ ↦ stronglyMeasurable_condSetProb ℱ P (A i)
    have hg : Measurable[ℱ] (fun ω ↦ ∑ i ∈ Finset.Icc k m', condSetProb ℱ P (A i) ω) := by
      rw [show (fun ω ↦ ∑ i ∈ Finset.Icc k m', condSetProb ℱ P (A i) ω) =
          ∑ i ∈ Finset.Icc k m', condSetProb ℱ P (A i) from by ext ω; simp]
      exact hsm.measurable
    exact hg measurableSet_Iic
  have hQ_ae : ∀ᵐ ω ∂P, Q (φhat ω) ω := ae_forall_condEssInf_of_ae hℱ (hφ ℓ) hQm (hsum ℓ)
  let E : Set Ω := {ω' | ∃ i ∈ Finset.Icc (φ ℓ ω') m, ω' ∈ A i}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ i ∈ Finset.range (m + 1), ({ω' | φ ℓ ω' ≤ i} ∩ A i) by
      ext ω'
      simp only [E, Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_iUnion, Finset.mem_range,
        Set.mem_inter_iff]
      exact ⟨fun ⟨i, ⟨h1, h2⟩, ha⟩ ↦ ⟨i, Nat.lt_succ_of_le h2, h1, ha⟩,
        fun ⟨i, hi, h1, ha⟩ ↦ ⟨i, ⟨h1, Nat.lt_succ_iff.mp hi⟩, ha⟩⟩]
    exact Finset.measurableSet_biUnion _ fun i _ ↦
      (hφ ℓ measurableSet_Iic).inter (hA i)
  have hk_bd : ∀ k : ℕ, k < m → ∀ᵐ ω ∂P, φhat ω = k →
      condSetProb ℱ P E ω ≤ ∑ i ∈ Finset.Icc k m, condSetProb ℱ P (A i) ω := fun k _ ↦ by
    let Sk : Set Ω := {ω | φhat ω = k}
    have hSk_F : MeasurableSet[ℱ] Sk := hφhat_m (measurableSet_singleton k)
    let Fk : Set Ω := ⋃ i ∈ Finset.Icc k m, A i
    have hFk_m : MeasurableSet Fk := Finset.measurableSet_biUnion _ fun i _ ↦ hA i
    have hsub : ∀ᵐ ω' ∂P, ω' ∈ Sk ∩ E → ω' ∈ Sk ∩ Fk :=
      hφhat_le.mono fun ω' hle ⟨hSk_mem, i, hi, ha⟩ ↦ by
        simp only [Sk, Set.mem_ofPred_eq] at hSk_mem
        rw [Finset.mem_Icc] at hi
        exact ⟨hSk_mem, Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, ha⟩⟩
    have hmono := condSetProb_mono_of_ae_subset ℱ P ((hℱ _ hSk_F).inter hE_meas)
      ((hℱ _ hSk_F).inter hFk_m) hsub
    have h1 := condSetProb_inter_eq_indicator_ae (P := P) hSk_F hE_meas
    have h2 := condSetProb_inter_eq_indicator_ae (P := P) hSk_F hFk_m
    have hsubadd := condSetProb_biUnion_le_ae ℱ P (Finset.Icc k m) fun i _ ↦ hA i
    filter_upwards [hmono, h1, h2, hsubadd] with ω hmω h1ω h2ω hsω hωk
    have hmem : ω ∈ Sk := hωk
    rw [h1ω, h2ω, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at hmω
    simp only [Finset.sum_apply] at hsω
    exact hmω.trans hsω
  have hall_bd : ∀ᵐ ω ∂P, ∀ k : ℕ, k < m → φhat ω = k →
      condSetProb ℱ P E ω ≤ ∑ i ∈ Finset.Icc k m, condSetProb ℱ P (A i) ω := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k < m
    · exact (hk_bd k hk).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ hkm ↦ absurd hkm hk
  filter_upwards [hφhat_le, hQ_ae, hall_bd] with ω hle hQ hbd hlt
  have hkm : φhat ω < m := hle.trans_lt hlt
  exact (hbd (φhat ω) hkm rfl).trans (hQ m hkm)

private lemma condSetProb_Icc_tail_le_one_ae {Ω : Type*} (ℱ : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, condSetProb ℱ P (A i) ω ≤ 1 :=
  ae_all_iff.mpr fun i ↦ condSetProb_le_one_ae ℱ P (A i)

/-- Stronger tail version of the quantitative conditional second Borel–Cantelli lemma: for
conditionally independent events `{A_n, n ≥ 1}` with divergence rate `ψ`,
`P (⋃_{i=n}^{ψ(n+N-1)} A_i | ℱ) ≥ 1 - exp (-N)` almost surely for all `n, N ≥ 1`. -/
theorem theorem_3_4_tail {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (h_ind : IsCondIndepEventFamily ℱ P (fun k ↦ A (k + 1)))
    {ψ : ℕ → Ω → ℕ} (hψ_meas : ∀ N, Measurable (ψ N))
    (hψ : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N ω), condSetProb ℱ P (A i) ω)
    {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, 1 - Real.exp (-(N : ℝ)) ≤
      condSetProb ℱ P {ω' | ∃ i ∈ Finset.Icc n (ψ (n + N - 1) ω'), ω' ∈ A i} ω := by
  let M : ℕ := n + N - 1
  have hM1 : 1 ≤ M := by omega
  let ψhat : Ω → ℕ := condEssInf ℱ P (ψ M)
  have hψhat_m : Measurable[ℱ] ψhat := measurable_condEssInf ℱ P (ψ M)
  have hψhat_le : ∀ᵐ ω ∂P, ψhat ω ≤ ψ M ω := condEssInf_le_ae (μ := P) hℱ (hψ_meas M)
  let Q : ℕ → Ω → Prop := fun k ω ↦
    (M : ℝ) ≤ ∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i) ω
  have hQm : ∀ k : ℕ, MeasurableSet[ℱ] {ω | Q k ω} := fun k ↦ by
    have hsm : StronglyMeasurable[ℱ] (∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i)) :=
      Finset.stronglyMeasurable_sum _ fun i _ ↦ stronglyMeasurable_condSetProb ℱ P (A i)
    have hg : Measurable[ℱ] (fun ω ↦ ∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i) ω) := by
      rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i) ω) =
          ∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i) from by ext ω; simp]
      exact hsm.measurable
    exact hg measurableSet_Ici
  have hQ_ae : ∀ᵐ ω ∂P, Q (ψhat ω) ω :=
    ae_forall_condEssInf_of_ae hℱ (hψ_meas M) hQm (hψ M hM1)
  let Ehat : Set Ω := {ω' | ∃ i ∈ Finset.Icc n (ψhat ω'), ω' ∈ A i}
  let E : Set Ω := {ω' | ∃ i ∈ Finset.Icc n (ψ M ω'), ω' ∈ A i}
  have hEhat_m : MeasurableSet Ehat := measurableSet_exists_Icc hA (hψhat_m.mono hℱ le_rfl) n
  have hE_m : MeasurableSet E := measurableSet_exists_Icc hA (hψ_meas M) n
  have h_mono : condSetProb ℱ P Ehat ≤ᵐ[P] condSetProb ℱ P E :=
    condSetProb_mono_of_ae_subset ℱ P hEhat_m hE_m
      (hψhat_le.mono fun ω' hle ⟨i, hi, ha⟩ ↦ by
        rw [Finset.mem_Icc] at hi
        exact ⟨i, Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hle⟩, ha⟩)
  have hk_exp : ∀ k : ℕ, ∀ᵐ ω ∂P,
      1 - Real.exp (-∑ i ∈ Finset.Icc n k, condSetProb ℱ P (A i) ω) ≤
        condSetProb ℱ P (⋃ i ∈ Finset.Icc n k, A i) ω := fun k ↦ by
    let s : Finset ℕ := Finset.Ico (n - 1) k
    have hs_exp := one_sub_exp_neg_le_condSetProb_biUnion_ae hℱ h_ind s fun j _ ↦ hA (j + 1)
    have hsum_eq : ∀ ω, ∑ j ∈ s, condSetProb ℱ P (A (j + 1)) ω =
        ∑ i ∈ Finset.Icc n k, condSetProb ℱ P (A i) ω := fun ω ↦ by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ h; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    have hunion_eq : (⋃ j ∈ s, A (j + 1)) = ⋃ i ∈ Finset.Icc n k, A i := by
      ext ω'
      simp only [Set.mem_iUnion, Finset.mem_Ico, Finset.mem_Icc, s]
      exact ⟨fun ⟨j, ⟨h1, h2⟩, ha⟩ ↦ ⟨j + 1, ⟨by omega, by omega⟩, ha⟩,
        fun ⟨i, ⟨h1, h2⟩, ha⟩ ↦ ⟨i - 1, ⟨by omega, by omega⟩, by
          rwa [Nat.sub_add_cancel (by omega)]⟩⟩
    simpa only [hsum_eq, hunion_eq] using hs_exp
  have hk_ind : ∀ k : ℕ, ∀ᵐ ω ∂P, ψhat ω = k →
      condSetProb ℱ P (⋃ i ∈ Finset.Icc n k, A i) ω = condSetProb ℱ P Ehat ω := fun k ↦ by
    let Sk : Set Ω := {ω | ψhat ω = k}
    have hSk_F : MeasurableSet[ℱ] Sk := hψhat_m (measurableSet_singleton k)
    let Uk : Set Ω := ⋃ i ∈ Finset.Icc n k, A i
    have hUk_m : MeasurableSet Uk := Finset.measurableSet_biUnion _ fun i _ ↦ hA i
    have hset_eq : Sk ∩ Ehat = Sk ∩ Uk := by
      ext ω'
      simp only [Sk, Ehat, Uk, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨hk, i, hi, ha⟩ ↦ ⟨hk, i, hk ▸ hi, ha⟩,
        fun ⟨hk, i, hi, ha⟩ ↦ ⟨hk, i, hk.symm ▸ hi, ha⟩⟩
    have h1 := condSetProb_inter_eq_indicator_ae (P := P) hSk_F hEhat_m
    have h2 := condSetProb_inter_eq_indicator_ae (P := P) hSk_F hUk_m
    rw [hset_eq] at h1
    filter_upwards [h1, h2] with ω h1ω h2ω hωk
    have hmem : ω ∈ Sk := hωk
    rw [Set.indicator_of_mem hmem] at h1ω h2ω
    exact h2ω.symm.trans h1ω
  filter_upwards [hQ_ae, condSetProb_Icc_tail_le_one_ae ℱ P A, h_mono,
    ae_all_iff.mpr hk_exp, ae_all_iff.mpr hk_ind] with ω hQ hle1 hmω hexp hind
  have hM_le_sum : (M : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψhat ω), condSetProb ℱ P (A i) ω := hQ
  have hsum_le_k : ∑ i ∈ Finset.Icc 1 (ψhat ω), condSetProb ℱ P (A i) ω ≤ (ψhat ω : ℝ) := by
    calc ∑ i ∈ Finset.Icc 1 (ψhat ω), condSetProb ℱ P (A i) ω
        ≤ ∑ _ ∈ Finset.Icc 1 (ψhat ω), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle1 i
      _ = ((Finset.Icc 1 (ψhat ω)).card : ℝ) := by simp
      _ = (ψhat ω : ℝ) := by simp [Nat.card_Icc]
  have hM_le_k : M ≤ ψhat ω := Nat.cast_le.mp (hM_le_sum.trans hsum_le_k)
  have hnk : n ≤ ψhat ω := by omega
  have hsplit : Finset.Icc 1 (ψhat ω) = Finset.Ico 1 n ∪ Finset.Icc n (ψhat ω) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 1 n) (Finset.Icc n (ψhat ω)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2; omega
  have hsum_split : ∑ i ∈ Finset.Icc 1 (ψhat ω), condSetProb ℱ P (A i) ω =
      (∑ i ∈ Finset.Ico 1 n, condSetProb ℱ P (A i) ω) +
        ∑ i ∈ Finset.Icc n (ψhat ω), condSetProb ℱ P (A i) ω := by
    rw [hsplit, Finset.sum_union hdisj]
  have hhead_le : ∑ i ∈ Finset.Ico 1 n, condSetProb ℱ P (A i) ω ≤ ((n - 1 : ℕ) : ℝ) := by
    calc ∑ i ∈ Finset.Ico 1 n, condSetProb ℱ P (A i) ω
        ≤ ∑ _ ∈ Finset.Ico 1 n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle1 i
      _ = ((n - 1 : ℕ) : ℝ) := by simp [Nat.card_Ico]
  have hM_cast : (M : ℝ) = ((n - 1 : ℕ) : ℝ) + (N : ℝ) := by
    have hMeq : M = (n - 1) + N := by omega
    rw [hMeq, Nat.cast_add]
  have hN_le_tail : (N : ℝ) ≤ ∑ i ∈ Finset.Icc n (ψhat ω), condSetProb ℱ P (A i) ω := by
    linarith
  have hexp_le : 1 - Real.exp (-(N : ℝ)) ≤
      1 - Real.exp (-∑ i ∈ Finset.Icc n (ψhat ω), condSetProb ℱ P (A i) ω) := by
    have hneg : -∑ i ∈ Finset.Icc n (ψhat ω), condSetProb ℱ P (A i) ω ≤ -(N : ℝ) := by linarith
    linarith [Real.exp_le_exp.mpr hneg]
  exact hexp_le.trans ((hexp (ψhat ω)).trans ((hind (ψhat ω) rfl).symm ▸ hmω))

/-- Quantitative conditional second Borel–Cantelli lemma: for conditionally independent events
`{A_n, n ≥ 1}` with divergence rate `ψ`, `P (⋃_{i=1}^{ψ(n+N-1)} A_i | ℱ) ≥ 1 - exp (-N)`
almost surely for all `n, N ≥ 1`. -/
theorem theorem_3_4 {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (h_ind : IsCondIndepEventFamily ℱ P (fun k ↦ A (k + 1)))
    {ψ : ℕ → Ω → ℕ} (hψ_meas : ∀ N, Measurable (ψ N))
    (hψ : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N ω), condSetProb ℱ P (A i) ω)
    {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, 1 - Real.exp (-(N : ℝ)) ≤
      condSetProb ℱ P {ω' | ∃ i ∈ Finset.Icc 1 (ψ (n + N - 1) ω'), ω' ∈ A i} ω := by
  let Et : Set Ω := {ω' | ∃ i ∈ Finset.Icc n (ψ (n + N - 1) ω'), ω' ∈ A i}
  let E1 : Set Ω := {ω' | ∃ i ∈ Finset.Icc 1 (ψ (n + N - 1) ω'), ω' ∈ A i}
  have hEt_m : MeasurableSet Et := measurableSet_exists_Icc hA (hψ_meas _) n
  have hE1_m : MeasurableSet E1 := measurableSet_exists_Icc hA (hψ_meas _) 1
  have hsub : Et ⊆ E1 := fun ω' ⟨i, hi, ha⟩ ↦ by
    rw [Finset.mem_Icc] at hi
    exact ⟨i, Finset.mem_Icc.mpr ⟨hn.trans hi.1, hi.2⟩, ha⟩
  filter_upwards [theorem_3_4_tail hℱ hA h_ind hψ_meas hψ hn hN,
    condSetProb_mono_ae ℱ P hEt_m hE1_m hsub] with ω htail hmono
  exact htail.trans hmono

/-- Deduction of the second conditional Borel–Cantelli lemma
`condSetProb ℱ P (limsup A atTop) =ᵐ[P] 1` from `theorem_3_4_tail` whenever `{A_n}` are
conditionally independent given `ℱ` and `∑_{i=1}^N P(A_i | ℱ) → ∞` almost surely. -/
theorem second_cond_borel_cantelli_of_theorem_3_4 {Ω : Type*} {ℱ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (h_ind : IsCondIndepEventFamily ℱ P A)
    (hdiv : ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N, condSetProb ℱ P (A i) ω) atTop atTop) :
    condSetProb ℱ P (limsup A atTop) =ᵐ[P] 1 := by
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i) ω
  let ψ : ℕ → Ω → ℕ := fun N ω ↦ sInf {k : ℕ | (N : ℝ) ≤ S k ω}
  have hS_meas : ∀ k, Measurable (S k) := fun k ↦ by
    have hsm : StronglyMeasurable[ℱ] (∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i)) :=
      Finset.stronglyMeasurable_sum (Finset.Icc 1 k)
        fun i _ ↦ stronglyMeasurable_condSetProb ℱ P (A i)
    rw [show S k = ∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i) from by ext ω; simp [S]]
    exact (hsm.mono hℱ).measurable
  have hψ_meas : ∀ N, Measurable (ψ N) := fun N ↦ by
    classical
    let B : ℕ → Set Ω := fun k ↦ {ω | (N : ℝ) ≤ S k ω}
    have hB : ∀ k, MeasurableSet (B k) := fun k ↦ hS_meas k measurableSet_Ici
    intro s _
    rw [show ψ N ⁻¹' s = ⋃ n ∈ s, ψ N ⁻¹' {n} by ext ω; simp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
    cases n with
    | zero =>
      rw [show ψ N ⁻¹' {0} = B 0 ∪ ⋂ k : ℕ, (B k)ᶜ by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ψ, Nat.sInf_eq_zero,
          Set.mem_union, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, B]
        exact or_congr Iff.rfl Set.eq_empty_iff_forall_notMem]
      exact (hB 0).union (MeasurableSet.iInter fun k ↦ (hB k).compl)
    | succ n =>
      rw [show ψ N ⁻¹' {n + 1} = B (n + 1) ∩ ⋂ k ∈ Finset.range (n + 1), (B k)ᶜ by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ψ, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, B]
        refine ⟨fun h ↦ ⟨?_, fun k hk ↦ Nat.notMem_of_lt_sInf (h.symm ▸ hk)⟩, fun ⟨hn, hlt⟩ ↦
          le_antisymm (Nat.sInf_le hn) (not_lt.mp fun hlt2 ↦ hlt _ hlt2 (Nat.sInf_mem (s :=
            {k | (N : ℝ) ≤ S k ω}) ⟨n + 1, hn⟩))⟩
        have hmem := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h)
        rwa [h] at hmem]
      exact (hB (n + 1)).inter (Finset.measurableSet_biInter _ fun k _ ↦ (hB k).compl)
  have hψ : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N ω), condSetProb ℱ P (A i) ω :=
    fun N _ ↦ hdiv.mono fun ω hω_div ↦ by
      have hne : ({k : ℕ | (N : ℝ) ≤ S k ω}).Nonempty :=
        (hω_div.eventually_ge_atTop (N : ℝ)).exists
      exact Nat.sInf_mem hne
  have h_ind_succ : IsCondIndepEventFamily ℱ P (fun k ↦ A (k + 1)) :=
    h_ind.comp_injective Nat.succ_injective
  let T : ℕ → Set Ω := fun n ↦ ⋃ i ≥ n, A i
  have hT_meas : ∀ n, MeasurableSet (T n) := fun n ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hA i
  have hT_ge : ∀ n : ℕ, 1 ≤ n → condSetProb ℱ P (T n) =ᵐ[P] 1 := fun n hn ↦ by
    have h_N : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P, 1 - Real.exp (-(N : ℝ)) ≤ condSetProb ℱ P (T n) ω :=
      fun N hN ↦ by
        let E : Set Ω := {ω' | ∃ i ∈ Finset.Icc n (ψ (n + N - 1) ω'), ω' ∈ A i}
        have hE_m : MeasurableSet E := measurableSet_exists_Icc hA (hψ_meas _) n
        have hsub : E ⊆ T n := fun ω' ⟨i, hi, ha⟩ ↦
          Set.mem_iUnion₂.mpr ⟨i, (Finset.mem_Icc.mp hi).1, ha⟩
        filter_upwards [theorem_3_4_tail hℱ hA h_ind_succ hψ_meas hψ hn hN,
          condSetProb_mono_ae ℱ P hE_m (hT_meas n) hsub] with ω h1 h2
        exact h1.trans h2
    have hexp_lim : Tendsto (fun N : ℕ ↦ 1 - Real.exp (-(N : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ h_N (N + 1) (Nat.le_add_left 1 N),
      condSetProb_le_one_ae ℱ P (T n)] with ω hN_bd hle1
    have hge1 : 1 ≤ condSetProb ℱ P (T n) ω := by
      have hexp_lim' : Tendsto (fun N : ℕ ↦ 1 - Real.exp (-((N + 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
        hexp_lim.comp (tendsto_add_atTop_nat 1)
      exact le_of_tendsto hexp_lim' (Eventually.of_forall hN_bd)
    exact le_antisymm hle1 hge1
  have hT_lim := ae_tendsto_condSetProb_iInter_of_antitone P hℱ hT_meas
    fun _ _ hmn ↦ Set.iUnion₂_mono' fun k hk ↦ ⟨k, hmn.trans hk, Subset.rfl⟩
  rw [show (⋂ n, T n) = limsup A atTop by rw [limsup_eq_iInf_iSup_of_nat]; rfl] at hT_lim
  filter_upwards [hT_lim, ae_all_iff.mpr fun n ↦ hT_ge (n + 1) (Nat.le_add_left 1 n)]
    with ω hlim h1
  have hlim1 : Tendsto (fun n ↦ condSetProb ℱ P (T (n + 1)) ω) atTop
      (𝓝 (condSetProb ℱ P (limsup A atTop) ω)) := hlim.comp (tendsto_add_atTop_nat 1)
  have hc1 : Tendsto (fun n ↦ condSetProb ℱ P (T (n + 1)) ω) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (h1 n).symm
  exact tendsto_nhds_unique hlim1 hc1

section Witnesses

private lemma prod_bernoulli_strict_subsigma :
    ⊥ < MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance ∧
      MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
        Prod.instMeasurableSpace := by
  refine ⟨lt_of_le_of_ne bot_le fun hbot ↦ ?_, lt_of_le_of_ne measurable_fst.comap_le fun htop ↦ ?_⟩
  · have hS : MeasurableSet[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
        inferInstance] (Prod.fst ⁻¹' ({true} : Set Bool)) :=
      ⟨{true}, measurableSet_singleton true, rfl⟩
    rw [← hbot] at hS
    rcases MeasurableSpace.measurableSet_bot_iff.mp hS with h0 | h1
    · have ht : (true, fun _ : ℕ ↦ true) ∈ Prod.fst ⁻¹' ({true} : Set Bool) := rfl
      rw [h0] at ht
      exact ht
    · have hf : (false, fun _ : ℕ ↦ true) ∈ (Set.univ : Set (Bool × (ℕ → Bool))) := Set.mem_univ _
      rw [← h1] at hf
      exact Bool.false_ne_true hf
  · let E : Set (Bool × (ℕ → Bool)) := ({true} : Set Bool) ×ˢ {x : ℕ → Bool | x 0 = true}
    have hE : MeasurableSet E := (measurableSet_singleton true).prod
      ((measurableSet_singleton true).preimage (measurable_pi_apply 0))
    rw [← htop] at hE
    rcases hE with ⟨B, _, hB⟩
    have ht1 : (true, fun _ : ℕ ↦ true) ∈ Prod.fst ⁻¹' B := by rw [hB]; simp [E]
    have ht2 : (true, fun _ : ℕ ↦ false) ∈ Prod.fst ⁻¹' B := ht1
    rw [hB] at ht2
    simp [E] at ht2

private lemma condSetProb_comap_fst_prod_bool {β : Type*} [MeasurableSpace β]
    (μ₁ : Measure Bool) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    (b : Bool) {T : Set β} (hT : MeasurableSet T) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      (({b} : Set Bool) ×ˢ T) =ᵐ[μ₁.prod μ₂] fun ω ↦ if ω.1 = b then μ₂.real T else 0 := by
  let instProd : MeasurableSpace (Bool × β) := Prod.instMeasurableSpace
  let m : MeasurableSpace (Bool × β) := MeasurableSpace.comap Prod.fst inferInstance
  let E : Set (Bool × β) := ({b} : Set Bool) ×ˢ T
  let g : Bool × β → ℝ := fun ω ↦ if ω.1 = b then μ₂.real T else 0
  have hE : @MeasurableSet (Bool × β) instProd E := (measurableSet_singleton b).prod hT
  have hm : m ≤ instProd := measurable_fst.comap_le
  have hg_sm : StronglyMeasurable[m] g := (Measurable.comp (f := Prod.fst)
    (g := fun x : Bool ↦ if x = b then μ₂.real T else 0) measurable_from_top
    (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_int : Integrable g (μ₁.prod μ₂) := Integrable.of_mem_Icc (min 0 (μ₂.real T))
    (max 0 (μ₂.real T)) (hg_sm.mono hm).aestronglyMeasurable.aemeasurable
    (ae_of_all _ fun ω ↦ by by_cases h : ω.1 = b <;> simp [g, h])
  rw [condSetProb_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hE)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hS with ⟨B, hB, rfl⟩
  have hg_ind : Set.indicator (B ×ˢ Set.univ) g =
      Set.indicator ((B ∩ {b}) ×ˢ Set.univ) (fun _ ↦ μ₂.real T) := by
    ext ω; dsimp only [Set.indicator, g]; split_ifs <;> simp_all
  have hlhs : ∫ ω in B ×ˢ Set.univ, g ω ∂μ₁.prod μ₂ = μ₁.real (B ∩ {b}) * μ₂.real T := by
    rw [← integral_indicator (hB.prod MeasurableSet.univ), hg_ind,
      integral_indicator ((hB.inter (measurableSet_singleton b)).prod MeasurableSet.univ),
      setIntegral_const, smul_eq_mul, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
  have hrhs : ∫ ω in B ×ˢ Set.univ, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂ =
      μ₁.real (B ∩ {b}) * μ₂.real T := by
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      show (B ×ˢ Set.univ) ∩ E = (B ∩ {b}) ×ˢ T by ext ω; simp [E, and_assoc, and_left_comm],
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change ∫ ω in Prod.fst ⁻¹' B, g ω ∂μ₁.prod μ₂ =
    ∫ ω in Prod.fst ⁻¹' B, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂
  rw [show (Prod.fst : Bool × β → Bool) ⁻¹' B = B ×ˢ Set.univ by ext ω; simp, hlhs, hrhs]

private lemma condSetProb_comap_fst_prod_bool_union {β : Type*} [MeasurableSpace β]
    (μ₁ : Measure Bool) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    {T₁ T₂ : Set β} (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      ((({true} : Set Bool) ×ˢ T₁) ∪ (({false} : Set Bool) ×ˢ T₂)) =ᵐ[μ₁.prod μ₂]
        fun ω ↦ if ω.1 then μ₂.real T₁ else μ₂.real T₂ := by
  have hE₁ : MeasurableSet (({true} : Set Bool) ×ˢ T₁) := (measurableSet_singleton true).prod hT₁
  have hE₂ : MeasurableSet (({false} : Set Bool) ×ˢ T₂) := (measurableSet_singleton false).prod hT₂
  have hdisj : Disjoint (({true} : Set Bool) ×ˢ T₁) (({false} : Set Bool) ×ˢ T₂) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp_all
  filter_upwards [condSetProb_add_ae (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
    hE₁ hE₂ hdisj, condSetProb_comap_fst_prod_bool μ₁ μ₂ true hT₁,
    condSetProb_comap_fst_prod_bool μ₁ μ₂ false hT₂] with ω hadd h1 h2
  simp only [Pi.add_apply] at hadd
  rw [hadd, h1, h2]
  cases h : ω.1 <;> simp

private lemma bernoulli_true_real (r : unitInterval) :
    (bernoulliMeasure true false r).real {true} = (r : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem r (measurableSet_singleton true)
    (Set.mem_singleton true) (by decide)

private lemma sum_Ico_inv_two_pow_le (a k : ℕ) :
    ∑ i ∈ Finset.Ico a (a + k), (2 : ℝ)⁻¹ ^ (i + 1) ≤ (2 : ℝ)⁻¹ ^ a := by
  have heq : ∑ i ∈ Finset.Ico a (a + k), (2 : ℝ)⁻¹ ^ (i + 1) =
      (2 : ℝ)⁻¹ ^ a * (1 - (2 : ℝ)⁻¹ ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : Finset.Ico a (a + (k + 1)) =
          insert (a + k) (Finset.Ico a (a + k)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : a + k ∉ Finset.Ico a (a + k) := by simp
      rw [hsub, Finset.sum_insert hnot, ih]
      ring
  rw [heq]
  have hle1 : 1 - (2 : ℝ)⁻¹ ^ k ≤ 1 := sub_le_self 1 (by positivity)
  exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (mul_one _)

private lemma not_measurable_comap_fst_of_diff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Bool × (ℕ → Bool) → α}
    (x y : ℕ → Bool) (b : Bool) (hneq : f (b, x) ≠ f (b, y)) :
    ¬ Measurable[MeasurableSpace.comap Prod.fst inferInstance] f := fun hf ↦ by
  let S : Set (Bool × (ℕ → Bool)) := f ⁻¹' {f (b, x)}
  have hS_F : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] S :=
    hf (measurableSet_singleton (f (b, x)))
  rcases hS_F with ⟨B, _, hB⟩
  have hx : (b, x) ∈ Prod.fst ⁻¹' B := by rw [hB]; exact rfl
  have hy : (b, y) ∈ Prod.fst ⁻¹' B := hx
  rw [hB] at hy
  exact hneq hy.symm

/-- Concrete non-degenerate witness on `Bool × (ℕ → Bool)` with `ℱ = comap Prod.fst`
satisfying `⊥ < ℱ < mΩ` and every hypothesis of `theorem_3_3`, with non-`ℱ`-measurable
rate functions `φ ℓ` and non-independent events `A n`. -/
theorem witness_theorem_3_3 :
    ∃ (P : Measure (Bool × (ℕ → Bool))) (_ : IsProbabilityMeasure P)
      (A : ℕ → Set (Bool × (ℕ → Bool))) (φ : ℕ → Bool × (ℕ → Bool) → ℕ),
      ⊥ < MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance ∧
      MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
        Prod.instMeasurableSpace ∧
      (∀ n, MeasurableSet (A n)) ∧
      (∀ ℓ, Measurable (φ ℓ)) ∧
      ¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (φ 0) ∧
      ¬ IndepSet (A 0) (A 1) P ∧
      (∀ ℓ : ℕ, ∀ᵐ ω ∂P, ∀ m > φ ℓ ω,
        ∑ i ∈ Finset.Icc (φ ℓ ω) m,
          condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) ω ≤ (2 : ℝ)⁻¹ ^ ℓ) ∧
      (∀ ℓ m : ℕ, ∀ᵐ ω ∂P, φ ℓ ω < m →
        condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P
          {ω' | ∃ i ∈ Finset.Icc (φ ℓ ω') m, ω' ∈ A i} ω ≤ (2 : ℝ)⁻¹ ^ ℓ) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let r : ℕ → unitInterval := fun n ↦ ⟨(2 : ℝ)⁻¹ ^ (n + 1), by positivity,
    pow_le_one₀ (by positivity) (by norm_num)⟩
  let μ_fst : Measure Bool := bernoulliMeasure true false p
  let μ_snd : Measure (ℕ → Bool) := Measure.infinitePi fun n ↦ bernoulliMeasure true false (r n)
  let P : Measure (Bool × (ℕ → Bool)) := μ_fst.prod μ_snd
  let A : ℕ → Set (Bool × (ℕ → Bool)) := fun n ↦ ({true} : Set Bool) ×ˢ {x : ℕ → Bool | x n = true}
  let φ : ℕ → Bool × (ℕ → Bool) → ℕ :=
    fun ℓ ω ↦ (if ω.1 then ℓ + 1 else 1) + (if ω.2 0 then 0 else 1)
  have hℱ : MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance ≤
      Prod.instMeasurableSpace := measurable_fst.comap_le
  have h_em : ∀ n, MeasurableSet ({x : ℕ → Bool | x n = true}) := fun n ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply n)
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦ (measurableSet_singleton true).prod (h_em n)
  have hφ : ∀ ℓ, Measurable (φ ℓ) := fun ℓ ↦
    (Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const
      measurable_const).add (Measurable.ite (measurable_snd (h_em 0)) measurable_const
      measurable_const)
  have hnot_meas :
      ¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (φ 0) :=
    not_measurable_comap_fst_of_diff (fun _ ↦ true) (fun _ ↦ false) true (by simp [φ])
  have h_snd_eval : ∀ n, μ_snd.real {x : ℕ → Bool | x n = true} = (2 : ℝ)⁻¹ ^ (n + 1) := fun n ↦ by
    have hset : {x : ℕ → Bool | x n = true} =
        Set.pi (({n} : Finset ℕ) : Set ℕ) fun _ ↦ ({true} : Set Bool) := by
      ext x; simp
    rw [hset, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true]
    simp only [Finset.prod_singleton, ← measureReal_def, bernoulli_true_real]
    rfl
  have h_snd_01 : μ_snd.real ({x : ℕ → Bool | x 0 = true} ∩ {x : ℕ → Bool | x 1 = true}) =
      1 / 8 := by
    have hset : ({x : ℕ → Bool | x 0 = true} ∩ {x : ℕ → Bool | x 1 = true}) =
        Set.pi (({0, 1} : Finset ℕ) : Set ℕ) fun _ ↦ ({true} : Set Bool) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h0, h1⟩ i hi ↦ by rcases hi with rfl | rfl <;> assumption,
        fun h ↦ ⟨h 0 (by simp), h 1 (by simp)⟩⟩
    rw [hset, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true,
      Finset.prod_pair (by decide), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      bernoulli_true_real, bernoulli_true_real]
    norm_num [r]
  have h_not_ind : ¬ IndepSet (A 0) (A 1) P := fun hind ↦ by
    have hre := congrArg ENNReal.toReal ((IndepSet_iff _ _ P).mp hind (A 0) (A 1)
      (MeasurableSpace.measurableSet_generateFrom rfl)
      (MeasurableSpace.measurableSet_generateFrom rfl))
    have h01 : A 0 ∩ A 1 = ({true} : Set Bool) ×ˢ
        ({x : ℕ → Bool | x 0 = true} ∩ {x : ℕ → Bool | x 1 = true}) := by
      ext ω; simp [A]; tauto
    have hpr : ∀ T : Set (ℕ → Bool),
        P.real (({true} : Set Bool) ×ˢ T) = (1 / 2 : ℝ) * μ_snd.real T := fun T ↦ by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, bernoulli_true_real]
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      h01, hpr, h_snd_01, hpr, h_snd_eval 0, hpr, h_snd_eval 1] at hre
    norm_num at hre
  have hce : ∀ i, condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) =ᵐ[P]
      fun ω ↦ if ω.1 then (2 : ℝ)⁻¹ ^ (i + 1) else 0 := fun i ↦ by
    filter_upwards [condSetProb_comap_fst_prod_bool μ_fst μ_snd true (h_em i)] with ω hω
    simpa [h_snd_eval i] using hω
  have hsum : ∀ ℓ : ℕ, ∀ᵐ ω ∂P, ∀ m > φ ℓ ω,
      ∑ i ∈ Finset.Icc (φ ℓ ω) m,
        condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) ω ≤ (2 : ℝ)⁻¹ ^ ℓ :=
    fun ℓ ↦ by
      filter_upwards [ae_all_iff.mpr hce] with ω hω m _
      rw [Finset.sum_congr rfl fun i _ ↦ hω i]
      by_cases hb : ω.1
      · simp only [hb, ↓reduceIte]
        have hφ_ge : ℓ + 1 ≤ φ ℓ ω := by simp [φ, hb]
        have hsub : Finset.Icc (φ ℓ ω) m ⊆ Finset.Ico (ℓ + 1) (ℓ + 1 + (m + 1)) := fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; exact Finset.mem_Ico.mpr ⟨hφ_ge.trans hi.1, by omega⟩
        calc ∑ i ∈ Finset.Icc (φ ℓ ω) m, (2 : ℝ)⁻¹ ^ (i + 1)
            ≤ ∑ i ∈ Finset.Ico (ℓ + 1) (ℓ + 1 + (m + 1)), (2 : ℝ)⁻¹ ^ (i + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ ≤ (2 : ℝ)⁻¹ ^ (ℓ + 1) := sum_Ico_inv_two_pow_le (ℓ + 1) (m + 1)
          _ ≤ (2 : ℝ)⁻¹ ^ ℓ := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ ℓ)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]; positivity
  refine ⟨P, inferInstance, A, φ, prod_bernoulli_strict_subsigma.1,
    prod_bernoulli_strict_subsigma.2, hA, hφ, hnot_meas, h_not_ind, hsum,
    fun ℓ m ↦ theorem_3_3 hℱ hA hφ hsum ℓ m⟩

/-- Concrete non-degenerate witness on `Bool × (ℕ → Bool)` with `ℱ = comap Prod.fst`
satisfying `⊥ < ℱ < mΩ` and every hypothesis of `theorem_3_4_tail`, `theorem_3_4`, and
`second_cond_borel_cantelli_of_theorem_3_4`, with non-`ℱ`-measurable rate functions `ψ N` and
conditionally independent yet unconditionally dependent events `A n`. -/
theorem witness_theorem_3_4 :
    ∃ (P : Measure (Bool × (ℕ → Bool))) (_ : IsProbabilityMeasure P)
      (A : ℕ → Set (Bool × (ℕ → Bool))) (ψ : ℕ → Bool × (ℕ → Bool) → ℕ),
      ⊥ < MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance ∧
      MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
        Prod.instMeasurableSpace ∧
      (∀ n, MeasurableSet (A n)) ∧
      IsCondIndepEventFamily (MeasurableSpace.comap Prod.fst inferInstance) P A ∧
      ¬ IndepSet (A 0) (A 1) P ∧
      (∀ N, Measurable (ψ N)) ∧
      ¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (ψ 1) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N ω),
        condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) ω) ∧
      (∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
        (∀ᵐ ω ∂P, 1 - Real.exp (-(N : ℝ)) ≤
          condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P
            {ω' | ∃ i ∈ Finset.Icc n (ψ (n + N - 1) ω'), ω' ∈ A i} ω) ∧
        (∀ᵐ ω ∂P, 1 - Real.exp (-(N : ℝ)) ≤
          condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P
            {ω' | ∃ i ∈ Finset.Icc 1 (ψ (n + N - 1) ω'), ω' ∈ A i} ω)) ∧
      condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (limsup A atTop) =ᵐ[P] 1 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let μ_fst : Measure Bool := bernoulliMeasure true false p
  let μ_snd : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
  let P : Measure (Bool × (ℕ → Bool)) := μ_fst.prod μ_snd
  let T₁ : ℕ → Set (ℕ → Bool) := fun n ↦ {x : ℕ → Bool | x (2 * n) = true}
  let T₂ : ℕ → Set (ℕ → Bool) := fun n ↦ {x : ℕ → Bool | x (2 * n) = true ∧ x (2 * n + 1) = true}
  let A : ℕ → Set (Bool × (ℕ → Bool)) :=
    fun n ↦ (({true} : Set Bool) ×ˢ T₁ n) ∪ (({false} : Set Bool) ×ˢ T₂ n)
  let ψ : ℕ → Bool × (ℕ → Bool) → ℕ :=
    fun N ω ↦ (if ω.1 then 2 * N else 4 * N) + (if ω.2 0 then 0 else 1)
  have hℱ : MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance ≤
      Prod.instMeasurableSpace := measurable_fst.comap_le
  have h_em : ∀ k, MeasurableSet ({x : ℕ → Bool | x k = true}) := fun k ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply k)
  have hT₁_m : ∀ n, MeasurableSet (T₁ n) := fun n ↦ h_em (2 * n)
  have hT₂_m : ∀ n, MeasurableSet (T₂ n) := fun n ↦ (h_em (2 * n)).inter (h_em (2 * n + 1))
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦
    ((measurableSet_singleton true).prod (hT₁_m n)).union
      ((measurableSet_singleton false).prod (hT₂_m n))
  have hψ_meas : ∀ N, Measurable (ψ N) := fun N ↦
    (Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const
      measurable_const).add (Measurable.ite (measurable_snd (h_em 0)) measurable_const
      measurable_const)
  have hnot_meas :
      ¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (ψ 1) :=
    not_measurable_comap_fst_of_diff (fun _ ↦ true) (fun _ ↦ false) true (by simp [ψ])
  have h_snd_T₁ : ∀ S : Finset ℕ, μ_snd.real (⋂ i ∈ S, T₁ i) = (1 / 2 : ℝ) ^ S.card := fun S ↦ by
    have hset : (⋂ i ∈ S, T₁ i) =
        Set.pi ((S.image (2 * ·) : Finset ℕ) : Set ℕ) fun _ ↦ ({true} : Set Bool) := by
      ext x
      simp only [T₁, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
        Finset.mem_image, Set.mem_singleton_iff]
      exact ⟨fun h _ ⟨i, hi, heq⟩ ↦ heq ▸ h i hi, fun h i hi ↦ h (2 * i) ⟨i, hi, rfl⟩⟩
    have hinj : Function.Injective (fun i : ℕ ↦ 2 * i) := fun a b h ↦ by dsimp at h; omega
    rw [hset, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true,
      ENNReal.toReal_prod, Finset.prod_congr rfl fun _ _ ↦ show
        (bernoulliMeasure true false p {true}).toReal = 1 / 2 from by
          rw [← measureReal_def, bernoulli_true_real],
      Finset.prod_const, Finset.card_image_of_injective S hinj]
  have h_snd_T₂ : ∀ S : Finset ℕ, μ_snd.real (⋂ i ∈ S, T₂ i) = (1 / 4 : ℝ) ^ S.card := fun S ↦ by
    let J : Finset ℕ := S.biUnion fun i ↦ {2 * i, 2 * i + 1}
    have hset : (⋂ i ∈ S, T₂ i) = Set.pi (J : Set ℕ) fun _ ↦ ({true} : Set Bool) := by
      ext x
      simp only [T₂, J, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
        Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h _ ⟨i, hi, hmem⟩
        rcases hmem with rfl | rfl
        · exact (h i hi).1
        · exact (h i hi).2
      · intro h i hi
        exact ⟨h (2 * i) ⟨i, hi, by simp⟩, h (2 * i + 1) ⟨i, hi, by simp⟩⟩
    have hdisj : (S : Set ℕ).PairwiseDisjoint fun i ↦ ({2 * i, 2 * i + 1} : Finset ℕ) :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
    rw [hset, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true,
      ENNReal.toReal_prod, Finset.prod_congr rfl fun _ _ ↦ show
        (bernoulliMeasure true false p {true}).toReal = 1 / 2 from by
          rw [← measureReal_def, bernoulli_true_real],
      Finset.prod_biUnion hdisj]
    have hpair : ∀ i : ℕ, ∏ _ ∈ ({2 * i, 2 * i + 1} : Finset ℕ), (1 / 2 : ℝ) = 1 / 4 := fun i ↦ by
      rw [Finset.prod_pair (by omega)]; norm_num
    simp_rw [hpair, Finset.prod_const]
  have hce : ∀ n, condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A n) =ᵐ[P]
      fun ω ↦ if ω.1 then (1 / 2 : ℝ) else 1 / 4 := fun n ↦ by
    filter_upwards [condSetProb_comap_fst_prod_bool_union μ_fst μ_snd (hT₁_m n) (hT₂_m n)]
      with ω hω
    have h1 : μ_snd.real (T₁ n) = 1 / 2 := by
      simpa using h_snd_T₁ {n}
    have h2 : μ_snd.real (T₂ n) = 1 / 4 := by
      simpa using h_snd_T₂ {n}
    simpa [h1, h2] using hω
  have h_cond_ind : IsCondIndepEventFamily (MeasurableSpace.comap Prod.fst inferInstance) P A := by
    rw [isCondIndepEventFamily_iff]
    intro S
    have hinter_eq : (⋂ i ∈ S, A i) =
        (({true} : Set Bool) ×ˢ (⋂ i ∈ S, T₁ i)) ∪ (({false} : Set Bool) ×ˢ (⋂ i ∈ S, T₂ i)) := by
      ext ω
      simp only [A, Set.mem_iInter, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      cases h : ω.1
      · simp
      · simp
    rw [hinter_eq]
    have hLHS := condSetProb_comap_fst_prod_bool_union μ_fst μ_snd
      (Finset.measurableSet_biInter S fun i _ ↦ hT₁_m i)
      (Finset.measurableSet_biInter S fun i _ ↦ hT₂_m i)
    filter_upwards [hLHS, (ae_ball_iff (Finset.countable_toSet S)).mpr fun i _ ↦ hce i]
      with ω hω hωi
    rw [hω, h_snd_T₁ S, h_snd_T₂ S, Finset.prod_apply, Finset.prod_congr rfl hωi]
    cases h : ω.1 <;> simp
  have h_not_ind : ¬ IndepSet (A 0) (A 1) P := fun hind ↦ by
    have hre := congrArg ENNReal.toReal ((IndepSet_iff _ _ P).mp hind (A 0) (A 1)
      (MeasurableSpace.measurableSet_generateFrom rfl)
      (MeasurableSpace.measurableSet_generateFrom rfl))
    have hpr : ∀ (T₁' T₂' : Set (ℕ → Bool)), MeasurableSet T₂' →
        P.real ((({true} : Set Bool) ×ˢ T₁') ∪ (({false} : Set Bool) ×ˢ T₂')) =
          (1 / 2 : ℝ) * μ_snd.real T₁' + (1 / 2 : ℝ) * μ_snd.real T₂' :=
      fun T₁' T₂' h2 ↦ by
        have hd : Disjoint (({true} : Set Bool) ×ˢ T₁') (({false} : Set Bool) ×ˢ T₂') :=
          Set.disjoint_left.mpr fun ω ha hb ↦ by simp_all
        rw [measureReal_def, measure_union hd ((measurableSet_singleton false).prod h2),
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def,
          bernoulli_true_real,
          bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
            (by decide) (Set.mem_singleton false)]
        norm_num [p]
    have h01_eq : A 0 ∩ A 1 =
        (({true} : Set Bool) ×ˢ (T₁ 0 ∩ T₁ 1)) ∪ (({false} : Set Bool) ×ˢ (T₂ 0 ∩ T₂ 1)) := by
      ext ω
      simp only [A, Set.mem_inter_iff, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      cases h : ω.1 <;> simp
    have h01_1 : μ_snd.real (T₁ 0 ∩ T₁ 1) = (1 / 2 : ℝ) ^ 2 := by
      simpa using h_snd_T₁ {0, 1}
    have h01_2 : μ_snd.real (T₂ 0 ∩ T₂ 1) = (1 / 4 : ℝ) ^ 2 := by
      simpa using h_snd_T₂ {0, 1}
    have h0_1 : μ_snd.real (T₁ 0) = 1 / 2 := by simpa using h_snd_T₁ {0}
    have h0_2 : μ_snd.real (T₂ 0) = 1 / 4 := by simpa using h_snd_T₂ {0}
    have h1_1 : μ_snd.real (T₁ 1) = 1 / 2 := by simpa using h_snd_T₁ {1}
    have h1_2 : μ_snd.real (T₂ 1) = 1 / 4 := by simpa using h_snd_T₂ {1}
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      h01_eq, hpr _ _ ((hT₂_m 0).inter (hT₂_m 1)), h01_1, h01_2,
      show P.real (A 0) = (1 / 2 : ℝ) * (1 / 2) + (1 / 2 : ℝ) * (1 / 4) from by
        simpa [h0_1, h0_2] using hpr (T₁ 0) (T₂ 0) (hT₂_m 0),
      show P.real (A 1) = (1 / 2 : ℝ) * (1 / 2) + (1 / 2 : ℝ) * (1 / 4) from by
        simpa [h1_1, h1_2] using hpr (T₁ 1) (T₂ 1) (hT₂_m 1)] at hre
    norm_num at hre
  have hψ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N ω),
      condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) ω := fun N _ ↦ by
    filter_upwards [ae_all_iff.mpr hce] with ω hω
    rw [Finset.sum_congr rfl fun i _ ↦ hω i]
    by_cases hb : ω.1
    · simp only [hb, ↓reduceIte, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
        nsmul_eq_mul]
      have hge : 2 * N ≤ ψ N ω := by simp [ψ, hb]
      have hgeR : ((2 * N : ℕ) : ℝ) ≤ (ψ N ω : ℝ) := Nat.cast_le.mpr hge
      push_cast at hgeR
      linarith
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Nat.card_Icc,
        add_tsub_cancel_right, nsmul_eq_mul]
      have hge : 4 * N ≤ ψ N ω := by simp [ψ, hb]
      have hgeR : ((4 * N : ℕ) : ℝ) ≤ (ψ N ω : ℝ) := Nat.cast_le.mpr hge
      push_cast at hgeR
      linarith
  have hdiv : ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N,
      condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) ω) atTop atTop := by
    filter_upwards [ae_all_iff.mpr hce] with ω hω
    have hlow : Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 / 4 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
    refine tendsto_atTop_mono (fun N ↦ ?_) hlow
    calc (N : ℝ) * (1 / 4 : ℝ)
        = ∑ _ ∈ Finset.Icc 1 N, (1 / 4 : ℝ) := by simp [Nat.card_Icc]
      _ ≤ ∑ i ∈ Finset.Icc 1 N,
            condSetProb (MeasurableSpace.comap Prod.fst inferInstance) P (A i) ω := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hω i]
        cases ω.1 <;> norm_num
  have h_ind_succ : IsCondIndepEventFamily (MeasurableSpace.comap Prod.fst inferInstance) P
      (fun k ↦ A (k + 1)) := h_cond_ind.comp_injective Nat.succ_injective
  refine ⟨P, inferInstance, A, ψ, prod_bernoulli_strict_subsigma.1,
    prod_bernoulli_strict_subsigma.2, hA, h_cond_ind, h_not_ind, hψ_meas, hnot_meas, hψ,
    fun n N hn hN ↦ ⟨theorem_3_4_tail hℱ hA h_ind_succ hψ_meas hψ hn hN,
      theorem_3_4 hℱ hA h_ind_succ hψ_meas hψ hn hN⟩,
    second_cond_borel_cantelli_of_theorem_3_4 hℱ hA h_cond_ind hdiv⟩

end Witnesses

end Papers.arxiv_2211_15964
